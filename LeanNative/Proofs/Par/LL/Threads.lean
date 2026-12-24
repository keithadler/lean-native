import LeanNative.Backend.LLVMAst.Eval

/-!
# What is assumed about threads

`Eval` runs one instruction after the other. `pthread_create` and `pthread_join` are external: `Eval`
asks an oracle `O`. `Threads`, at the end of this file, is all that is assumed of the answers. It is a
structure that theorems take as an argument, not an axiom, and the only such premise: the parent of
`threadsOk` (this directory) and the parallel loops (`Roadmap/Loop/Par*.lean`) both use it.

In words, for one start function `g`:

* `cost`, `Room`: a start may take room from the allocator, at most `cost`; a join takes none.
* `none`: at first no thread runs.
* `call`: while threads run, the parent may call the functions `H`, if these leave alone the bytes that
  the threads were given.
* `work`: meanwhile the parent may itself do a job that is apart from those of the threads.
* `create`: `pthread_create` with default attributes returns some status. If it is not 0, no thread
  runs. If it is 0, the thread runs and its id is in the given cell. This holds in a `Plain` module, for
  a job that `g` does when it runs alone, and that writes no byte which another running job was given,
  and vice versa.
* `join`: `pthread_join` on the id of a running thread returns 0. The thread is over, the bytes it owned
  have their final content, and the given cell holds the word its start function returned.
* In both, no other live byte changes but those of the cell and those that running jobs own. The cell may
  also change when the start is refused: glibc writes the id before the kernel refuses the thread.

Nothing is said of a parent that writes to memory itself while threads run. `Eval` sees only the memory
before and after, not that a byte was changed and put back meanwhile; a real thread can see it.

Not in the premise, and to be ensured by the system that runs the code: the default attributes are those
of the C library (`pthread_setattr_default_np` can make all threads detached), the default stack holds
the frames of at most three functions, and nobody cancels the calling thread, which would not return
from `pthread_join`.
-/

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

abbrev Oracle := GlobalSym → List LLVMVal → ByteMem → Option ExtResult

/-! ## Memory -/

/-- Address `a` lies in the block. -/
def In (a : Nat) (k : AllocBlock) : Prop := k.base ≤ a ∧ a < k.base + k.size

/-- Not empty, not at 0, below `2^64`. -/
def Sane (k : AllocBlock) : Prop := 0 < k.size ∧ 0 < k.base ∧ k.base + k.size ≤ 2 ^ 64

/-- No byte in common. -/
def Disj (k k' : AllocBlock) : Prop := k.base + k.size ≤ k'.base ∨ k'.base + k'.size ≤ k.base

structure Heap (m : ByteMem) : Prop where
  sane : ∀ k ∈ m.allocs, Sane k
  disj : m.allocs.Pairwise Disj

/-- The eight bytes from `p` on. -/
def Word8 (p : Nat) (a : Nat) : Prop := p ≤ a ∧ a < p + 8

/-- Same blocks, and the same bytes in them but for those in `X`. -/
def SameBut (X : Nat → Prop) (m m' : ByteMem) : Prop :=
  m'.allocs = m.allocs ∧ ∀ k ∈ m.allocs, ∀ a, In a k → ¬ X a → m'.readByte a = m.readByte a

/-- An aligned word that may be written. -/
def Cell (m : ByteMem) (p : Nat) : Prop :=
  p % 8 = 0 ∧ ∃ k ∈ m.allocs, k.writable = true ∧ k.base ≤ p ∧ p + 8 ≤ k.base + k.size

/-- The 64-bit word at address `p`. -/
abbrev word (m : ByteMem) (p : Nat) : LLVMVal := loadVal m (BitVec.ofNat 64 p) (.int .i64)

/-! ## Calls, for all large fuels -/

/-- A call of `g` from `st` leads to `st'`. -/
def Calls (M : LLVMModule) (O : Oracle) (st : ExecState) (dst : Option RegName) (ty : LLVMType)
    (g : GlobalSym) (args : List LLVMVal) (st' : ExecState) : Prop :=
  ∃ F, ∀ f, F ≤ f → runCallWith M f st dst .ccc ty g args O = .inr st'

/-- The state after a call: `rv` goes to the destination. -/
def back (st : ExecState) (dst : Option RegName) (ty : LLVMType) (rv : Option LLVMVal) (m : ByteMem) :
    ExecState :=
  match dst with
  | none => { st with mem := m }
  | some d => match rv with
    | some v => bindReg { st with mem := m } d v
    | none => if ty == .void then { st with mem := m } else bindReg { st with mem := m } d .poison

/-- Calls of `g` from any state with memory `m` and symbols `gl` return `v` and leave `m'`. -/
def Gives (M : LLVMModule) (O : Oracle) (gl : List (GlobalSym × BitVec 64)) (ty : LLVMType)
    (g : GlobalSym) (args : List LLVMVal) (m : ByteMem) (v : LLVMVal) (m' : ByteMem) : Prop :=
  ∀ (st : ExecState) (dst : Option RegName), st.mem = m → st.globals = gl →
    Calls M O st dst ty g args (back st dst ty (some v) m')

/-! ## Jobs -/

/-- What one thread is given and gives: the pointer to its arguments, the bytes it `reads`, which
nobody may write while it runs, the bytes it `own`s, which nobody else may touch, what is in them at
the end, and the word that its start function returns. -/
structure Job where
  arg : BitVec 64
  reads : Nat → Prop
  own : Nat → Prop
  fin : Nat → MemByte
  ret : BitVec 64

namespace Job

def touches (J : Job) (a : Nat) : Prop := J.reads a ∨ J.own a

/-- Neither writes what the other touches. -/
def Apart (J J' : Job) : Prop := ∀ a, (J.own a → ¬ J'.touches a) ∧ (J'.own a → ¬ J.touches a)

/-- All it touches lies in live blocks, what it writes in writable ones, and it reads nothing that it
writes. -/
structure Inside (J : Job) (m : ByteMem) : Prop where
  reads : ∀ a, J.reads a → ∃ k ∈ m.allocs, In a k
  own : ∀ a, J.own a → ∃ k ∈ m.allocs, In a k ∧ k.writable = true
  apart : ∀ a, J.reads a → ¬ J.own a

/-- Some block of `m'` lies inside `k` and holds the `n` bytes at `p`; if `w`, it may be written. -/
def Part (m' : ByteMem) (k : AllocBlock) (p n : Nat) (w : Bool) : Prop :=
  ∃ k' ∈ m'.allocs, k.base ≤ k'.base ∧ k'.base + k'.size ≤ k.base + k.size ∧
    k'.base ≤ p ∧ p + n ≤ k'.base + k'.size ∧ (w = true → k'.writable = true)

/-- `m'` still has what the job was given in `m`: any range of a block that it reads, or that it owns,
lies in one block. Nothing else need be live in `m'`, and what is only read need not be writable; so a
function that does the job from all such memories touches nothing else, not even to put it back. -/
structure Stays (J : Job) (m m' : ByteMem) : Prop where
  reads : ∀ k ∈ m.allocs, ∀ p n, 0 < n → k.base ≤ p → p + n ≤ k.base + k.size →
    (∀ a, p ≤ a → a < p + n → J.reads a) → Part m' k p n false
  own : ∀ k ∈ m.allocs, ∀ p n, 0 < n → k.base ≤ p → p + n ≤ k.base + k.size →
    (∀ a, p ≤ a → a < p + n → J.own a) → Part m' k p n k.writable
  /-- No new block ends where a used block starts. Needed because of `Eval` alone: `inboundsInAlloc`
  can take the block that ends there, and an `inbounds` address in the right block is then poison. -/
  gap : ∀ k ∈ m.allocs, J.touches k.base → ∀ k' ∈ m'.allocs, k'.base + k'.size = k.base → k' ∈ m.allocs

/-- The job alone leads from `m` to `m'`. -/
structure Step (J : Job) (m m' : ByteMem) : Prop where
  allocs : m'.allocs = m.allocs
  own : ∀ a, J.own a → m'.readByte a = J.fin a
  other : ∀ k ∈ m.allocs, ∀ a, In a k → ¬ J.own a → m'.readByte a = m.readByte a

/-- Function `h` of `M`, called with `args`, does the job when it runs alone and returns `v`, from every
memory that has what the job was given and agrees with `m` on what it reads, whatever the external
functions do. Proved for our functions, not assumed. -/
def Runs (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (ty : LLVMType) (h : GlobalSym)
    (args : List LLVMVal) (v : LLVMVal) (J : Job) (m : ByteMem) : Prop :=
  ∀ m1 : ByteMem, Heap m1 → J.Stays m m1 → (∀ a, J.reads a → m1.readByte a = m.readByte a) →
    ∃ m', J.Step m1 m' ∧ ∀ O : Oracle, Gives M O gl ty h args m1 v m'

/-- The start function `g` does the job. -/
abbrev Does (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (J : Job)
    (m : ByteMem) : Prop := J.Runs M gl (.ptr 0) g [.ptr J.arg] (.ptr J.ret) m

end Job

/-! ## Modules -/

/-- Calls from `g` go at most `n` deep, so there is no recursion, and nothing uses `alloca`. `Eval` has no
limit on the stack, a thread has. -/
def shallow (M : LLVMModule) : Nat → GlobalSym → Bool
  | 0, _ => false
  | n + 1, g => match M.fns.find? (fun f => f.name == g) with
    | none => false
    | some fn => fn.blocks.all fun b => b.body.all fun
      | .alloca .. => false
      | .call _ _ h .. => shallow M n h
      | _ => true

/-- The only thread operations are create and join. `pthread_detach` or `pthread_cancel` would make the
join of the thread fail, or return another word. -/
def onlyJoins (M : LLVMModule) : Bool :=
  M.externs.all fun x => !"pthread_".toList.isPrefixOf x.name.toList ||
    x.name == "pthread_create" || x.name == "pthread_join"

/-- What is asked of the module: both are checks of its text. -/
structure Plain (M : LLVMModule) (g : GlobalSym) : Prop where
  only : onlyJoins M = true
  shallow : shallow M 3 g = true

/-! ## The premise -/

/-- **Assumed of threads**, for the start function `g` of `M`, whose address is `e`. `Live m L`: in
memory `m` the jobs `L` run, each with its thread id. `H`: the external functions that the parent calls
while threads run. -/
structure Threads (O : Oracle) (Room : Nat → ByteMem → Prop) (H : List GlobalSym) (M : LLVMModule)
    (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (e : BitVec 64) where
  Live : ByteMem → List (BitVec 64 × Job) → Prop
  /-- The room that one start may take from the allocator. -/
  cost : Nat
  /-- At first no thread runs. -/
  none : ∀ m, Live m []
  /-- A function in `H` may allocate, free and write, if it leaves alone what the running jobs were given. -/
  call : ∀ {m m' L f args v}, f ∈ H → O f args m = some ⟨v, m'⟩ → Live m L → Heap m' →
    (∀ x ∈ L, x.2.Stays m m') → (∀ x ∈ L, ∀ a, x.2.touches a → m'.readByte a = m.readByte a) → Live m' L
  /-- The parent does the job `J` itself, by a call of `h`. -/
  work : ∀ {m m' : ByteMem} {L : List (BitVec 64 × Job)} {J : Job} {ty h args v}, Heap m → Live m L →
    J.Runs M gl ty h args v m → J.Inside m → (∀ x ∈ L, J.Apart x.2) → J.Step m m' →
    (∀ O : Oracle, Gives M O gl ty h args m v m') → Live m' L
  /-- Start the job `J`: refused, for any reason, or it runs and its id is at `t`. -/
  create : ∀ {m : ByteMem} {L : List (BitVec 64 × Job)} {J : Job} {t : Nat}, Plain M g → Heap m → Live m L →
    J.Does M gl g m → J.Inside m → (∀ x ∈ L, J.Apart x.2) → Cell m t →
    (∀ a, Word8 t a → ¬ J.touches a ∧ ∀ x ∈ L, ¬ x.2.touches a) →
    ∃ (s : BitVec 32) (m' : ByteMem),
      O "pthread_create" [.ptr (BitVec.ofNat 64 t), .ptr 0, .ptr e, .ptr J.arg] m = some ⟨some (.bits .i32 s), m'⟩ ∧
      (∀ r, Room (r + cost) m → Room r m') ∧
      SameBut (fun a => Word8 t a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      ((s ≠ 0 ∧ Live m' L) ∨
       (s = 0 ∧ ∃ id : BitVec 64, word m' t = .bits .i64 id ∧ Live m' (L ++ [(id, J)])))
  /-- Wait for a running job: it is done, and the word at `q` is what its start function returned. -/
  join : ∀ {m : ByteMem} {L L' : List (BitVec 64 × Job)} {J : Job} {id : BitVec 64} {q : Nat}, Heap m →
    Live m (L ++ (id, J) :: L') → Cell m q →
    (∀ a, Word8 q a → ∀ x ∈ L ++ (id, J) :: L', ¬ x.2.touches a) →
    ∃ m' : ByteMem,
      O "pthread_join" [.bits .i64 id, .ptr (BitVec.ofNat 64 q)] m = some ⟨some (.bits .i32 0), m'⟩ ∧
      (∀ r, Room r m → Room r m') ∧ Live m' (L ++ L') ∧ (∀ a, J.own a → m'.readByte a = J.fin a) ∧
      word m' q = .bits .i64 J.ret ∧
      SameBut (fun a => Word8 q a ∨ J.own a ∨ ∃ x ∈ L ++ L', x.2.own a) m m'

/-! ## Rules -/

theorem Disj.not_in {k k' : AllocBlock} (h : Disj k k') {a : Nat} (ha : In a k) : ¬ In a k' := by
  unfold Disj In at *; omega

theorem Heap.eq_of_in {m : ByteMem} (h : Heap m) {k k' : AllocBlock} (hk : k ∈ m.allocs)
    (hk' : k' ∈ m.allocs) {a : Nat} (ha : In a k) (ha' : In a k') : k = k' := by
  have hp := h.disj
  generalize m.allocs = l at *
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hk with e | hk <;> rcases List.mem_cons.mp hk' with e' | hk'
    · rw [e, e']
    · exact absurd ha' ((hp.1 _ hk').not_in (e ▸ ha))
    · exact absurd ha ((hp.1 _ hk).not_in (e' ▸ ha'))
    · exact ih hk hk' hp.2

theorem Heap.same {m m' : ByteMem} (h : Heap m) (e : m'.allocs = m.allocs) : Heap m' :=
  ⟨by rw [e]; exact h.sane, by rw [e]; exact h.disj⟩

namespace Job

variable {J : Job} {m m' m1 : ByteMem}

/-- All blocks are still there, and no new one. -/
theorem Stays.same (e : m'.allocs = m.allocs) : J.Stays m m' :=
  ⟨fun k hk _ _ _ h1 h2 _ => ⟨k, e ▸ hk, Nat.le_refl _, Nat.le_refl _, h1, h2, fun h => nomatch h⟩,
    fun k hk _ _ _ h1 h2 _ => ⟨k, e ▸ hk, Nat.le_refl _, Nat.le_refl _, h1, h2, id⟩,
    fun _ _ _ _ hk' _ => e ▸ hk'⟩

/-- The touched blocks are still there, and no new one below them. -/
theorem Stays.of_mem (h : ∀ k ∈ m.allocs, (∃ a, In a k ∧ J.touches a) → k ∈ m'.allocs)
    (hg : ∀ k ∈ m.allocs, J.touches k.base → ∀ k' ∈ m'.allocs, k'.base + k'.size = k.base → k' ∈ m.allocs) :
    J.Stays m m' :=
  ⟨fun k hk p n h0 h1 h2 h3 => ⟨k, h k hk ⟨p, ⟨h1, by omega⟩, .inl (h3 p (Nat.le_refl _) (by omega))⟩,
      Nat.le_refl _, Nat.le_refl _, h1, h2, fun h => nomatch h⟩,
    fun k hk p n h0 h1 h2 h3 => ⟨k, h k hk ⟨p, ⟨h1, by omega⟩, .inr (h3 p (Nat.le_refl _) (by omega))⟩,
      Nat.le_refl _, Nat.le_refl _, h1, h2, id⟩, hg⟩

/-- A touched byte is still live. -/
theorem Stays.byte (h : J.Stays m m') {k : AllocBlock} (hk : k ∈ m.allocs) {a : Nat} (hin : In a k)
    (ha : J.touches a) : ∃ k' ∈ m'.allocs, k.base ≤ k'.base ∧ In a k' ∧ (J.own a → k.writable = true → k'.writable = true) := by
  have one : ∀ {P : Nat → Prop}, P a → ∀ b, a ≤ b → b < a + 1 → P b := fun hp b h1 h2 => by
    obtain rfl : b = a := by omega
    exact hp
  by_cases ho : J.own a
  · obtain ⟨k', h1, h2, _, h4, h5, h6⟩ := h.own k hk a 1 (by omega) hin.1 hin.2 (one ho)
    exact ⟨k', h1, h2, ⟨h4, h5⟩, fun _ => h6⟩
  · obtain ⟨k', h1, h2, _, h4, h5, _⟩ := h.reads k hk a 1 (by omega) hin.1 hin.2 (one (ha.resolve_right ho))
    exact ⟨k', h1, h2, ⟨h4, h5⟩, fun h => absurd h ho⟩

theorem Stays.trans (h : J.Stays m m') (h' : J.Stays m' m1) (hs : ∀ k ∈ m.allocs, 0 < k.size) :
    J.Stays m m1 := by
  refine ⟨fun k hk p n h0 h1 h2 h3 => ?_, fun k hk p n h0 h1 h2 h3 => ?_, fun k hk ht k1 hk1 he => ?_⟩
  · obtain ⟨k', a1, a2, a3, a4, a5, _⟩ := h.reads k hk p n h0 h1 h2 h3
    obtain ⟨k2, b1, b2, b3, b4, b5, _⟩ := h'.reads k' a1 p n h0 a4 a5 h3
    exact ⟨k2, b1, by omega, by omega, b4, b5, fun h => nomatch h⟩
  · obtain ⟨k', a1, a2, a3, a4, a5, a6⟩ := h.own k hk p n h0 h1 h2 h3
    obtain ⟨k2, b1, b2, b3, b4, b5, b6⟩ := h'.own k' a1 p n h0 a4 a5 h3
    exact ⟨k2, b1, by omega, by omega, b4, b5, fun h => b6 (a6 h)⟩
  · obtain ⟨k', a1, a2, a3, _⟩ := h.byte hk ⟨Nat.le_refl _, by have := hs k hk; omega⟩ ht
    have e : k'.base = k.base := Nat.le_antisymm a3.1 a2
    exact h.gap k hk ht k1 (h'.gap k' a1 (e ▸ ht) k1 hk1 (he.trans e.symm)) he

/-- The job may start later, if what it was given is still there. -/
theorem Runs.move {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {ty : LLVMType} {f : GlobalSym}
    {args : List LLVMVal} {v : LLVMVal} (h : J.Runs M gl ty f args v m) (hm : Heap m) (hs : J.Stays m m')
    (hr : ∀ a, J.reads a → m'.readByte a = m.readByte a) : J.Runs M gl ty f args v m' :=
  fun m1 h1 h2 h3 => h m1 h1 (hs.trans h2 fun k hk => (hm.sane k hk).1) fun a ha => (h3 a ha).trans (hr a ha)

theorem Inside.live (h : J.Inside m) {a : Nat} (ha : J.touches a) : ∃ k ∈ m.allocs, In a k := by
  rcases ha with ha | ha
  · exact h.reads a ha
  · obtain ⟨k, h1, h2, _⟩ := h.own a ha; exact ⟨k, h1, h2⟩

theorem Inside.keep (h : J.Inside m) (hs : J.Stays m m') : J.Inside m' := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, h.apart⟩
  · obtain ⟨k, h1, h2⟩ := h.reads a ha
    obtain ⟨k', h3, _, h4, _⟩ := hs.byte h1 h2 (.inl ha)
    exact ⟨k', h3, h4⟩
  · obtain ⟨k, h1, h2, h5⟩ := h.own a ha
    obtain ⟨k', h3, _, h4, h6⟩ := hs.byte h1 h2 (.inr ha)
    exact ⟨k', h3, h4, h6 ha h5⟩

end Job

end ThreadRules.LL
