import LeanNative.Backend.ParLLVMCheck
import LeanNative.Backend.LLVMAst.Eval

/-!
# What is assumed about the runtime and about threads, at the level of LLVM

`Eval` runs one instruction after the other. `pthread_create`, `pthread_join` and the four functions
of the runtime that the parent calls are external: `Eval` asks an oracle `O`. This file says what is
assumed of `O` (`Runtime`, `Threads`) and has the rules for running code with calls. Nothing here is
an axiom: both are structures, and theorems take them as arguments.
-/

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

abbrev Oracle := GlobalSym → List LLVMVal → ByteMem → Option ExtResult

abbrev RunCall := ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
  ExecOutcome ⊕ ExecState

/-! ## Memory -/

/-- Address `a` lies in the block. -/
def In (a : Nat) (k : AllocBlock) : Prop := k.base ≤ a ∧ a < k.base + k.size

/-- Disjoint, and not even adjacent. The gap is needed because of `Eval` alone: `inboundsInAlloc` takes
the first block with `base ≤ p ≤ base + size`, so for the first address of a block it can find the block
that ends there, and an `inbounds` address computation in the right block then gives poison. -/
def Apart (k k' : AllocBlock) : Prop := k.base + k.size < k'.base ∨ k'.base + k'.size < k.base

/-- Not empty, not at 0, below `2^64`. -/
def Sane (k : AllocBlock) : Prop := 0 < k.size ∧ 0 < k.base ∧ k.base + k.size ≤ 2 ^ 64

structure WF (m : ByteMem) : Prop where
  sane : ∀ k ∈ m.allocs, Sane k
  apart : m.allocs.Pairwise Apart

/-- The blocks satisfying `P` keep their bytes. -/
def Keeps (P : AllocBlock → Prop) (m m' : ByteMem) : Prop :=
  ∀ k ∈ m.allocs, P k → ∀ a, In a k → m'.readByte a = m.readByte a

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

/-! ## Calls and code, for all large fuels -/

/-- The handler of calls in a function of `M` called with fuel `f + 1`. -/
abbrev RC (M : LLVMModule) (O : Oracle) (f : Nat) : RunCall :=
  fun s d c r g a => runCallWith M f s d c r g a O

/-- The code `is` leads from `st` to `st'`. -/
def Steps (M : LLVMModule) (O : Oracle) (st : ExecState) (is : List LLVMInstr) (st' : ExecState) :
    Prop := ∃ F, ∀ f, F ≤ f → execInstrsBy (RC M O f) st is = .inr st'

/-- A call of `g` from `st` leads to `st'`. -/
def Calls (M : LLVMModule) (O : Oracle) (st : ExecState) (dst : Option RegName) (ty : LLVMType)
    (g : GlobalSym) (args : List LLVMVal) (st' : ExecState) : Prop :=
  ∃ F, ∀ f, F ≤ f → runCallWith M f st dst .ccc ty g args O = .inr st'

/-- Block `b` of `fn`, entered in `st`, ends with `res`. -/
def Ends (M : LLVMModule) (O : Oracle) (fn : LLVMFn) (st : ExecState) (b : LLVMBlock)
    (res : CalleeRes) : Prop :=
  ∃ F, ∀ f k, F ≤ f → F ≤ k → execBlockBy (RC M O f) fn k st b = res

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

/-! ## The runtime -/

/-- **Assumed of the runtime**: the four functions the parent calls, for constructor objects without
pointer fields. `Room r m`: at least `r` more small objects can be allocated from `m`. `Own m k`: the
block `k` is such an object, live, and held by the caller alone; this depends on its header (the
first 8 bytes) only. The scalar byte `n` of an object is byte `8 + n` of its block. -/
structure Runtime (O : Oracle) where
  Room : Nat → ByteMem → Prop
  Own : ByteMem → AllocBlock → Prop
  own_keep : ∀ {m m' k}, Own m k → k ∈ m.allocs → k ∈ m'.allocs →
    (∀ a, k.base ≤ a → a < k.base + 8 → m'.readByte a = m.readByte a) → Own m' k
  alloc : ∀ {m : ByteMem} {r : Nat} {sz : BitVec 32}, WF m → Room (r + 1) m → (sz = 16 ∨ sz = 24) →
    ∃ k m', O "lean_native_rt_alloc_ctor" [.bits .i32 0, .bits .i32 0, .bits .i32 sz] m =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧
      Sane k ∧ k.writable = true ∧ k.base % 8 = 0 ∧ 8 + sz.toNat ≤ k.size ∧
      (∀ k' ∈ m.allocs, Apart k k') ∧ m'.allocs = k :: m.allocs ∧ Keeps (fun _ => True) m m' ∧
      Own m' k ∧ Room r m'
  set : ∀ {m : ByteMem} {k : AllocBlock} {r : Nat} {n : BitVec 32} {v : BitVec 64}, WF m →
    k ∈ m.allocs → Own m k → n.toNat % 8 = 0 → 8 + n.toNat + 8 ≤ k.size → Room r m →
    ∃ m', O "lean_native_rt_ctor_set_uint64" [.ptr (BitVec.ofNat 64 k.base), .bits .i32 n, .bits .i64 v] m =
        some ⟨none, m'⟩ ∧
      word m' (k.base + (8 + n.toNat)) = .bits .i64 v ∧
      SameBut (Word8 (k.base + (8 + n.toNat))) m m' ∧ Room r m'
  get : ∀ {m : ByteMem} {k : AllocBlock} {n : BitVec 32}, WF m →
    k ∈ m.allocs → Own m k → n.toNat % 8 = 0 → 8 + n.toNat + 8 ≤ k.size →
    O "lean_native_rt_ctor_get_uint64" [.ptr (BitVec.ofNat 64 k.base), .bits .i32 n] m =
      some ⟨some (word m (k.base + (8 + n.toNat))), m⟩
  dec : ∀ {m : ByteMem} {k : AllocBlock} {r : Nat}, WF m → k ∈ m.allocs → Own m k → Room r m →
    ∃ m', O "lean_native_rt_dec" [.ptr (BitVec.ofNat 64 k.base)] m = some ⟨none, m'⟩ ∧
      m'.allocs = m.allocs.filter (fun k' => k'.base != k.base) ∧
      Keeps (fun k' => k'.base ≠ k.base) m m' ∧ Room r m'

/-! ## Threads -/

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

/-- All it touches lies in live blocks, and what it writes in writable ones. -/
structure Inside (J : Job) (m : ByteMem) : Prop where
  reads : ∀ a, J.reads a → ∃ k ∈ m.allocs, In a k
  own : ∀ a, J.own a → ∃ k ∈ m.allocs, In a k ∧ k.writable = true

/-- The blocks that the job touches are still live in `m'`. Others may have come and gone. -/
def Stays (J : Job) (m m' : ByteMem) : Prop :=
  ∀ k ∈ m.allocs, (∃ a, In a k ∧ J.touches a) → k ∈ m'.allocs

/-- The job alone leads from `m` to `m'`. -/
structure Step (J : Job) (m m' : ByteMem) : Prop where
  allocs : m'.allocs = m.allocs
  own : ∀ a, J.own a → m'.readByte a = J.fin a
  other : ∀ k ∈ m.allocs, ∀ a, In a k → ¬ J.own a → m'.readByte a = m.readByte a

/-- Function `g` of `M` does the job when it runs alone, from every memory that has the blocks it
touches and agrees with `m` on what it reads. Proved for our worker, not assumed. -/
def Does (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (J : Job)
    (m : ByteMem) : Prop :=
  ∀ m1 : ByteMem, WF m1 → J.Stays m m1 → (∀ a, J.reads a → m1.readByte a = m.readByte a) →
    ∃ m', J.Step m1 m' ∧ ∀ O : Oracle, Gives M O gl (.ptr 0) g [.ptr J.arg] m1 (.ptr J.ret) m'

end Job

/-- **Assumed of threads**, for the start function `g` of `M`, whose address is `e`. `Live m L`: in
memory `m` the jobs `L` run, each with its thread id. A thread may be refused, for any reason. -/
structure Threads (O : Oracle) (Room : Nat → ByteMem → Prop) (M : LLVMModule)
    (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (e : BitVec 64) where
  Live : ByteMem → List (BitVec 64 × Job) → Prop
  none : ∀ m, Live m []
  /-- Other code may run meanwhile, also allocate and free, if it leaves the blocks and the bytes
  that a running job touches alone. -/
  keep : ∀ {m m' L}, Live m L → WF m' → (∀ x ∈ L, x.2.Stays m m') →
    (∀ x ∈ L, ∀ a, x.2.touches a → m'.readByte a = m.readByte a) → Live m' L
  /-- Start the job `J`; the thread id goes to `t`. -/
  create : ∀ {m : ByteMem} {L : List (BitVec 64 × Job)} {J : Job} {t : Nat}, WF m → Live m L →
    J.Does M gl g m → J.Inside m → (∀ x ∈ L, J.Apart x.2) → Cell m t →
    (∀ a, Word8 t a → ¬ J.touches a ∧ ∀ x ∈ L, ¬ x.2.touches a) →
    ∃ (s : BitVec 32) (m' : ByteMem),
      O "pthread_create" [.ptr (BitVec.ofNat 64 t), .ptr 0, .ptr e, .ptr J.arg] m = some ⟨some (.bits .i32 s), m'⟩ ∧
      (∀ r, Room r m → Room r m') ∧
      SameBut (fun a => Word8 t a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      ((s ≠ 0 ∧ Live m' L) ∨
       (s = 0 ∧ ∃ id : BitVec 64, word m' t = .bits .i64 id ∧ Live m' (L ++ [(id, J)])))
  /-- Wait for a running job; the word at `q` gets what the start function returned. -/
  join : ∀ {m : ByteMem} {L L' : List (BitVec 64 × Job)} {J : Job} {id : BitVec 64} {q : Nat}, WF m →
    Live m (L ++ (id, J) :: L') → Cell m q →
    (∀ a, Word8 q a → ∀ x ∈ L ++ (id, J) :: L', ¬ x.2.touches a) →
    ∃ m' : ByteMem,
      O "pthread_join" [.bits .i64 id, .ptr (BitVec.ofNat 64 q)] m = some ⟨some (.bits .i32 0), m'⟩ ∧
      (∀ r, Room r m → Room r m') ∧ Live m' (L ++ L') ∧ (∀ a, J.own a → m'.readByte a = J.fin a) ∧
      word m' q = .bits .i64 J.ret ∧
      SameBut (fun a => Word8 q a ∨ J.own a ∨ ∃ x ∈ L ++ L', x.2.own a) m m'

/-- Names that `Eval` handles itself, before it looks into the module. -/
def intrinsics : List String :=
  ["llvm.trap", "llvm.uadd.with.overflow.i64", "llvm.uadd.with.overflow.i256", "llvm.bswap.i64",
   "llvm.bswap.i256", "llvm.ctlz.i64", "llvm.ctlz.i256"]

/-- The functions of the runtime that the parent calls. -/
def rtNames : List String :=
  ["lean_native_rt_alloc_ctor", "lean_native_rt_ctor_set_uint64", "lean_native_rt_ctor_get_uint64",
   "lean_native_rt_dec"]

/-- What `threadsOk` does not check, but the theorem needs (found by refutation: with either one
dropped, `threadsOk` accepts a module that gives a wrong value). -/
structure Names (ll : LLVMModule) (f : String) : Prop where
  rt : ∀ n ∈ rtNames, ll.fns.find? (·.name == n) = none
  intr : f ∉ intrinsics

end ThreadRules.LL
