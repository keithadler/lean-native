import LeanNative.Proofs.Par.LL.ThreadFns

/-!
# The memory of the parent while its threads run

`Hp` is the invariant: the blocks of the caller are untouched, every started chunk has its cell and
its argument object, and the accepted chunks run as threads.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Small facts on memory -/

theorem word_same {X : Nat → Prop} {m m' : ByteMem} (h : Heap m) (s : SameBut X m m') {k : AllocBlock}
    (hk : k ∈ m.allocs) {p : Nat} (h1 : k.base ≤ p) (h2 : p + 8 ≤ k.base + k.size)
    (hX : ∀ b, Word8 p b → ¬ X b) : word m' p = word m p :=
  word_congr (by have := (h.sane k hk).2.2; omega) fun a ha =>
    s.2 k hk a ⟨by have := ha.1; omega, by have := ha.2; omega⟩ (hX a ha)

theorem filter_base {l1 l2 : List AllocBlock} {k : AllocBlock} (hp : (l1 ++ k :: l2).Pairwise Disj)
    (hs : ∀ x ∈ l1 ++ k :: l2, Sane x) : (l1 ++ k :: l2).filter (fun x => x.base != k.base) = l1 ++ l2 := by
  have ne : ∀ x, Sane x → (Disj x k ∨ Disj k x) → (x.base != k.base) = true := by
    intro x h1 h2
    have := h1.1
    have := (hs k (by simp)).1
    rw [bne_iff_ne]
    unfold Disj at h2
    omega
  rw [List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨_, ⟨h2, _⟩, h3⟩ := hp
  rw [List.filter_append, List.filter_cons, bne_self_eq_false]
  rw [List.filter_eq_self.mpr fun x hx => ne x (hs x (by simp [hx])) (.inl (h3 x hx k (by simp))),
    List.filter_eq_self.mpr fun x hx => ne x (hs x (by simp [hx])) (.inr (h2 x hx))]
  simp

/-! ## The chunks -/

/-- A started chunk: its number, its cell, its argument object, the status and the thread id. -/
structure Ch where
  j : Nat
  c : AllocBlock
  a : AllocBlock
  s : BitVec 32
  id : BitVec 64

/-- The blocks of the chunks, the last one first. -/
def blks : List Ch → List AllocBlock
  | [] => []
  | x :: r => blks r ++ [x.a, x.c]

theorem blks_snoc (l : List Ch) (x : Ch) : blks (l ++ [x]) = x.a :: x.c :: blks l := by
  induction l with
  | nil => rfl
  | cons y r ih => simp only [List.cons_append, blks, ih]

theorem mem_blks {l : List Ch} {x : Ch} (h : x ∈ l) : x.a ∈ blks l ∧ x.c ∈ blks l := by
  induction l with
  | nil => cases h
  | cons y r ih =>
    simp only [blks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.inr (.inl rfl), .inr (.inr rfl)⟩
    · exact ⟨.inl (ih h).1, .inl (ih h).2⟩

section
variable {ll : LLVMModule} {f : String} {O : Oracle} {gl : List (GlobalSym × BitVec 64)} {e : BitVec 64}

/-- What all chunks are given: the words n and w, the extra words `xs`, and the range of the caller's memory
that they read: the `len` bytes from `p` on, or nothing if `len` is 0. -/
structure Inp where
  n : BitVec 64
  w : BitVec 64
  xs : List (BitVec 64)
  p : Nat
  len : Nat

/-- The size of an argument object, with its header. -/
def Inp.size (I : Inp) : Nat := 32 + 8 * I.xs.length

/-- `m` has the range, in one block, with the bytes it has in `μ`. -/
structure Inp.In (I : Inp) (μ m : ByteMem) : Prop where
  block : I.len = 0 ∨ ∃ k ∈ m.allocs, k.base ≤ I.p ∧ I.p + I.len ≤ k.base + k.size
  byte : ∀ b, I.p ≤ b → b < I.p + I.len → m.readByte b = μ.readByte b

/-- The job of a chunk: it reads its argument object and the range, and writes nothing. -/
def job (I : Inp) (g : Nat → BitVec 64) (x : Ch) : Job where
  arg := BitVec.ofNat 64 x.a.base
  reads b := (x.a.base ≤ b ∧ b < x.a.base + I.size) ∨ (I.p ≤ b ∧ b < I.p + I.len)
  own _ := False
  fin := (default : ByteMem).readByte
  ret := g x.j

theorem touch {I : Inp} {g : Nat → BitVec 64} {x : Ch} {μ m : ByteMem} (hi : I.In μ m) (hx : I.size ≤ x.a.size) {b : Nat} (h : (job I g x).touches b) :
    ThreadRules.LL.In b x.a ∨ ∃ k ∈ m.allocs, ThreadRules.LL.In b k ∧ k.base ≤ I.p ∧ I.p + I.len ≤ k.base + k.size := by
  rcases h with (h | h) | h
  · exact .inl ⟨h.1, by omega⟩
  · rcases hi.block with h0 | ⟨k, hk, h1, h2⟩
    · omega
    · exact .inr ⟨k, hk, ⟨by omega, by omega⟩, h1, h2⟩
  · exact h.elim

/-- The accepted chunks. -/
def jobs (I : Inp) (g : Nat → BitVec 64) (l : List Ch) : List (BitVec 64 × Job) :=
  (l.filter fun x => x.s == 0).map fun x => (x.id, job I g x)

theorem mem_jobs {I : Inp} {g : Nat → BitVec 64} {l : List Ch} {y : BitVec 64 × Job} (h : y ∈ jobs I g l) :
    ∃ x ∈ l, y = (x.id, job I g x) := by
  obtain ⟨x, h1, h2⟩ := List.mem_map.mp h
  exact ⟨x, (List.mem_filter.mp h1).1, h2.symm⟩

/-- All that the parent's theorem needs of the module: the fixed functions are there, the names of the
runtime and of pthread are external, and the worker gives the value `g j` of chunk `j`. -/
structure Par (ll : LLVMModule) (f : String) (gl : List (GlobalSym × BitVec 64)) (e : BitVec 64)
    (I : Inp) (g : Nat → BitVec 64) (μ : ByteMem) : Prop where
  rt : ∀ n ∈ rtNames, ll.fns.find? (·.name == n) = none
  start : ll.fns.find? (fun g => g.name == startName f) = some (startFn f)
  spawn : ll.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f)
  join : ll.fns.find? (fun g => g.name == joinName f) = some (joinFn f)
  create : ll.fns.find? (fun g => g.name == "pthread_create") = none
  wait : ll.fns.find? (fun g => g.name == "pthread_join") = none
  plain : Plain ll (startName f)
  sym : gl.lookup (startName f) = some e
  worker : ∀ (O : Oracle) {m : ByteMem} {k : AllocBlock} {j : Nat}, Heap m → k ∈ m.allocs → k.base % 8 = 0 → I.size ≤ k.size →
    word m (k.base + 8) = .bits .i64 I.n → word m (k.base + 16) = .bits .i64 I.w →
    word m (k.base + 24) = .bits .i64 (BitVec.ofNat 64 j) →
    (∀ i v, I.xs[i]? = some v → word m (k.base + (32 + 8 * i)) = .bits .i64 v) → I.In μ m → j < I.w.toNat →
    Gives ll O gl w64 (workerName f) [.ptr (BitVec.ofNat 64 k.base)] m (.bits .i64 (g j)) m

variable (R : Runtime O) (T : Threads O R.Room rtNames ll gl (startName f) e) (I : Inp) (g : Nat → BitVec 64) (μ : ByteMem)

/-- The argument object holds the words of the chunk. -/
structure Args (m : ByteMem) (a : AllocBlock) (j : Nat) : Prop where
  mem : a ∈ m.allocs
  mod : a.base % 8 = 0
  size : I.size ≤ a.size
  w0 : word m (a.base + 8) = .bits .i64 I.n
  w1 : word m (a.base + 16) = .bits .i64 I.w
  w2 : word m (a.base + 24) = .bits .i64 (BitVec.ofNat 64 j)
  wx : ∀ i v, I.xs[i]? = some v → word m (a.base + (32 + 8 * i)) = .bits .i64 v
  lt : j < I.w.toNat

structure Good (m : ByteMem) (x : Ch) : Prop where
  args : Args I m x.a x.j
  aown : R.Own m x.a
  cell : CellAt m x.c
  cown : R.Own m x.c
  tid : x.s = 0 → word m (x.c.base + 8) = .bits .i64 x.id

/-- The invariant. `l`: all blocks; `cs`: the chunks not yet collected; `lv`: those not yet joined. -/
structure Hp (m : ByteMem) (l : List AllocBlock) (cs lv : List Ch) (r : Nat) : Prop where
  wf : Heap m
  allocs : m.allocs = l
  sub : ∀ k ∈ μ.allocs, k ∈ l
  old : ∀ k ∈ μ.allocs, ∀ b, In b k → m.readByte b = μ.readByte b
  good : ∀ x ∈ cs, Good R I m x
  lsub : ∀ x ∈ lv, x ∈ cs
  live : T.Live m (jobs I g lv)
  room : R.Room r m
  rng : I.In μ μ

variable {R T I g μ}

theorem Args.keep {m m' : ByteMem} {a : AllocBlock} {j : Nat} (h : Args I m a j) (hm : Heap m) (h1 : a ∈ m'.allocs)
    (h2 : ∀ b, a.base + 8 ≤ b → b < a.base + I.size → m'.readByte b = m.readByte b) : Args I m' a j := by
  have hs := (hm.sane a h.mem).2.2
  have := h.size
  have e : I.size = 32 + 8 * I.xs.length := rfl
  exact ⟨h1, h.mod, h.size,
    (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans h.w0,
    (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans h.w1,
    (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans h.w2,
    fun i v hv => by
      have : i < I.xs.length := (List.getElem?_eq_some_iff.mp hv).1
      exact (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans (h.wx i v hv), h.lt⟩

theorem Good.keep {m m' : ByteMem} {x : Ch} (h : Good R I m x) (hm : Heap m) (h1 : x.a ∈ m'.allocs) (h2 : x.c ∈ m'.allocs)
    (h3 : ∀ b, In b x.a → m'.readByte b = m.readByte b)
    (h4 : ∀ b, In b x.c → ¬ Word8 (x.c.base + 16) b → m'.readByte b = m.readByte b) : Good R I m' x := by
  have a1 := h.args.size
  have a3 : I.size = 32 + 8 * I.xs.length := rfl
  have a2 := h.cell.size
  refine ⟨h.args.keep hm h1 fun b h5 h6 => h3 b ⟨by omega, by omega⟩,
    R.own_keep h.aown h.args.mem h1 fun b h5 h6 => h3 b ⟨by omega, by omega⟩,
    ⟨h2, h.cell.wr, h.cell.mod, h.cell.size⟩,
    R.own_keep h.cown h.cell.mem h2 fun b h5 h6 => h4 b ⟨by omega, by omega⟩ (by unfold Word8; omega),
    fun hs => (word_congr (by have := (hm.sane _ h.cell.mem).2.2; omega) fun b hb => ?_).trans (h.tid hs)⟩
  unfold Word8 at hb
  exact h4 b ⟨by omega, by omega⟩ (by unfold Word8; omega)

/-- Running threads go on when a function of the runtime leaves the argument objects alone. -/
theorem live_call {m m' : ByteMem} {lv : List Ch} {s : String} {args : List LLVMVal} {v : Option LLVMVal}
    (hs : s ∈ rtNames) (ho : O s args m = some ⟨v, m'⟩) (h : T.Live m (jobs I g lv)) (hm : Heap m) (hm' : Heap m')
    (h1 : ∀ x ∈ lv, x.a ∈ m.allocs ∧ I.size ≤ x.a.size ∧ x.a ∈ m'.allocs ∧ ∀ b, In b x.a → m'.readByte b = m.readByte b)
    (hi : I.In μ μ) (h2 : ∀ k ∈ μ.allocs, k ∈ m.allocs ∧ k ∈ m'.allocs ∧ ∀ b, In b k → m'.readByte b = m.readByte b) :
    T.Live m' (jobs I g lv) := by
  refine T.call hs ho h hm' (fun y hy => ?_) (fun y hy b hb => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_jobs hy
    obtain ⟨a1, a2, a3, _⟩ := h1 x hx
    refine Job.Stays.of_mem fun k hk ⟨b, hb, hb'⟩ => ?_
    rcases touch hi a2 hb' with h3 | ⟨k', h3, h4, -⟩
    · exact hm.eq_of_in hk a1 hb h3 ▸ a3
    · exact hm.eq_of_in hk (h2 k' h3).1 hb h4 ▸ (h2 k' h3).2.1
  · obtain ⟨x, hx, rfl⟩ := mem_jobs hy
    obtain ⟨a1, a2, _, a4⟩ := h1 x hx
    rcases touch hi a2 hb with h3 | ⟨k', h3, h4, -⟩
    · exact a4 b h3
    · exact (h2 k' h3).2.2 b h4

/-- A step that leaves the old blocks and those of the remaining chunks alone; nothing is said of threads. -/
theorem Hp.rest {m m' : ByteMem} {l l' : List AllocBlock} {cs cs' lv : List Ch} {r r' : Nat} (h : Hp R T I g μ m l cs lv r)
    (hm : Heap m') (ha : m'.allocs = l') (hc : ∀ x ∈ cs', x ∈ cs)
    (hs : ∀ k ∈ blks cs' ++ μ.allocs, k ∈ l' ∧ ∀ b, In b k → m'.readByte b = m.readByte b) (hr : R.Room r' m') :
    Hp R T I g μ m' l' cs' [] r' := by
  have hA : ∀ x ∈ cs', x.a ∈ l' ∧ ∀ b, In b x.a → m'.readByte b = m.readByte b :=
    fun x hx => hs _ (List.mem_append.mpr (.inl (mem_blks hx).1))
  have hC : ∀ x ∈ cs', x.c ∈ l' ∧ ∀ b, In b x.c → m'.readByte b = m.readByte b :=
    fun x hx => hs _ (List.mem_append.mpr (.inl (mem_blks hx).2))
  have hO : ∀ k ∈ μ.allocs, k ∈ l' ∧ ∀ b, In b k → m'.readByte b = m.readByte b :=
    fun k hk => hs _ (List.mem_append.mpr (.inr hk))
  exact ⟨hm, ha, fun k hk => (hO k hk).1, fun k hk b hb => ((hO k hk).2 b hb).trans (h.old k hk b hb),
    fun x hx => (h.good x (hc x hx)).keep h.wf (ha ▸ (hA x hx).1) (ha ▸ (hC x hx).1) (hA x hx).2 fun b hb _ => (hC x hx).2 b hb,
    (fun _ hx => nomatch hx), T.none _, hr, h.rng⟩

/-- Such a call of the runtime. -/
theorem Hp.next {m m' : ByteMem} {l l' : List AllocBlock} {cs cs' lv : List Ch} {r r' : Nat} {s : String} {args : List LLVMVal}
    {v : Option LLVMVal} (h : Hp R T I g μ m l cs lv r) (hn : s ∈ rtNames) (ho : O s args m = some ⟨v, m'⟩)
    (hm : Heap m') (ha : m'.allocs = l') (hc : ∀ x ∈ cs', x ∈ cs) (hl : ∀ x ∈ lv, x ∈ cs')
    (hs : ∀ k ∈ blks cs' ++ μ.allocs, k ∈ l' ∧ ∀ b, In b k → m'.readByte b = m.readByte b) (hr : R.Room r' m') :
    Hp R T I g μ m' l' cs' lv r' := by
  have h' := h.rest hm ha hc hs hr
  refine ⟨h'.wf, h'.allocs, h'.sub, h'.old, h'.good, hl, live_call hn ho h.live h.wf hm (fun x hx => ?_) h.rng fun k hk => ⟨h.allocs ▸ h.sub k hk, ha ▸ h'.sub k hk, (hs k (List.mem_append.mpr (.inr hk))).2⟩, h'.room, h.rng⟩
  have := h.good x (h.lsub x hx)
  have hA := hs _ (List.mem_append.mpr (.inl (mem_blks (hl x hx)).1))
  exact ⟨this.args.mem, this.args.size, ha ▸ hA.1, hA.2⟩

/-! ## States, without their inside -/

/-- `st'` is `st` with a new value in `d` and any memory. -/
structure Upd (st st' : ExecState) (d : RegName) (v : LLVMVal) : Prop where
  globals : st'.globals = st.globals
  new : evalOperand st' (.reg d) = v
  other : ∀ d', d' ≠ d → evalOperand st' (.reg d') = evalOperand st (.reg d')

theorem upd_bind {st : ExecState} {m : ByteMem} {d : RegName} {v : LLVMVal} : Upd st (bindReg { st with mem := m } d v) d v := by
  refine ⟨rfl, ?_, fun d' h => ?_⟩
  · simp [evalOperand, lookupReg, bindReg]
  · have hb : (d' == d) = false := beq_eq_false_iff_ne.mpr h
    simp [evalOperand, lookupReg, bindReg, List.lookup, hb]

/-- `st'` is `st` with any memory. -/
structure Frame (st st' : ExecState) : Prop where
  globals : st'.globals = st.globals
  same : ∀ o, evalOperand st' o = evalOperand st o

/-- The caller's range is there while the chunks run. -/
theorem Hp.inp {m : ByteMem} {l : List AllocBlock} {cs lv : List Ch} {r : Nat} (h : Hp R T I g μ m l cs lv r) : I.In μ m := by
  refine ⟨h.rng.block.imp id fun ⟨k, h1, h2⟩ => ⟨k, h.allocs ▸ h.sub k h1, h2⟩, fun b h1 h2 => ?_⟩
  rcases h.rng.block with h0 | ⟨k, h3, h4, h5⟩
  · omega
  · exact h.old k h3 b ⟨by omega, by omega⟩

theorem evalOperand_mem {st : ExecState} {m : ByteMem} (o : Operand) : evalOperand { st with mem := m } o = evalOperand st o := by
  induction o with
  | aggCons a b h1 h2 => simp only [evalOperand, h1, h2]
  | _ => rfl

end

end ThreadRules.LL
