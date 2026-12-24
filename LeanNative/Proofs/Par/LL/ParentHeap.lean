import LeanNative.Proofs.Par.LL.ThreadFns

/-!
# The memory of the parent while its threads run

`Hp` is the invariant: the blocks of the caller are untouched, every started chunk has its cell and
its argument object, and the accepted chunks run as threads.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Small facts on memory -/

theorem WF.same {m m' : ByteMem} (h : WF m) (e : m'.allocs = m.allocs) : WF m' :=
  ⟨by rw [e]; exact h.sane, by rw [e]; exact h.apart⟩

theorem word_same {X : Nat → Prop} {m m' : ByteMem} (h : WF m) (s : SameBut X m m') {k : AllocBlock}
    (hk : k ∈ m.allocs) {p : Nat} (h1 : k.base ≤ p) (h2 : p + 8 ≤ k.base + k.size)
    (hX : ∀ b, Word8 p b → ¬ X b) : word m' p = word m p :=
  word_congr (by have := (h.sane k hk).2.2; omega) fun a ha =>
    s.2 k hk a ⟨by have := ha.1; omega, by have := ha.2; omega⟩ (hX a ha)

theorem filter_base {l1 l2 : List AllocBlock} {k : AllocBlock} (hp : (l1 ++ k :: l2).Pairwise Apart)
    (hs : ∀ x ∈ l1 ++ k :: l2, Sane x) : (l1 ++ k :: l2).filter (fun x => x.base != k.base) = l1 ++ l2 := by
  have ne : ∀ x, Sane x → (Apart x k ∨ Apart k x) → (x.base != k.base) = true := by
    intro x h1 h2
    have := h1.1
    have := (hs k (by simp)).1
    rw [bne_iff_ne]
    unfold Apart at h2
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

/-- The job of a chunk: it reads its argument object and writes nothing. -/
def job (g : Nat → BitVec 64) (x : Ch) : Job where
  arg := BitVec.ofNat 64 x.a.base
  reads b := x.a.base ≤ b ∧ b < x.a.base + 32
  own _ := False
  fin := (default : ByteMem).readByte
  ret := g x.j

/-- The accepted chunks. -/
def jobs (g : Nat → BitVec 64) (l : List Ch) : List (BitVec 64 × Job) :=
  (l.filter fun x => x.s == 0).map fun x => (x.id, job g x)

theorem mem_jobs {g : Nat → BitVec 64} {l : List Ch} {y : BitVec 64 × Job} (h : y ∈ jobs g l) :
    ∃ x ∈ l, y = (x.id, job g x) := by
  obtain ⟨x, h1, h2⟩ := List.mem_map.mp h
  exact ⟨x, (List.mem_filter.mp h1).1, h2.symm⟩

/-- All that the parent's theorem needs of the module: the fixed functions are there, the names of the
runtime and of pthread are external, and the worker gives the value `g j` of chunk `j`. -/
structure Par (ll : LLVMModule) (f : String) (gl : List (GlobalSym × BitVec 64)) (e : BitVec 64)
    (n w : BitVec 64) (g : Nat → BitVec 64) : Prop where
  rt : ∀ n ∈ rtNames, ll.fns.find? (·.name == n) = none
  start : ll.fns.find? (fun g => g.name == startName f) = some (startFn f)
  spawn : ll.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f)
  join : ll.fns.find? (fun g => g.name == joinName f) = some (joinFn f)
  create : ll.fns.find? (fun g => g.name == "pthread_create") = none
  wait : ll.fns.find? (fun g => g.name == "pthread_join") = none
  plain : Plain ll (startName f)
  sym : gl.lookup (startName f) = some e
  worker : ∀ (O : Oracle) {m : ByteMem} {k : AllocBlock} {j : Nat}, Heap m → k ∈ m.allocs → Lone m k → k.base % 8 = 0 → 32 ≤ k.size →
    word m (k.base + 8) = .bits .i64 n → word m (k.base + 16) = .bits .i64 w →
    word m (k.base + 24) = .bits .i64 (BitVec.ofNat 64 j) →
    Gives ll O gl w64 (workerName f) [.ptr (BitVec.ofNat 64 k.base)] m (.bits .i64 (g j)) m

variable (R : Runtime O) (T : Threads O R.Room rtNames ll gl (startName f) e) (n w : BitVec 64) (g : Nat → BitVec 64) (μ : ByteMem)

/-- The argument object holds the words of the chunk. -/
structure Args (m : ByteMem) (a : AllocBlock) (j : Nat) : Prop where
  mem : a ∈ m.allocs
  mod : a.base % 8 = 0
  size : 32 ≤ a.size
  w0 : word m (a.base + 8) = .bits .i64 n
  w1 : word m (a.base + 16) = .bits .i64 w
  w2 : word m (a.base + 24) = .bits .i64 (BitVec.ofNat 64 j)

structure Good (m : ByteMem) (x : Ch) : Prop where
  args : Args n w m x.a x.j
  aown : R.Own m x.a
  cell : CellAt m x.c
  cown : R.Own m x.c
  tid : x.s = 0 → word m (x.c.base + 8) = .bits .i64 x.id

/-- The invariant. `l`: all blocks; `cs`: the chunks not yet collected; `lv`: those not yet joined. -/
structure Hp (m : ByteMem) (l : List AllocBlock) (cs lv : List Ch) (r : Nat) : Prop where
  wf : WF m
  allocs : m.allocs = l
  sub : ∀ k ∈ μ.allocs, k ∈ l
  old : ∀ k ∈ μ.allocs, ∀ b, In b k → m.readByte b = μ.readByte b
  good : ∀ x ∈ cs, Good R n w m x
  lsub : ∀ x ∈ lv, x ∈ cs
  live : T.Live m (jobs g lv)
  room : R.Room r m

variable {R T n w g μ}

theorem Args.keep {m m' : ByteMem} {a : AllocBlock} {j : Nat} (h : Args n w m a j) (hm : WF m) (h1 : a ∈ m'.allocs)
    (h2 : ∀ b, a.base + 8 ≤ b → b < a.base + 32 → m'.readByte b = m.readByte b) : Args n w m' a j := by
  have hs := (hm.sane a h.mem).2.2
  have := h.size
  exact ⟨h1, h.mod, h.size,
    (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans h.w0,
    (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans h.w1,
    (word_congr (by omega) fun b hb => h2 b (by have := hb.1; omega) (by have := hb.2; omega)).trans h.w2⟩

theorem Good.keep {m m' : ByteMem} {x : Ch} (h : Good R n w m x) (hm : WF m) (h1 : x.a ∈ m'.allocs) (h2 : x.c ∈ m'.allocs)
    (h3 : ∀ b, In b x.a → m'.readByte b = m.readByte b)
    (h4 : ∀ b, In b x.c → ¬ Word8 (x.c.base + 16) b → m'.readByte b = m.readByte b) : Good R n w m' x := by
  have a1 := h.args.size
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
    (hs : s ∈ rtNames) (ho : O s args m = some ⟨v, m'⟩) (h : T.Live m (jobs g lv)) (hm : WF m) (hm' : WF m')
    (h1 : ∀ x ∈ lv, x.a ∈ m.allocs ∧ 32 ≤ x.a.size ∧ x.a ∈ m'.allocs ∧ ∀ b, In b x.a → m'.readByte b = m.readByte b) :
    T.Live m' (jobs g lv) := by
  refine T.call hs ho h hm'.heap (fun y hy => ?_) (fun y hy b hb => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_jobs hy
    obtain ⟨a1, a2, a3, _⟩ := h1 x hx
    have key : ∀ k ∈ m.allocs, ∀ b, In b k → (job g x).touches b → k = x.a := by
      rintro k hk b hb (hb' | hb')
      · have hb' : x.a.base ≤ b ∧ b < x.a.base + 32 := hb'
        exact hm.eq_of_in hk a1 hb ⟨by omega, by omega⟩
      · exact hb'.elim
    refine Job.Stays.of_mem (fun k hk ⟨b, hb, hb'⟩ => key k hk b hb hb' ▸ a3) fun k hk ht k' hk' e => ?_
    have := key k hk k.base ⟨Nat.le_refl _, by have := (hm.sane k hk).1; omega⟩ ht
    exact absurd (this ▸ e) (hm'.lone a3 k' hk')
  · obtain ⟨x, hx, rfl⟩ := mem_jobs hy
    obtain ⟨a1, a2, _, a4⟩ := h1 x hx
    rcases hb with hb | hb
    · have hb : x.a.base ≤ b ∧ b < x.a.base + 32 := hb
      exact a4 b ⟨by omega, by omega⟩
    · exact hb.elim

/-- A step that leaves the old blocks and those of the remaining chunks alone; nothing is said of threads. -/
theorem Hp.rest {m m' : ByteMem} {l l' : List AllocBlock} {cs cs' lv : List Ch} {r r' : Nat} (h : Hp R T n w g μ m l cs lv r)
    (hm : WF m') (ha : m'.allocs = l') (hc : ∀ x ∈ cs', x ∈ cs)
    (hs : ∀ k ∈ blks cs' ++ μ.allocs, k ∈ l' ∧ ∀ b, In b k → m'.readByte b = m.readByte b) (hr : R.Room r' m') :
    Hp R T n w g μ m' l' cs' [] r' := by
  have hA : ∀ x ∈ cs', x.a ∈ l' ∧ ∀ b, In b x.a → m'.readByte b = m.readByte b :=
    fun x hx => hs _ (List.mem_append.mpr (.inl (mem_blks hx).1))
  have hC : ∀ x ∈ cs', x.c ∈ l' ∧ ∀ b, In b x.c → m'.readByte b = m.readByte b :=
    fun x hx => hs _ (List.mem_append.mpr (.inl (mem_blks hx).2))
  have hO : ∀ k ∈ μ.allocs, k ∈ l' ∧ ∀ b, In b k → m'.readByte b = m.readByte b :=
    fun k hk => hs _ (List.mem_append.mpr (.inr hk))
  exact ⟨hm, ha, fun k hk => (hO k hk).1, fun k hk b hb => ((hO k hk).2 b hb).trans (h.old k hk b hb),
    fun x hx => (h.good x (hc x hx)).keep h.wf (ha ▸ (hA x hx).1) (ha ▸ (hC x hx).1) (hA x hx).2 fun b hb _ => (hC x hx).2 b hb,
    (fun _ hx => nomatch hx), T.none _, hr⟩

/-- Such a call of the runtime. -/
theorem Hp.next {m m' : ByteMem} {l l' : List AllocBlock} {cs cs' lv : List Ch} {r r' : Nat} {s : String} {args : List LLVMVal}
    {v : Option LLVMVal} (h : Hp R T n w g μ m l cs lv r) (hn : s ∈ rtNames) (ho : O s args m = some ⟨v, m'⟩)
    (hm : WF m') (ha : m'.allocs = l') (hc : ∀ x ∈ cs', x ∈ cs) (hl : ∀ x ∈ lv, x ∈ cs')
    (hs : ∀ k ∈ blks cs' ++ μ.allocs, k ∈ l' ∧ ∀ b, In b k → m'.readByte b = m.readByte b) (hr : R.Room r' m') :
    Hp R T n w g μ m' l' cs' lv r' := by
  have h' := h.rest hm ha hc hs hr
  refine ⟨h'.wf, h'.allocs, h'.sub, h'.old, h'.good, hl, live_call hn ho h.live h.wf hm fun x hx => ?_, h'.room⟩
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
  · simp [evalOperand, lookupReg, bindReg, List.lookup]
  · have hb : (d' == d) = false := beq_eq_false_iff_ne.mpr h
    simp [evalOperand, lookupReg, bindReg, List.lookup, hb]

/-- `st'` is `st` with any memory. -/
structure Frame (st st' : ExecState) : Prop where
  globals : st'.globals = st.globals
  same : ∀ o, evalOperand st' o = evalOperand st o

theorem evalOperand_mem {st : ExecState} {m : ByteMem} (o : Operand) : evalOperand { st with mem := m } o = evalOperand st o := by
  induction o with
  | aggCons a b h1 h2 => simp only [evalOperand, h1, h2]
  | _ => rfl

end

end ThreadRules.LL
