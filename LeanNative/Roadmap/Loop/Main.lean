import LeanNative.Roadmap.Loop.LowerProof

/-! # The interpreter, run on `lower k`, returns `K.denote k` -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Statement -/

/-- The bytes of `b` lie at `p`, inside one live block of `m` if there are any. -/
structure Borrowed (m : ByteMem) (p : BitVec 64) (b : ByteArray) : Prop where
  small : b.size < 2 ^ 63
  live : b.size ≠ 0 → ∃ k ∈ m.allocs, k.base ≤ p.toNat ∧ p.toNat + b.size ≤ k.base + k.size
  bytes : Holds m p.toNat b

/-- `vals` are LLVM arguments for `xs`: a word is itself, a byte array is a pointer and a size.
Borrowed arrays may overlap each other. -/
inductive ArgsRep (m : ByteMem) : List PTy → List Arg → List LLVMVal → Prop where
  | nil : ArgsRep m [] [] []
  | word (w : IntWidth) (v : BitVec w.bits) {ps xs vs} (h : ArgsRep m ps xs vs) :
      ArgsRep m (.word w :: ps) (.word w v :: xs) (.bits w v :: vs)
  | bytes (b : ByteArray) (p : BitVec 64) {ps xs vs} (hb : Borrowed m p b)
      (h : ArgsRep m ps xs vs) :
      ArgsRep m (.bytes :: ps) (.bytes b :: xs) (.ptr p :: .bits .i64 (BitVec.ofNat 64 b.size) :: vs)

/-- The value `v` and the memory `m'` give the result `r` of a call made in memory `m`.
No live block of `m` has changed, and the only new block is the returned buffer. -/
def Returns (A : Allocator) (m : ByteMem) (r : Res) (v : LLVMVal) (m' : ByteMem) : Prop :=
  Keeps (fun _ => True) m m' ∧
  match r with
  | .word w x => v = .bits w x ∧ m'.allocs = m.allocs
  | .buf b => ∃ k, v = .ptr (BitVec.ofNat 64 k.base) ∧ m'.allocs = k :: m.allocs ∧ Sane k ∧
      (∀ k' ∈ m.allocs, Apart k k') ∧ A.Heap k ∧ b.size ≤ k.size ∧ Holds m' k.base b

/-! ## Arguments -/

theorem VRel.set {vm : VMap} {env : Env} {st : ExecState} (h : VRel vm env st) (v : Var)
    {b : BitVec v.1.bits} {o : Operand} (he : evalOperand st o = .bits v.1 b) :
    VRel (vm.set v o) (env.set v b) st := by
  intro u
  simp only [VMap.set]
  split
  · rename_i e; subst e; rw [Env.get_set_same]; exact he
  · rename_i e; rw [Env.get_set_ne _ _ e]; exact h u

theorem bind_ok {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (h : ArgsRep m ps xs vs) : ∀ {j : Nat} {vm : VMap} {env : Env} {st : ExecState},
    VBound (2 * j) vm → VRel vm env st →
    ∃ st', bindArgs st (lowerParams j ps) vs = some st' ∧ st'.mem = st.mem ∧
      Frame (2 * j) st st' ∧ VBound (2 * (j + ps.length)) (paramVars j ps vm) ∧
      VRel (paramVars j ps vm) (initVars j ps xs env).1 st' ∧ (initVars j ps xs env).2 = true ∧
      ∀ i b, xs[i]? = some (.bytes b) → i < ps.length ∧
        ∃ p, evalOperand st' (reg (2 * (j + i))) = .ptr p ∧ Borrowed m p b := by
  induction h with
  | nil =>
    intro j vm env st hb hv
    exact ⟨st, rfl, rfl, .refl _ _, hb, hv, rfl, fun i b h => by simp at h⟩
  | @word w v ps xs vs _ ih =>
    intro j vm env st hb hv
    have f : Frame (2 * j) st (bindReg st (rn (2 * j)) (.bits w v)) := .bind _ _ (Nat.le_refl _)
    obtain ⟨st', h1, h2, h3, h4, h5, h6, h7⟩ := ih (j := j + 1)
      ((hb.mono (by omega)).set (w, j) (.reg (2 * j) (by omega)))
      ((hv.frame hb f).set (w, j) (eval_reg_bind _ _ _))
    have hi : initVars j (.word w :: ps) (.word w v :: xs) env =
        initVars (j + 1) ps xs (env.set (w, j) v) := dite_eq_left rfl
    refine ⟨st', h1, h2, f.trans h3 (by omega), ?_, hi ▸ h5, hi ▸ h6, fun i b h => ?_⟩
    · exact h4.mono (by simp only [List.length_cons]; omega)
    · cases i with
      | zero => simp at h
      | succ i =>
        obtain ⟨h8, p, h9, h10⟩ := h7 i b (by simpa using h)
        exact ⟨by simp only [List.length_cons]; omega, p,
          by rw [show 2 * (j + (i + 1)) = 2 * (j + 1 + i) from by omega]; exact h9, h10⟩
  | @bytes b p ps xs vs hbo _ ih =>
    intro j vm env st hb hv
    let st1 := bindReg st (rn (2 * j)) (.ptr p)
    let st2 := bindReg st1 (rn (2 * j + 1)) (.bits .i64 (BitVec.ofNat 64 b.size))
    have f1 : Frame (2 * j) st st1 := .bind _ _ (Nat.le_refl _)
    have f2 : Frame (2 * j + 1) st1 st2 := .bind _ _ (Nat.le_refl _)
    have f : Frame (2 * j) st st2 := f1.trans f2 (Nat.le_succ _)
    obtain ⟨st', h1, h2, h3, h4, h5, h6, h7⟩ := ih (j := j + 1)
      ((hb.mono (by omega)).set (.i64, j) (.reg (2 * j + 1) (by omega)))
      ((hv.frame hb f).set (.i64, j) (b := BitVec.ofNat 64 b.size) (eval_reg_bind _ _ _))
    refine ⟨st', h1, h2, f.trans h3 (by omega), ?_, h5, h6, fun i b' h => ?_⟩
    · exact h4.mono (by simp only [List.length_cons]; omega)
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Arg.bytes.injEq] at h
        subst h
        refine ⟨by simp only [List.length_cons]; omega, p, ?_, hbo⟩
        rw [(Op.reg (n := 2 * (j + 1)) (2 * (j + 0)) (by omega)).eval h3]
        exact ((Op.reg (n := 2 * j + 1) (2 * j) (by omega)).eval f2).trans (eval_reg_bind _ _ _)
      | succ i =>
        obtain ⟨h8, p, h9, h10⟩ := h7 i b' (by simpa using h)
        exact ⟨by simp only [List.length_cons]; omega, p,
          by rw [show 2 * (j + (i + 1)) = 2 * (j + 1 + i) from by omega]; exact h9, h10⟩

/-- The state after the binding of the arguments. -/
def argSt (ps : List PTy) (xs : List Arg) : St :=
  { vars := (initVars 0 ps xs []).1, ok := (initVars 0 ps xs []).2 }

theorem enter_ok {A : Allocator} {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (hm : WF m) (h : ArgsRep m ps xs vs) {R : Nat} (hr : A.Room R m) {st : ExecState}
    (hst : st.mem = m) :
    ∃ st' ik ip, bindArgs st (lowerParams 0 ps) vs = some st' ∧
      Geo.OK ⟨A, inputBuf xs, R, m, fun _ => none, ik, ip⟩ ∧
      SRel ⟨A, inputBuf xs, R, m, fun _ => none, ik, ip⟩ (fun _ => .constNull)
        (paramVars 0 ps fun v => .constInt v.1 0) (2 * ps.length) st' (argSt ps xs) := by
  obtain ⟨st', h1, h2, _, h4, h5, h6, h7⟩ := bind_ok h (j := 0)
    (vm := fun v => .constInt v.1 0) (env := []) (st := st) (fun _ => .const _ _) (fun _ => rfl)
  have hin : ∀ j, ∃ q : AllocBlock × BitVec 64, (inputBuf xs j).size ≠ 0 →
      q.1 ∈ m.allocs ∧ q.1.base ≤ q.2.toNat ∧
      q.2.toNat + (inputBuf xs j).size ≤ q.1.base + q.1.size ∧
      Holds m q.2.toNat (inputBuf xs j) ∧ (inputBuf xs j).size < 2 ^ 63 ∧
      2 * j < 2 * ps.length ∧ evalOperand st' (reg (2 * j)) = .ptr q.2 := by
    intro j
    by_cases hz : (inputBuf xs j).size = 0
    · exact ⟨⟨⟨0, 0, 1, false⟩, 0⟩, fun h => absurd hz h⟩
    · have : ∃ b, xs[j]? = some (.bytes b) ∧ inputBuf xs j = b := by
        unfold inputBuf at hz ⊢
        split at hz
        · rename_i b e; exact ⟨b, e, by simp [e]⟩
        · exact absurd rfl hz
      obtain ⟨b, e, e'⟩ := this
      obtain ⟨h8, p, h9, h10⟩ := h7 j b e
      rw [e'] at hz ⊢
      obtain ⟨k, hk, h11, h12⟩ := h10.live hz
      exact ⟨⟨k, p⟩, fun _ => ⟨hk, h11, h12, h10.bytes, h10.small, by omega, by simpa using h9⟩⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice hin
  refine ⟨st', fun j => (q j).1, fun j => (q j).2, h1, ?_, ?_⟩
  · refine ⟨hm, fun h => by simp at h, fun h => by simp at h, fun {j} hj => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := hq j hj
    exact ⟨a1, fun _ => by simp, a2, a3, a4, a5⟩
  · refine ⟨by simpa using h4, h5, fun h => by simp at h, fun {j} hj => ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, a6, a7⟩ := hq j hj
      exact ⟨a6, a7⟩
    · have he : st'.mem = m := h2.trans hst
      rw [he]
      exact ⟨rfl, fun h => by simp at h, fun _ => rfl, fun _ _ _ _ _ => rfl, hr⟩

/-! ## Functions -/

/-- The return at the end of `lower k`. -/
def retT (k : K) : Terminator := .ret (some (k.out.ty, (lowerItems k).op))

theorem here_lower (k : K) {l' : Nat} (h : Fresh 1 l' (labs (lowerItems k).items)) :
    Here (lower k) (retT k) (lowerItems k).items := by
  intro pre t l ph r' e
  have hl : bn l ∈ labs (lowerItems k).items := by rw [e]; simp [labs]
  have h0 : (bn 0 == bn l) = false := by
    rw [beq_eq_false_iff_ne]; intro e'
    obtain ⟨i, e1, h1, _⟩ := h.2 _ hl
    have := bn_inj (e'.trans e1); omega
  have hf := find_block (T := retT k) pre r' t (bn l) ph (e ▸ h.1)
  rw [← e] at hf
  unfold Target findBlock lower
  simp only []
  rw [List.find?_cons_of_neg (by simpa using beq_eq_false_iff_ne.mp h0)]
  exact hf

theorem Runs.start {O : Oracle} {k : K} {st : ExecState} {res : CalleeRes}
    (h : Runs O (lower k) (retT k) (lowerItems k).items st 0 res) :
    ∃ entry rest, (lower k).blocks = entry :: rest ∧ ∃ F, ∀ f, F ≤ f → ∀ rc, CallOk O rc →
      execBlockBy rc (lower k) f st entry = res := by
  obtain ⟨f0, h⟩ := h
  refine ⟨_, _, rfl, f0 + 1, fun f hf rc ok => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨s, e, t⟩ := h g (by omega) rc ok
  rw [execBlock_eq (st' := s) (by exact e)]
  exact t

theorem Runs.ret {O : Oracle} {fn : LLVMFn} {st : ExecState} {cur n : Nat} {ty : LLVMType}
    {o : Operand} (oo : Op n o) :
    Runs O fn (.ret (some (ty, o))) [] st cur (.returned (some (evalOperand st o)) st.mem) :=
  ⟨0, fun _ _ _ _ => ⟨st, rfl, by simp only [split, stepTerm, oo.typed]⟩⟩

/-- The body of `lower k` returns the result, for all large fuels. -/
theorem lower_runs (A : Allocator) (k : K) {xs : List Arg} {vals : List LLVMVal} {m : ByteMem}
    (hm : WF m) (ha : ArgsRep m k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) m) {st : ExecState} (hst : st.mem = m) :
    ∃ st' v m', bindArgs st (lower k).params vals = some st' ∧ Returns A m (k.denote xs) v m' ∧
      Runs A.oracle (lower k) (retT k) (lowerItems k).items st' 0 (.returned (some v) m') := by
  obtain ⟨name, params, body, out⟩ := k
  obtain ⟨st0, ik, ip, h1, hG, hs⟩ := enter_ok hm ha hr hst
  let vm0 : VMap := paramVars 0 params fun v => .constInt v.1 0
  let n0 := 2 * params.length
  cases out with
  | word w e =>
    let k : K := ⟨name, params, body, .word w e⟩
    let c := lowerS body (fun _ => .constNull) vm0 n0 1 0
    have sb := lowerS_static body (pm := fun _ => .constNull) 1 0 hs.vb
    have hitems : (lowerItems k).items = c.items ++ ((lowerE c.vm e c.n).is.map .ins ++ []) := by
      rw [List.append_nil]; rfl
    have here := here_lower k (l' := c.l) (by
      rw [hitems, labs_append, List.append_nil, labs_ins, List.append_nil]; exact sb.fresh)
    rw [hitems] at here
    obtain ⟨st1, hs1, f1, run1⟩ := lowerS_ok body hG hs (by omega : 0 < 1) hb (Nat.le_refl _) here
    obtain ⟨⟨st2, r2, e2, f2, m2⟩, le2, op2⟩ := lowerE_ok e hs1.vb hs1.vr
    refine ⟨st0, evalOperand st2 (lowerE c.vm e c.n).op, st2.mem, h1, And.symm ⟨?_, ?_⟩⟩
    · rw [hitems]
      exact run1 _ (.instrs r2 (.ret op2))
    · rw [e2, m2]
      exact ⟨fun k' hk' _ a ha => hs1.mi.kept k' hk' (fun _ => by simp) a ha, rfl, hs1.mi.allocs⟩
  | buf size =>
    let k : K := ⟨name, params, body, .buf size⟩
    obtain ⟨⟨st1, r1, e1, f1, m1⟩, le1, op1⟩ := lowerE_ok size hs.vb hs.vr
    have hs1 := hs.regs f1 m1 le1
    obtain ⟨z, hz⟩ : ∃ z : BitVec 64, z = size.eval (argSt params xs).vars := ⟨_, rfl⟩
    have e1' : evalOperand st1 (lowerE vm0 size n0).op = .bits .i64 z := by rw [hz]; exact e1
    let r := lowerE vm0 size n0
    let s1 := (argSt params xs).push 0 z.toNat
    have hrun : k.run xs = body.exec (inputBuf xs) s1 := by subst hz; rfl
    have hlat := exec_later (inputBuf xs) body s1
    have hok : (body.exec (inputBuf xs) s1).ok = true := hrun ▸ hb
    have huse : (body.exec (inputBuf xs) s1).used ≤ k.used xs := by
      rw [← hrun]; exact Nat.le_refl _
    obtain ⟨kb, m', hcall, hheap, hsane, hold, hal, hkeep, hG', hs2⟩ := alloc_enter hG hs1 0 z
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (hlat.1 hok)).2) (Nat.le_trans hlat.2 huse)
    let pm := pushPtr (fun _ => .constNull) 0 (reg r.n)
    let c := lowerS body pm vm0 (r.n + 1) 1 0
    have sb := lowerS_static body (pm := pm) 1 0 hs2.vb
    have hitems : (lowerItems k).items =
        r.is.map .ins ++ (.ins (callocI r.n r.op) :: (c.items ++ [])) := by
      simp only [lowerItems, k, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil]
      rfl
    have here := here_lower k (l' := c.l) (by
      rw [hitems, labs_append, labs_ins]
      simp only [labs, List.append_nil, List.nil_append]; exact sb.fresh)
    rw [hitems] at here
    obtain ⟨st3, hs3, f3, run3⟩ := lowerS_ok body hG' hs2 (by omega : 0 < 1) hok huse
      here.right.tail
    have hlay : (Geo.push ⟨A, inputBuf xs, k.used xs, m, fun _ => none, ik, ip⟩ 0 kb m').lay 0 =
        some kb := rfl
    have hp : Op c.n (reg r.n) ∧ evalOperand st3 (reg r.n) = .ptr (BitVec.ofNat 64 kb.base) :=
      hs3.pb hlay
    refine ⟨st0, evalOperand st3 (reg r.n), st3.mem, h1, And.symm ⟨?_, ?_⟩⟩
    · rw [hitems]
      exact .instrs r1 (.ins (fun rc ok => step_calloc ok st1 r.n op1 e1' hcall)
        (run3 _ (.ret hp.1)))
    · obtain ⟨p1, _, p3⟩ := hs3.mi.priv hlay
      have hd : k.denote xs = .buf ((body.exec (inputBuf xs) s1).bufs.get 0) := by
        rw [← hrun]; rfl
      rw [hp.2, hd]
      refine ⟨fun k' hk' _ a ha => ?_, kb, rfl, hs3.mi.allocs.trans hal, hsane, hold, hheap, p1, p3⟩
      have hne : ∀ b, (if b = 0 then some kb else none) ≠ some k' := fun b h => by
        split at h
        · obtain rfl := Option.some.inj h
          exact (hold _ hk').ne hsane hsane rfl
        · cases h
      refine (hs3.mi.kept k' ?_ hne a ha).trans ((hkeep k' hk' a ha).trans ?_)
      · show k' ∈ m'.allocs
        rw [hal]; exact List.mem_cons_of_mem _ hk'
      · exact hs1.mi.kept k' hk' (fun _ => by simp) a ha

/-- A module that contains `lower k` and leaves the allocator external. -/
structure Hosts (M : LLVMModule) (k : K) : Prop where
  self : M.fns.find? (fun f => f.name == k.name) = some (lower k)
  calloc : M.fns.find? (fun f => f.name == "calloc") = none
  free : M.fns.find? (fun f => f.name == "free") = none

theorem callOk_run (A : Allocator) {M : LLVMModule} {k : K} (h : Hosts M k) (f : Nat) :
    CallOk A.oracle (fun s d c r g a => runCallWith M (f + 1) s d c r g a A.oracle) := by
  intro st d cc ty g args hg
  rcases hg with rfl | rfl
  · have h1 : ("calloc" == "llvm.trap") = false := by decide
    have h2 : intrinsicResult "calloc" args = none := by unfold intrinsicResult; rfl
    simp only [runCallWith, h1, h2, h.calloc, Bool.false_eq_true, ite_false, extCall]
    cases A.oracle _ args st.mem <;> rfl
  · have h1 : ("free" == "llvm.trap") = false := by decide
    have h2 : intrinsicResult "free" args = none := by unfold intrinsicResult; rfl
    simp only [runCallWith, h1, h2, h.free, Bool.false_eq_true, ite_false, extCall]
    cases A.oracle _ args st.mem <;> rfl

theorem intrinsic_none {g : GlobalSym} (h : reserved.contains g = false) (args : List LLVMVal) :
    (g == "llvm.trap") = false ∧ intrinsicResult g args = none := by
  simp only [reserved, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  refine ⟨beq_eq_false_iff_ne.mpr h1, ?_⟩
  unfold intrinsicResult
  split <;> first | rfl | exact absurd rfl ‹_›

/-- **Correctness of the lowering.** A call of `lower k` returns `K.denote k`, for every
allocator that keeps the contract, whenever the run of `k` stays in bounds. -/
theorem lower_correct (A : Allocator) (k : K) (M : LLVMModule) (hc : k.check = true)
    (hM : Hosts M k) {xs : List Arg} {vals : List LLVMVal} (st : ExecState) (hm : WF st.mem)
    (ha : ArgsRep st.mem k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) st.mem) :
    ∃ F v m', Returns A st.mem (k.denote xs) v m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc k.out.ty k.name vals A.oracle =
        .inr (bindReg { st with mem := m' } dst v) := by
  obtain ⟨st', v, m', h1, h2, h3⟩ := lower_runs A k hm ha hb hr
    (st := { mem := st.mem, globals := st.globals }) rfl
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  refine ⟨F + 2, v, m', h2, fun f hf dst => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have hn : reserved.contains k.name = false := by
    simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
  obtain ⟨n1, n2⟩ := intrinsic_none hn vals
  have h6 := h5 (g + 2) (by omega) _ (callOk_run A hM g)
  have hcc : ((lower k).cc != .ccc) = false := rfl
  simp only [runCallWith, n1, n2, hM.self, Bool.false_eq_true, ite_false, hcc, h4, h1]
  simp only [runCallWith] at h6
  rw [h6]

theorem lowerModule_hosts {k : K} (hc : k.check = true) : Hosts (lowerModule k) k := by
  have hn : reserved.contains k.name = false := by
    simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
  simp only [reserved, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff]
    at hn
  obtain ⟨_, _, _, _, _, _, _, h1, h2⟩ := hn
  refine ⟨?_, ?_, ?_⟩
  · simp [lowerModule, lower]
  · simpa [lowerModule, lower] using h1
  · simpa [lowerModule, lower] using h2

/-- The same for a whole program: `execFn` on the module `lowerModule k`, in empty memory. -/
theorem lower_exec (A : Allocator) (k : K) (hc : k.check = true) {xs : List Arg}
    {vals : List LLVMVal} (ha : ArgsRep {} k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) {}) :
    ∃ F v m', Returns A {} (k.denote xs) v m' ∧ ∀ f, F ≤ f →
      execFn (lowerModule k) (lower k) vals f A.oracle = .returned (some v) := by
  have hm : WF ({} : ByteMem) := ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩
  obtain ⟨st', v, m', h1, h2, h3⟩ := lower_runs A k hm ha hb hr (st := { mem := {}, globals := [] }) rfl
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  refine ⟨F + 1, v, m', h2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hi : initGlobals (lowerModule k) = some ({}, []) := rfl
  have h6 := h5 (g + 1) (by omega) _ (callOk_run A (lowerModule_hosts hc) g)
  simp only [execFn, hi, h4, h1, execBlock, h6, calleeResToOutcome]

end LeanNative.Loop
