import LeanNative.Proofs.Par.LL.Code

/-!
# The LLVM blocks of a word loop

`loop_code`: whenever the code generator accepts `K.body` in a fresh state, the function has exactly the
blocks of `blocksOf`, and their instructions compute count, start value, one turn and the result.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim (OpOldJ RegBelowJ RegBelow lookupVar_bindVar evalOperand_prevJ
  evalTypedOperand_of_opOldJ jpPhiReg_freshJ jpPhiReg_inj blkLabel_inj entry_ne entry_ne_jpLabel blkLabel_ne_jpLabel)
open LeanNative.Replace (K Exp loopParams)

/-- Old registers, the memory and the symbols are the same. -/
structure Old (st : LowerState) (σ σ' : ExecState) : Prop where
  regs : ∀ r, RegBelowJ st.nextTmp st.nextJpUid r → lookupReg σ' r = lookupReg σ r
  mem : σ'.mem = σ.mem
  globals : σ'.globals = σ.globals

theorem Same.old {st : LowerState} {σ σ' : ExecState} (h : Same st σ σ') : Old st σ σ' := ⟨h.regs, h.mem, h.globals⟩

theorem Old.trans {st st1 : LowerState} {σ σ1 σ2 : ExecState} (h : Old st σ σ1) (h' : Old st1 σ1 σ2)
    (ht : st.nextTmp ≤ st1.nextTmp) (hu : st.nextJpUid ≤ st1.nextJpUid) : Old st σ σ2 :=
  ⟨fun r hr => (h'.regs r (by
      rcases hr with hr | ⟨u, p, h1, h2⟩
      · exact .inl (hr.mono ht)
      · exact .inr ⟨u, p, Nat.lt_of_lt_of_le h1 hu, h2⟩)).trans (h.regs r hr),
    h'.mem.trans h.mem, h'.globals.trans h.globals⟩

theorem Old.prev {st : LowerState} {σ σ' : ExecState} (h : Old st σ σ') (p : Option BlockLabel) :
    Old st σ { σ' with prevBlock := p } := ⟨h.regs, h.mem, h.globals⟩

theorem Old.eval {st : LowerState} {σ σ' : ExecState} (h : Old st σ σ') {op : Operand}
    (ho : OpOldJ st.nextTmp st.nextJpUid op) : evalOperand σ' op = evalOperand σ op := by
  rcases ho with ⟨r, rfl, hr⟩ | ⟨w, b, rfl⟩
  · simp only [evalOperand, h.regs r hr]
  · rfl

/-- The pieces of the code of a loop. -/
structure Pieces where
  pre : List LLVMInstr
  zero : Operand
  init : Operand
  bit : RegName
  count : Operand
  iv : RegName
  av : RegName
  step : List LLVMInstr
  next : Operand
  acc : Operand
  fin : List LLVMInstr
  res : Operand

def blocksOf (P : Pieces) (pre : List LLVMInstr) : List LLVMBlock :=
  [{ label := "entry", phis := [], body := pre ++ P.pre, term := .br (jpLabel 0) },
   { label := jpLabel 0,
     phis := [{ dst := P.iv, ty := .int .i64, incomings := [(P.zero, "entry"), (P.next, blkLabel 0)] },
       { dst := P.av, ty := .int .i64, incomings := [(P.init, "entry"), (P.acc, blkLabel 0)] }],
     body := [.icmp P.bit .ult (.int .i64) (.reg P.iv) P.count], term := .condBr (.reg P.bit) (blkLabel 0) (blkLabel 1) },
   { label := blkLabel 0, phis := [], body := P.step, term := .br (jpLabel 0) },
   { label := blkLabel 1, phis := [], body := P.fin, term := .ret (some (.int .i64, P.res)) }]

/-- The same pieces with the operations on arrays written as loads. -/
def Pieces.low (P : Pieces) : Pieces := { P with pre := LL.low P.pre, step := LL.low P.step, fin := LL.low P.fin }

theorem blocks_low (P : Pieces) (pre : List LLVMInstr) :
    (blocksOf P pre).map (fun b => { b with body := b.body.flatMap readOp }) = blocksOf P.low (LL.low pre) := by
  simp [blocksOf, Pieces.low, LL.low, readOp]

/-- A state of the code generator before the first block. -/
structure Fresh (st : LowerState) : Prop where
  jps : st.allJps = []
  act : st.activeJps = []
  blocks : st.blocks = []
  blk : st.nextBlk = 0
  uid : st.nextJpUid = 0
  arm : st.armCountdown = false
  watch : st.countdownUid = none
  fast : st.fastArmUid = none

theorem Fresh.grow {st st1 : LowerState} {c : Nat} (h : Fresh st) (g : Grow st st1 c) : Fresh st1 := by
  rw [g.eq]; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

/-- Only the variables matter for `lookupVar?`. -/
theorem hf_look {st : LowerState} {x : VarId} {r : Option (LNIRType × Operand)} (h : st.lookupVar? x = r)
    {s : LowerState} (h1 : s.varTys = st.varTys) (h2 : s.varOps = st.varOps) : s.lookupVar? x = r := by
  rw [← h, LowerState.lookupVar?, LowerState.lookupVar?, h1, h2]

/-- The join point of the loop. -/
def info (st : LowerState) (c : Nat) (body : Code) (inc : List (BlockLabel × List Operand)) (el : Bool) : JPInfo :=
  { uid := 0, origId := 0, params := loopParams (c + 1), body, capVars := st.varTys, capOps := st.varOps,
    capActiveJps := [(0, 0)], incoming := inc, backedge := [], elaborated := el }

/-- The state after the jump into the loop. -/
def entered (st : LowerState) (c : Nat) (body : Code) (acc : List LLVMInstr) (o0 oz : Operand) : LowerState :=
  { st with activeJps := [(0, 0)], nextJpUid := 1, allJps := [info st c body [("entry", [o0, oz])] false],
            blocks := [{ label := "entry", phis := [], body := acc, term := .br (jpLabel 0) }] }

theorem enter_code {st s1 : LowerState} {F : Nat} {acc : List LLVMInstr} {c z : Nat} {body : Code} {o0 oz : Operand}
    (hf : Fresh st) (h0 : Look st i64 c o0) (hz : Look st i64 z oz)
    (h : lowerCodeCFG (.int .i64) F "entry" [] acc st (.jp 0 (loopParams (c + 1)) body (.jmp 0 [c, z])) = some s1) :
    s1 = entered st c body acc o0 oz := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hf
  have l0 := h0.look
  have lz := hz.look
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
  simp [lowerCodeCFG, LowerState.registerJP, LowerState.recordJump, hasNoDupNat, loopParams, a1, a2, a3, a5, a6, a7, a8,
    hf_look l0, hf_look lz, llvmTypeOfLNIR, LowerState.addBlock] at h
  rw [← h]
  simp [entered, info, loopParams, a6, a7, a8]

/-! ## The same variables in a later state -/

/-- Same variables, and at least as many registers used. -/
structure Later (st st1 : LowerState) : Prop where
  tys : st1.varTys = st.varTys
  ops : st1.varOps = st.varOps
  tmp : st.nextTmp ≤ st1.nextTmp
  uid : st.nextJpUid ≤ st1.nextJpUid

theorem Look.later {st st1 : LowerState} {ty : LNIRType} {x : VarId} {o : Operand} (h : Look st ty x o) (l : Later st st1) :
    Look st1 ty x o := ⟨hf_look h.look l.tys l.ops, h.old.mono l.tmp l.uid⟩

theorem Vars.later {np : Nat} {iv av : VarId} {st st1 : LowerState} {c : Nat} (h : Vars np iv av st c) (l : Later st st1) :
    Vars np iv av st1 c :=
  ⟨fun p hp => (h.param p hp).imp fun _ k => k.later l, h.idx.imp fun _ k => k.later l, h.acc.imp fun _ k => k.later l, h.np, h.iv, h.av⟩

theorem Is.later {st st1 : LowerState} {σ σ1 : ExecState} {x : VarId} {v : UInt64} (h : Is st σ x v)
    (hl : ∃ o, Look st i64 x o) (l : Later st st1) (s : Old st σ σ1) : Is st1 σ1 x v := by
  intro o ho
  obtain ⟨o', k⟩ := hl
  have e := ho.look
  rw [(k.later l).look] at e
  cases e
  exact (s.eval k.old).trans (h _ k)

theorem Holds.later {np : Nat} {iv av : VarId} {st st1 : LowerState} {σ σ1 : ExecState}
    {ws : Nat → UInt64} {i a : UInt64} {c : Nat} (h : Holds np iv av st σ ws i a)
    (hv : Vars np iv av st c) (l : Later st st1) (s : Old st σ σ1) : Holds np iv av st1 σ1 ws i a :=
  ⟨fun p hp => (h.param p hp).later (hv.param p hp) l s, h.idx.later hv.idx l s, h.acc.later hv.acc l s⟩

/-! ## One turn -/

theorem typed_prev {nt nj : Nat} {σ : ExecState} {o : Operand} (h : OpOldJ nt nj o) (q : Option BlockLabel) (ty : LLVMType) :
    evalTypedOperand { σ with prevBlock := q } ty o = evalOperand σ o :=
  (evalTypedOperand_of_opOldJ _ ty h).trans (evalOperand_prevJ σ q h)

theorem cfg_ret {t s : LowerState} {F : Nat} {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {x : VarId}
    {o : Operand} (hx : Look t i64 x o) (h : lowerCodeCFG (.int .i64) F lbl phis acc t (.ret x) = some s) :
    s = t.addBlock { label := lbl, phis := phis, body := acc, term := .ret (some (.int .i64, o)) } := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F => 
    simp [lowerCodeCFG, hx.look, llvmTypeOfLNIR, intWidthOfScalar] at h
    exact h.symm

theorem cfg_jmp {u s : LowerState} {F c0 : Nat} {lbl : BlockLabel} {acc : List LLVMInstr} {x y : VarId} {J : JPInfo}
    {o1 o2 : Operand} (ha : u.activeJps = [(0, 0)]) (hj : u.allJps = [J]) (hu : J.uid = 0)
    (hp : J.params = loopParams c0) (hd : u.countdownUid = none) (hx : Look u i64 x o1) (hy : Look u i64 y o2)
    (h : lowerCodeCFG (.int .i64) F lbl [] acc u (.jmp 0 [x, y]) = some s) :
    s = { u with allJps := [{ J with incoming := J.incoming ++ [(lbl, [o1, o2])] }],
                 blocks := u.blocks ++ [{ label := lbl, phis := [], body := acc, term := .br (jpLabel 0) }] } := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp [lowerCodeCFG, LowerState.recordJump, ha, hj, hu, hp, hd, loopParams, hx.look, hy.look, llvmTypeOfLNIR, LowerState.addBlock] at h
    rw [← h]
    simp [ha, hu, hp, hd, loopParams]

/-- What the three blocks of the loop compute, from a state `σ` after the phis. -/
def TurnRuns (iv av n : VarId) (t : LowerState) (k : K) (oi on : Operand) (insS insR : List LLVMInstr)
    (o1 o2 r : Operand) : Prop :=
  ∀ rc σ vs ws i a N, Holds k.params.length iv av t σ ws i a → Is t σ n N → Fits k.params vs ws σ.mem →
    ∃ σ2, execInstrsBy rc σ [.icmp (tmpReg t.nextTmp) .ult (.int .i64) oi on] = .inr σ2 ∧
      evalOperand σ2 (.reg (tmpReg t.nextTmp)) = .bits .i1 (BitVec.ofBool (decide (i < N))) ∧ Old t σ σ2 ∧
      (k.step.Runs k.params vs i a → ∀ p, ∃ σ3, execInstrsBy rc { σ2 with prevBlock := p } (low insS) = .inr σ3 ∧ Old t σ σ3 ∧
        ∀ q, evalTypedOperand { σ3 with prevBlock := q } (.int .i64) o1 = .bits .i64 (i + 1).toBitVec ∧
          evalTypedOperand { σ3 with prevBlock := q } (.int .i64) o2 = .bits .i64 (k.step.eval vs i a).toBitVec) ∧
      (k.result.Runs k.params vs i a → ∀ p, ∃ σ4, execInstrsBy rc { σ2 with prevBlock := p } (low insR) = .inr σ4 ∧ Old t σ σ4 ∧
        evalTypedOperand σ4 (.int .i64) r = .bits .i64 (k.result.eval vs i a).toBitVec)

theorem turn_code {t s : LowerState} {k : K} (hps : ∀ x ∈ k.params, x = .u64 ∨ x = .bytes) (hw : k.wf = true) {iv av n : VarId}
    {c c0 F : Nat} {J : JPInfo} {oi on : Operand} (hs : .bytes ∈ k.params → Sig t) (hv : Vars k.params.length iv av t c) (hi : Look t i64 iv oi) (hn : Look t i64 n on)
    (hb : t.nextBlk = 0) (ha : t.activeJps = [(0, 0)]) (hj : t.allJps = [J]) (hu : J.uid = 0)
    (hp : J.params = loopParams c0) (hd : t.countdownUid = none)
    (h : lowerCodeCFG (.int .i64) F (jpLabel 0) [] [] t (k.turn n iv av c) = some s) :
    ∃ insS insR o1 o2 r, TurnRuns iv av n t k oi on insS insR o1 o2 r ∧
      (∀ i ∈ low insS, isCall i = false) ∧ (∀ i ∈ low insR, isCall i = false) ∧
      s.allJps = [{ J with incoming := J.incoming ++ [(blkLabel 0, [o1, o2])] }] ∧
      s.blocks = t.blocks ++ [
        { label := jpLabel 0, phis := [], body := [.icmp (tmpReg t.nextTmp) .ult (.int .i64) oi on],
          term := .condBr (.reg (tmpReg t.nextTmp)) (blkLabel 0) (blkLabel 1) },
        { label := blkLabel 0, phis := [], body := insS, term := .br (jpLabel 0) },
        { label := blkLabel 1, phis := [], body := insR, term := .ret (some (.int .i64, r)) }] := by
  simp only [K.wf, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
  let t4 : LowerState := { t with nextTmp := t.nextTmp + 1, nextBlk := 2, blocks := t.blocks ++ [
    { label := jpLabel 0, phis := [], body := [.icmp (tmpReg t.nextTmp) .ult (.int .i64) oi on],
      term := .condBr (.reg (tmpReg t.nextTmp)) (blkLabel 0) (blkLabel 1) }] }
  have L4 : Later t t4 := ⟨rfl, rfl, Nat.le_succ _, Nat.le_refl _⟩
  have h' : ∃ s5, lowerCodeCFG (.int .i64) F (blkLabel 0) [] [] t4 (k.step.code iv av c fun s c =>
      .letLit c i64 (.word .i64 1#64) <| .letOp (c + 1) i64 (.add .i64) [iv, c] <| .jmp 0 [c + 1, s]) = some s5 ∧
      lowerCodeCFG (.int .i64) F (blkLabel 1) [] [] { s5 with varTys := t.varTys, varOps := t.varOps, activeJps := t.activeJps }
        (k.result.code iv av (c + k.step.fresh + 2) fun r _ => .ret r) = some s := by
    simp [K.turn, lowerCodeCFG, lowerGuardCond, hi.look, hn.look, LowerState.freshTmp, LowerState.freshBlk, LowerState.addBlock,
      hb, intWidthOfScalar, Option.bind_eq_some_iff] at h
    exact h
  obtain ⟨s5, e1, e2⟩ := h'
  obtain ⟨i1, s1, x, ox, c1, g1, -, x1, l1, n1, r1⟩ := exp_code (st := t4) hps k.step w3 (fun m => ⟨(hs m).loc, (hs m).ext⟩) (hv.later L4)
  rw [c1, cfg_lit] at e1
  have gl := grow_var s1 (c + k.step.fresh) i64 (.constInt .i64 1#64) (Nat.le_refl _)
  have ll := look_lit s1 (c + k.step.fresh) 1#64
  obtain ⟨oi4, li⟩ := (hv.later L4).idx
  have li4 := hi.later L4
  have hlt : c ≤ c + k.step.fresh := Nat.le_add_right _ _
  have li1 := (li4.grow g1 hv.iv).grow gl (Nat.lt_of_lt_of_le hv.iv hlt)
  obtain ⟨i2, s2, o1, c2, g2, l2, n2, r2⟩ := op_code (c + k.step.fresh + 1) li1 ll .add
  have c2' : lowerPrimOp (s1.bindVar (c + k.step.fresh) i64 (.constInt .i64 1#64)) (c + k.step.fresh + 1) i64 (.add .i64)
      [iv, c + k.step.fresh] = some (i2, s2) := c2
  rw [cfg_letOp c2'] at e1
  have g12 : Grow t4 s2 c := (g1.trans gl hlt).trans g2 (Nat.le_trans hlt (Nat.le_succ _))
  have lx := (l1.grow gl x1).grow g2 (Nat.lt_succ_of_lt x1)
  have E1 := cfg_jmp (J := J) (c0 := c0) (by rw [g12.eq]; exact ha) (by rw [g12.eq]; exact hj) hu hp (by rw [g12.eq]; exact hd) l2 lx e1
  have L5 : Later t { s5 with varTys := t.varTys, varOps := t.varOps, activeJps := t.activeJps } :=
    ⟨rfl, rfl, by rw [E1]; exact Nat.le_trans L4.tmp g12.tmp, by rw [E1, g12.eq]; exact Nat.le_refl _⟩
  have S5 : .bytes ∈ k.params → Sig { s5 with varTys := t.varTys, varOps := t.varOps, activeJps := t.activeJps } := fun m =>
    ⟨by rw [E1, g12.eq]; exact (hs m).loc, by rw [E1, g12.eq]; exact (hs m).ext⟩
  obtain ⟨i6, s6, y, oy, c6, g6, -, y6, l6, n6, r6⟩ := exp_code hps k.result w4 S5
    ((hv.later L5).grow (.refl _ _) (Nat.le_trans hlt (Nat.le_add_right _ 2)))
  rw [c6] at e2
  have E2 := cfg_ret l6 e2
  refine ⟨[] ++ i1 ++ i2, [] ++ i6, o1, ox, oy, ?_, ?_, ?_, ?_, ?_⟩
  · intro rc σ vs ws i a N H HN M
    refine ⟨bindReg σ (tmpReg t.nextTmp) (.bits .i1 (BitVec.ofBool (decide (i < N)))), ?_, eval_bind .., ?_, ?_, ?_⟩
    · simp only [execInstrsBy, stepInstrBy, H.idx oi hi, HN on hn]
      show Sum.inr _ = Sum.inr _
      congr 3
      show (if decide (i < N) = true then 1#1 else 0#1) = _
      cases decide (i < N) <;> rfl
    · exact ((Same.refl t σ).bind _ (fresh_tmp (Nat.le_refl _))).old
    · intro runs p
      have O4 : Old t σ { bindReg σ (tmpReg t.nextTmp) (.bits .i1 (BitVec.ofBool (decide (i < N)))) with prevBlock := p } :=
        ((Same.refl t σ).bind _ (fresh_tmp (Nat.le_refl _))).old.prev p
      have H4 := H.later hv L4 O4
      obtain ⟨σ1, q1, v1, m1⟩ := r1 rc _ vs ws i a H4 M runs
      have m1l : Same s1 σ1 σ1 := .refl _ _
      obtain ⟨σ2, q2, v2, m2⟩ := r2 rc σ1 i 1 ((m1.eval li4.old).trans (H4.idx _ li4)) rfl
      have m2' : Same t4 _ σ2 := m1.trans (g1.trans gl hlt) m2
      refine ⟨σ2, by simp only [low, List.nil_append, List.flatMap_append, readOp_id n2]; exact exec_append q1 q2, O4.trans m2'.old L4.tmp L4.uid, fun q => ⟨?_, ?_⟩⟩
      · exact (typed_prev l2.old _ _).trans v2
      · exact (typed_prev lx.old _ _).trans ((m2.eval (l1.grow gl x1).old).trans v1)
    · intro runs p
      have O4 : Old t σ { bindReg σ (tmpReg t.nextTmp) (.bits .i1 (BitVec.ofBool (decide (i < N)))) with prevBlock := p } :=
        ((Same.refl t σ).bind _ (fresh_tmp (Nat.le_refl _))).old.prev p
      obtain ⟨σ1, q1, v1, m1⟩ := r6 rc _ vs ws i a (H.later hv L5 O4) M runs
      exact ⟨σ1, q1, O4.trans m1.old L5.tmp L5.uid, (evalTypedOperand_of_opOldJ _ _ l6.old).trans v1⟩
  · simp only [low, List.nil_append, List.flatMap_append, readOp_id n2]; exact noCall_append n1 n2
  · exact n6
  · rw [E2]
    show s6.allJps = _
    rw [g6.eq, E1]
  · rw [E2]
    show s6.blocks ++ _ = _
    rw [g6.eq, E1, g12.eq]
    simp [t4]

/-! ## The whole function -/

theorem step_rc {i : LLVMInstr} (h : isCall i = false) (rc rc' : RunCall) (σ : ExecState) :
    stepInstrBy rc σ i = stepInstrBy rc' σ i := by
  cases i <;> first | rfl | simp [isCall] at h

/-- Code without calls does not ask the handler of calls. -/
theorem exec_rc {is : List LLVMInstr} (h : ∀ i ∈ is, isCall i = false) (rc rc' : RunCall) :
    ∀ σ, execInstrsBy rc σ is = execInstrsBy rc' σ is := by
  induction is with
  | nil => intro σ; rfl
  | cons i r ih =>
    intro σ
    simp only [execInstrsBy, step_rc (h i (.head _)) rc rc' σ]
    split
    · rfl
    · exact ih (fun j hj => h j (.tail _ hj)) _

/-- The loop as its semantics needs it: `Good` holds in every state between two blocks. -/
structure Runs (k : K) (vs : List LeanNative.Replace.Val) (P : Pieces) (σ0 : ExecState) (Good : ExecState → Prop) : Prop where
  mem : ∀ σ, Good σ → σ.mem = σ0.mem
  enter : ∃ σ', (∀ rc, execInstrsBy rc σ0 P.pre = .inr σ') ∧ ∀ q, Good { σ' with prevBlock := q } ∧
    evalTypedOperand { σ' with prevBlock := q } (.int .i64) P.zero = .bits .i64 (0 : UInt64).toBitVec ∧
    evalTypedOperand { σ' with prevBlock := q } (.int .i64) P.init = .bits .i64 (k.init.eval vs 0 0).toBitVec
  turn : ∀ σ (i a : UInt64), Good σ → (k.result.Runs k.params vs i a) → ∃ σ2,
    (∀ rc, execInstrsBy rc (bindReg (bindReg σ P.iv (.bits .i64 i.toBitVec)) P.av (.bits .i64 a.toBitVec))
      [.icmp P.bit .ult (.int .i64) (.reg P.iv) P.count] = .inr σ2) ∧
    evalOperand σ2 (.reg P.bit) = .bits .i1 (BitVec.ofBool (decide (i < k.count.eval vs 0 0))) ∧
    (k.step.Runs k.params vs i a → ∀ p, ∃ σ3, (∀ rc, execInstrsBy rc { σ2 with prevBlock := p } P.step = .inr σ3) ∧ ∀ q,
      Good { σ3 with prevBlock := q } ∧
      evalTypedOperand { σ3 with prevBlock := q } (.int .i64) P.next = .bits .i64 (i + 1).toBitVec ∧
      evalTypedOperand { σ3 with prevBlock := q } (.int .i64) P.acc = .bits .i64 (k.step.eval vs i a).toBitVec) ∧
    (∀ p, ∃ σ4, (∀ rc, execInstrsBy rc { σ2 with prevBlock := p } P.fin = .inr σ4) ∧ σ4.mem = σ0.mem ∧
      evalTypedOperand σ4 (.int .i64) P.res = .bits .i64 (k.result.eval vs i a).toBitVec)

/-- An expression that may not use the loop variables does not depend on them. -/
theorem eval_free {ps : List LeanNative.Replace.Ty} {ui ua : Bool} (vs : List LeanNative.Replace.Val) {i i' a a' : UInt64}
    (hi : ui = true → i = i') (ha : ua = true → a = a') (e : Exp) (h : e.wf ps ui ua = true) : e.eval vs i a = e.eval vs i' a' := by
  induction e with
  | lit | param | size => rfl
  | idx => exact hi h
  | acc => exact ha h
  | bin op a b iha ihb => simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.eval, iha h.1, ihb h.2]
  | ite c a b t e iha ihb iht ihe =>
    simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [Exp.eval, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2]
  | read p j ih => simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.eval, ih h.2]

theorem runs_free {ps : List LeanNative.Replace.Ty} {ui ua : Bool} (vs : List LeanNative.Replace.Val) {i i' a a' : UInt64}
    (hi : ui = true → i = i') (ha : ua = true → a = a') (e : Exp) (h : e.wf ps ui ua = true) : e.Runs ps vs i a ↔ e.Runs ps vs i' a' := by
  induction e with
  | lit | param | size | idx | acc => exact Iff.rfl
  | bin op a b iha ihb => simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.Runs, iha h.1, ihb h.2]
  | ite c a b t e iha ihb iht ihe =>
    simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [Exp.Runs, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2]
  | read p j ih =>
    simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [Exp.Runs, ih h.2, eval_free vs hi ha j h.2]

/-- The state in which the body of the loop is lowered. -/
def inLoop (st : LowerState) (c : Nat) (body : Code) (acc : List LLVMInstr) (o0 oz : Operand) : LowerState :=
  { entered st c body acc o0 oz with
    allJps := [info st c body [("entry", [o0, oz])] true]
    varTys := (c + 2, i64) :: (c + 1, i64) :: st.varTys
    varOps := (c + 2, .reg (jpPhiReg 0 (c + 2))) :: (c + 1, .reg (jpPhiReg 0 (c + 1))) :: st.varOps }

theorem drain_enter {st s2 : LowerState} {c B C : Nat} {body : Code} {acc : List LLVMInstr} {o0 oz : Operand}
    (hf : Fresh st) (h : drainDeferredJPs (.int .i64) B C (entered st c body acc o0 oz) = some s2) :
    ∃ s3 B', lowerCodeCFG (.int .i64) C (jpLabel 0) [] [] (inLoop st c body acc o0 oz) body = some s3 ∧
      drainDeferredJPs (.int .i64) B' C s3 = some s2 := by
  cases B with
  | zero => simp [drainDeferredJPs] at h
  | succ B =>
    simp [drainDeferredJPs, entered, info, loopParams, LowerState.bindVar, countdownWatch, hf.fast, Option.bind_eq_some_iff] at h
    obtain ⟨s3, h1, h2⟩ := h
    refine ⟨s3, B, ?_, h2⟩
    rw [← h1]
    simp [inLoop, entered, info, loopParams, hf.fast, hf.watch]

theorem drain_done {ty : LLVMType} {s s2 : LowerState} {B C : Nat} (hj : ∀ J ∈ s.allJps, J.elaborated = true)
    (h : drainDeferredJPs ty B C s = some s2) : s2 = s := by
  cases B with
  | zero => simp [drainDeferredJPs] at h
  | succ B =>
    have : s.allJps.find? (fun info => !info.incoming.isEmpty && !info.elaborated) = none := by
      rw [List.find?_eq_none]
      intro J hJ
      simp [hj J hJ]
    simp only [drainDeferredJPs, this, Option.some.injEq] at h
    exact h.symm

theorem loop_code {st s1 s2 : LowerState} {k : K} (hps : ∀ x ∈ k.params, x = .u64 ∨ x = .bytes) (hw : k.wf = true)
    (h0 : 0 < k.params.length) (hf : Fresh st) (hs : .bytes ∈ k.params → Sig st) (hv : ∀ p, p < k.params.length → ∃ o, Look st i64 p o)
    {F B C : Nat} {acc : List LLVMInstr} {bs : List LLVMBlock}
    (h1 : lowerCodeCFG (.int .i64) F "entry" [] acc st k.body = some s1)
    (h2 : drainDeferredJPs (.int .i64) B C s1 = some s2) (h3 : attachJPPhis s2 = some bs) :
    latchPreds s2.allJps = [] ∧ ∃ P, bs = blocksOf P acc ∧ (∀ i ∈ P.low.pre, isCall i = false) ∧
      (∀ i ∈ P.low.step, isCall i = false) ∧ (∀ i ∈ P.low.fin, isCall i = false) ∧
      ∀ vs ws σ0, (∀ p, p < k.params.length → Is st σ0 p (ws p)) → Fits k.params vs ws σ0.mem →
        (∀ i a, k.count.Runs k.params vs i a) → (∀ i a, k.init.Runs k.params vs i a) → ∃ Good, Runs k vs P.low σ0 Good := by
  have hw' := hw
  simp only [K.wf, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨w1, w2⟩, -⟩, -⟩ := hw'
  have V0 : Vars k.params.length 0 0 st k.params.length := ⟨hv, hv 0 h0, hv 0 h0, Nat.le_refl _, h0, h0⟩
  obtain ⟨i1, t1, n, on, c1, g1, -, n1, l1, nc1, r1⟩ := exp_code hps k.count w1 hs V0
  have V1 := V0.grow g1 (Nat.le_add_right _ k.count.fresh)
  obtain ⟨i2, t2, z, oz, c2, g2, -, z2, l2, nc2, r2⟩ := exp_code hps k.init w2 (fun m => g1.sig (hs m)) V1
  let c : Nat := k.params.length + k.count.fresh + k.init.fresh
  let t3 := t2.bindVar c i64 (.constInt .i64 0#64)
  have g3 : Grow t2 t3 c := grow_var t2 c i64 (.constInt .i64 0#64) (Nat.le_refl _)
  have l3 : Look t3 i64 c (.constInt .i64 0#64) := look_lit t2 c 0#64
  rw [K.body, c1, c2, cfg_lit] at h1
  have f3 : Fresh t3 := ((hf.grow g1).grow g2).grow g3
  have hz3 := l2.grow g3 z2
  have E1 := enter_code f3 l3 hz3 h1
  rw [E1] at h2
  obtain ⟨s3, B', e3, d3⟩ := drain_enter f3 h2
  let body := k.turn n (c + 1) (c + 2) (c + 3)
  let acc' := acc ++ i1 ++ i2
  let tA := entered t3 c body acc' (.constInt .i64 0#64) oz
  let tB := inLoop t3 c body acc' (.constInt .i64 0#64) oz
  have hc : k.params.length + k.count.fresh + k.init.fresh = c := rfl
  have LA : Later t3 tA := ⟨rfl, rfl, Nat.le_refl _, by rw [f3.uid]; exact Nat.zero_le _⟩
  have old : ∀ p, OpOldJ tB.nextTmp tB.nextJpUid (.reg (jpPhiReg 0 p)) := fun p => .inl ⟨_, rfl, .inr ⟨0, p, Nat.zero_lt_one, rfl⟩⟩
  have keep : ∀ {x : Nat} {o : Operand}, x < c + 1 → Look t3 i64 x o → Look tB i64 x o := fun {x o} hx l => by
    refine ⟨?_, l.old.mono LA.tmp LA.uid⟩
    show ((tA.bindVar (c + 1) i64 (.reg (jpPhiReg 0 (c + 1)))).bindVar (c + 2) i64 (.reg (jpPhiReg 0 (c + 2)))).lookupVar? x = _
    rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt hx)), lookupVar_bindVar, ite_eq_right (Nat.ne_of_lt hx)]
    exact (l.later LA).look
  have li : Look tB i64 (c + 1) (.reg (jpPhiReg 0 (c + 1))) := ⟨by
    show ((tA.bindVar (c + 1) i64 (.reg (jpPhiReg 0 (c + 1)))).bindVar (c + 2) i64 (.reg (jpPhiReg 0 (c + 2)))).lookupVar? _ = _
    rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)), lookupVar_bindVar, ite_eq_left rfl], old _⟩
  have la : Look tB i64 (c + 2) (.reg (jpPhiReg 0 (c + 2))) := ⟨by
    show ((tA.bindVar (c + 1) i64 (.reg (jpPhiReg 0 (c + 1)))).bindVar (c + 2) i64 (.reg (jpPhiReg 0 (c + 2)))).lookupVar? _ = _
    rw [lookupVar_bindVar, ite_eq_left rfl], old _⟩
  have V3 : Vars k.params.length 0 0 t3 c := (V1.grow g2 (Nat.le_add_right _ _)).grow g3 (Nat.le_refl _)
  have hnc : n < c := Nat.lt_of_lt_of_le n1 (Nat.le_add_right _ _)
  have ln3 : Look t3 i64 n on := (l1.grow g2 n1).grow g3 hnc
  have VB : Vars k.params.length (c + 1) (c + 2) tB (c + 3) :=
    ⟨fun p hp => (V3.param p hp).imp fun _ l => keep (by have := V3.np; omega) l, ⟨_, li⟩, ⟨_, la⟩, Nat.le_trans V3.np (Nat.le_add_right _ _),
      Nat.add_lt_add_left (by decide) c, Nat.add_lt_add_left (by decide) c⟩
  obtain ⟨insS, insR, o1, o2, r, T, ns, nr, J3, B3⟩ := turn_code (c0 := c + 1) (J := info t3 c body [("entry", [.constInt .i64 0#64, oz])] true)
    hps hw (fun m => by
      have h := g3.sig (g2.sig (g1.sig (hs m)))
      exact ⟨h.loc, h.ext⟩) VB li (keep (Nat.lt_succ_of_lt hnc) ln3) f3.blk rfl rfl rfl rfl f3.watch e3
  have E2 := drain_done (by rw [J3]; simp [info]) d3
  subst E2
  refine ⟨by rw [J3]; rfl, ⟨i1 ++ i2, .constInt .i64 0#64, oz, tmpReg tB.nextTmp, on, jpPhiReg 0 (c + 1), jpPhiReg 0 (c + 2), insS, o1, o2,
    insR, r⟩, ?_, by simp only [Pieces.low, LL.low, List.flatMap_append]; exact noCall_append nc1 nc2, ns, nr, ?_⟩
  · have n2 : ¬ jpLabel 0 = "entry" := (entry_ne_jpLabel 0).symm
    have n3 : ∀ b, ¬ jpLabel 0 = blkLabel b := fun b => (blkLabel_ne_jpLabel b 0).symm
    have hB : tB.blocks = [{ label := "entry", phis := [], body := acc', term := .br (jpLabel 0) }] := rfl
    simp [attachJPPhis, J3, B3, hB, info, loopParams, n2, n3, llvmTypeOfLNIR, intWidthOfScalar] at h3
    rw [← h3]
    simp [blocksOf, acc']
  · intro vs ws σ0 H0 M rc1 rc2
    let rc0 : RunCall := fun _ _ _ _ _ _ => .inl .outOfFuel
    have H0' : Holds k.params.length 0 0 st σ0 ws (ws 0) (ws 0) :=
      ⟨H0, H0 0 h0, H0 0 h0⟩
    obtain ⟨σ1, q1, v1, m1⟩ := r1 rc0 σ0 vs ws _ _ H0' M (rc1 _ _)
    have H1 := H0'.carry V0 g1 m1
    obtain ⟨σ2, q2, v2, m2⟩ := r2 rc0 σ1 vs ws _ _ H1 (by rw [m1.mem]; exact M) (rc2 _ _)
    have H2 := (H1.carry V1 g2 m2).carry (V1.grow g2 (Nat.le_add_right _ _)) g3 (.refl _ _)
    have mz : σ2.mem = σ0.mem := m2.mem.trans m1.mem
    have wn : evalOperand σ2 on = .bits .i64 (k.count.eval vs 0 0).toBitVec := by
      rw [m2.eval l1.old, v1, eval_free vs (ui := false) (ua := false) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) k.count w1]
    have wz : evalOperand σ2 oz = .bits .i64 (k.init.eval vs 0 0).toBitVec := by
      rw [v2, eval_free vs (ui := false) (ua := false) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) k.init w2]
    refine ⟨fun σ => Old t3 σ2 σ, ⟨fun σ h => h.mem.trans mz, ⟨σ2, fun rc => ?_, fun q => ⟨(Same.refl _ _).old.prev q, rfl, ?_⟩⟩, ?_⟩⟩
    · show execInstrsBy rc σ0 (LL.low (i1 ++ i2)) = _
      rw [LL.low, List.flatMap_append]
      exact (exec_rc (noCall_append nc1 nc2) rc rc0 σ0).trans (exec_append q1 q2)
    · exact (typed_prev l2.old _ _).trans wz
    · intro σ i a G hr
      let τ := bindReg (bindReg σ (jpPhiReg 0 (c + 1)) (.bits .i64 i.toBitVec)) (jpPhiReg 0 (c + 2)) (.bits .i64 a.toBitVec)
      have fr : ∀ p r, RegBelowJ t3.nextTmp t3.nextJpUid r → jpPhiReg 0 p ≠ r := fun p r hr => by
        have := jpPhiReg_freshJ hr p
        rwa [f3.uid] at this
      have O : Old t3 σ2 τ := (((Same.refl t3 σ).bind _ (fr _)).bind _ (fr _)).old |> fun o =>
        G.trans o (Nat.le_refl _) (Nat.le_refl _)
      have K : ∀ {x : Nat} {v : UInt64}, x < c + 1 → (∃ o, Look t3 i64 x o) → Is t3 σ2 x v → Is tB τ x v := by
        intro x v hx ⟨o, l⟩ hv o' l'
        have e := l'.look
        rw [(keep hx l).look] at e
        cases e
        exact (O.eval l.old).trans (hv o l)
      have HB : Holds k.params.length (c + 1) (c + 2) tB τ ws i a := by
        refine ⟨fun p hp => K (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hp V3.np)) (V3.param p hp) (H2.param p hp), ?_, ?_⟩
        · intro o l
          have e := l.look
          rw [li.look] at e
          cases e
          have ne : jpPhiReg 0 (c + 1) ≠ jpPhiReg 0 (c + 2) := fun e =>
            absurd (jpPhiReg_inj e).2 (Nat.ne_of_lt (Nat.lt_succ_self _))
          simp only [evalOperand]
          rw [lookup_bind_ne _ _ ne]
          exact eval_bind ..
        · intro o l
          have e := l.look
          rw [la.look] at e
          cases e
          exact eval_bind ..
      have HN : Is tB τ n (k.count.eval vs 0 0) := K (Nat.lt_succ_of_lt hnc) ⟨_, ln3⟩ fun o l => by
        have e := l.look
        rw [ln3.look] at e
        cases e
        exact wn
      obtain ⟨σ3, q3, v3, m3, S, R⟩ := T rc0 τ vs ws i a _ HB HN (by rw [O.mem, mz]; exact M)
      have up : ∀ {σ' : ExecState}, Old tB τ σ' → Old t3 σ2 σ' := fun o => O.trans o LA.tmp LA.uid
      refine ⟨σ3, fun rc => (exec_rc (by simp [isCall]) rc rc0 _).trans q3, v3, fun hs p => ?_, fun p => ?_⟩
      · obtain ⟨σ4, q4, m4, v4⟩ := S hs p
        exact ⟨σ4, fun rc => (exec_rc ns rc rc0 _).trans q4, fun q => ⟨(up m4).prev q, v4 q⟩⟩
      · obtain ⟨σ4, q4, m4, v4⟩ := R hr p
        exact ⟨σ4, fun rc => (exec_rc nr rc rc0 _).trans q4, (up m4).mem.trans mz, v4⟩

end ThreadRules.LL
