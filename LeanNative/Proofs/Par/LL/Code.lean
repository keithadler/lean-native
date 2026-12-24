import LeanNative.Proofs.Par.LL.Calc
import LeanNative.Proofs.Lowering.LowerJPDag

/-!
# The LLVM code of a word expression

`exp_code`: the code generator turns `Exp.code` into instructions, for every fuel, and running them puts
the value of the expression into the operand of the result. Nothing else that existed before changes.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim (OpOldJ RegBelowJ RegBelow lookupVar_bindVar
  evalOperand_bindReg_oldJ evalTypedOperand_of_opOldJ varReg_freshJ tmpReg_freshJ tmpReg_inj)
open LeanNative.Replace (Exp Op Cmp)

/-- Variable `x` has type `ty`, and `op` holds it. -/
structure Look (st : LowerState) (ty : LNIRType) (x : VarId) (op : Operand) : Prop where
  look : st.lookupVar? x = some (ty, op)
  old : OpOldJ st.nextTmp st.nextJpUid op

/-- From `st` to `st1` only counters of registers grew and variables from `c` on were bound. -/
structure Grow (st st1 : LowerState) (c : Nat) : Prop where
  eq : st1 = { st with nextTmp := st1.nextTmp, varTys := st1.varTys, varOps := st1.varOps }
  tmp : st.nextTmp ≤ st1.nextTmp
  vars : ∀ x, x < c → st1.lookupVar? x = st.lookupVar? x

theorem Grow.refl (st : LowerState) (c : Nat) : Grow st st c := ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem Grow.uid {st st1 : LowerState} {c : Nat} (h : Grow st st1 c) : st1.nextJpUid = st.nextJpUid := by
  rw [h.eq]

theorem Grow.trans {st st1 st2 : LowerState} {c c' : Nat} (h : Grow st st1 c) (h' : Grow st1 st2 c')
    (hc : c ≤ c') : Grow st st2 c :=
  ⟨by rw [h'.eq, h.eq], Nat.le_trans h.tmp h'.tmp, fun x hx => (h'.vars x (by omega)).trans (h.vars x hx)⟩

theorem Look.grow {st st1 : LowerState} {c : Nat} {ty : LNIRType} {x : VarId} {op : Operand} (h : Look st ty x op) (g : Grow st st1 c)
    (hx : x < c) : Look st1 ty x op :=
  ⟨(g.vars x hx).trans h.look, h.old.mono g.tmp (by rw [g.uid]; exact Nat.le_refl _)⟩

/-- Old registers, the memory, the symbols and the last label are the same. -/
structure Same (st : LowerState) (σ σ' : ExecState) : Prop where
  regs : ∀ r, RegBelowJ st.nextTmp st.nextJpUid r → lookupReg σ' r = lookupReg σ r
  mem : σ'.mem = σ.mem
  globals : σ'.globals = σ.globals
  prev : σ'.prevBlock = σ.prevBlock

theorem Same.refl (st : LowerState) (σ : ExecState) : Same st σ σ := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Same.trans {st st1 : LowerState} {c : Nat} {σ σ1 σ2 : ExecState} (h : Same st σ σ1)
    (g : Grow st st1 c) (h' : Same st1 σ1 σ2) : Same st σ σ2 :=
  ⟨fun r hr => (h'.regs r (by
      rw [g.uid]
      rcases hr with hr | hr
      · exact .inl (hr.mono g.tmp)
      · exact .inr hr)).trans (h.regs r hr),
    h'.mem.trans h.mem, h'.globals.trans h.globals, h'.prev.trans h.prev⟩

theorem Same.eval {st : LowerState} {σ σ' : ExecState} (h : Same st σ σ') {op : Operand}
    (ho : OpOldJ st.nextTmp st.nextJpUid op) : evalOperand σ' op = evalOperand σ op := by
  rcases ho with ⟨r, rfl, hr⟩ | ⟨w, b, rfl⟩
  · simp only [evalOperand, h.regs r hr]
  · rfl

theorem lookup_bind_ne (σ : ExecState) {r r' : RegName} (v : LLVMVal) (h : r' ≠ r) :
    lookupReg (bindReg σ r v) r' = lookupReg σ r' := by
  have hb : (r' == r) = false := beq_eq_false_iff_ne.mpr h
  simp [lookupReg, bindReg, List.lookup, hb]

theorem Same.bind {st : LowerState} {σ σ' : ExecState} (h : Same st σ σ') {r : RegName} (v : LLVMVal)
    (hr : ∀ r', RegBelowJ st.nextTmp st.nextJpUid r' → r ≠ r') : Same st σ (bindReg σ' r v) :=
  ⟨fun r' h' => (lookup_bind_ne σ' v (hr r' h').symm).trans (h.regs r' h'), h.mem, h.globals, h.prev⟩

theorem fresh_var {st : LowerState} (c : Nat) {k : Nat} (hk : st.nextTmp ≤ k) :
    ∀ r, RegBelowJ st.nextTmp st.nextJpUid r → varReg c k ≠ r := fun r hr =>
  varReg_freshJ (nt := k) (nj := st.nextJpUid) (by
    rcases hr with hr | hr
    · exact .inl (hr.mono hk)
    · exact .inr hr) c

theorem fresh_tmp {st : LowerState} {k : Nat} (hk : st.nextTmp ≤ k) :
    ∀ r, RegBelowJ st.nextTmp st.nextJpUid r → tmpReg k ≠ r := fun r hr =>
  tmpReg_freshJ (nt := k) (nj := st.nextJpUid) (by
    rcases hr with hr | hr
    · exact .inl (hr.mono hk)
    · exact .inr hr)

@[simp] theorem eval_bind (σ : ExecState) (r : RegName) (v : LLVMVal) :
    evalOperand (bindReg σ r v) (.reg r) = v := by
  simp [evalOperand, lookupReg, bindReg, List.lookup]

/-- One operation: its code, and what the code does with operands that hold words. -/
def OpCode (st : LowerState) (c : VarId) (s : ScalarTy) (p : PrimOp) (x y : VarId) (ox oy : Operand)
    (g : UInt64 → UInt64 → BitVec (intWidthOfScalar s).bits) : Prop :=
  ∃ ins st1 o, lowerPrimOp st c (.scalar s) p [x, y] = some (ins, st1) ∧ Grow st st1 c ∧
    Look st1 (.scalar s) c o ∧ (∀ i ∈ ins, isCall i = false) ∧
    ∀ rc σ a b, evalOperand σ ox = .bits .i64 (UInt64.toBitVec a) → evalOperand σ oy = .bits .i64 (UInt64.toBitVec b) →
      ∃ σ', execInstrsBy rc σ ins = .inr σ' ∧ evalOperand σ' o = .bits _ (g a b) ∧ Same st σ σ'

theorem grow_var (st : LowerState) (c : VarId) (ty : LNIRType) (o : Operand) {n : Nat} (hn : st.nextTmp ≤ n) :
    Grow st ({ st with nextTmp := n }.bindVar c ty o) c :=
  ⟨rfl, hn, fun x hx => by rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_lt hx)]; rfl⟩

theorem look_var (st : LowerState) (c : VarId) (ty : LNIRType) {k n : Nat} (hk : k < n) :
    Look ({ st with nextTmp := n }.bindVar c ty (.reg (varReg c k))) ty c (.reg (varReg c k)) :=
  ⟨by rw [lookupVar_bindVar, ite_eq_left rfl], .inl ⟨_, rfl, .inl (.inl ⟨c, k, hk, rfl⟩)⟩⟩

theorem look_tmp (st : LowerState) (c : VarId) (ty : LNIRType) {k n : Nat} (hk : k < n) :
    Look ({ st with nextTmp := n }.bindVar c ty (.reg (tmpReg k))) ty c (.reg (tmpReg k)) :=
  ⟨by rw [lookupVar_bindVar, ite_eq_left rfl], .inl ⟨_, rfl, .inl (.inr ⟨k, hk, rfl⟩)⟩⟩

theorem noFlags (a b : Bool) : flagsOverflow .none a b = false := by cases a <;> cases b <;> rfl

/-- The guarded division: `J` divides by the second register, `fb` is the answer for 0. -/
theorem div_exec {st : LowerState} {x y : VarId} {ox oy fb : Operand} (hx : Look st i64 x ox)
    (hy : Look st i64 y oy) {J : LLVMInstr} {R : BitVec 64 → BitVec 64 → BitVec 64} {rc : RunCall}
    {σ : ExecState} {a b fv r : BitVec 64} (ha : evalOperand σ ox = .bits .i64 a)
    (hb : evalOperand σ oy = .bits .i64 b)
    (hJ : ∀ τ (d : BitVec 64), evalOperand τ ox = .bits .i64 a →
      evalOperand τ (.reg (tmpReg (st.nextTmp + 1))) = .bits .i64 d → d ≠ 0#64 →
      stepInstrBy rc τ J = .inr (bindReg τ (tmpReg (st.nextTmp + 2)) (.bits .i64 (R a d))))
    (hf : ∀ τ, Same st σ τ → evalTypedOperand τ (.int .i64) fb = .bits .i64 fv)
    (hr : r = if b = 0#64 then fv else R a b) :
    ∃ σ', execInstrsBy rc σ [.icmp (tmpReg st.nextTmp) .eq (.int .i64) oy (.constInt .i64 0),
        .select (tmpReg (st.nextTmp + 1)) (.reg (tmpReg st.nextTmp)) (.int .i64) (.constInt .i64 1) oy, J,
        .select (tmpReg (st.nextTmp + 3)) (.reg (tmpReg st.nextTmp)) (.int .i64) fb (.reg (tmpReg (st.nextTmp + 2)))] = .inr σ' ∧
      evalOperand σ' (.reg (tmpReg (st.nextTmp + 3))) = .bits .i64 r ∧ Same st σ σ' := by
  let d : BitVec 64 := if b = 0#64 then 1#64 else b
  let σ1 := bindReg σ (tmpReg st.nextTmp) (.bits .i1 (if b = 0#64 then 1#1 else 0#1))
  let σ2 := bindReg σ1 (tmpReg (st.nextTmp + 1)) (.bits .i64 d)
  let σ3 := bindReg σ2 (tmpReg (st.nextTmp + 2)) (.bits .i64 (R a d))
  have s1 : Same st σ σ1 := (Same.refl st σ).bind _ (fresh_tmp (Nat.le_refl _))
  have s2 : Same st σ σ2 := s1.bind _ (fresh_tmp (by omega))
  have s3 : Same st σ σ3 := s2.bind _ (fresh_tmp (by omega))
  have ne : ∀ i j, i ≠ j → tmpReg i ≠ tmpReg j := fun i j h e => h (tmpReg_inj e)
  have z3 : evalOperand σ3 (.reg (tmpReg st.nextTmp)) = .bits .i1 (if b = 0#64 then 1#1 else 0#1) := by
    simp only [evalOperand]
    rw [lookup_bind_ne _ _ (ne _ _ (by omega)), lookup_bind_ne _ _ (ne _ _ (by omega))]
    exact eval_bind ..
  have hd : d ≠ 0#64 := by
    show (if b = 0#64 then 1#64 else b) ≠ 0#64
    split
    · decide
    · assumption
  have e1 : stepInstrBy rc σ (.icmp (tmpReg st.nextTmp) .eq (.int .i64) oy (.constInt .i64 0)) = .inr σ1 := by
    have e0 : evalOperand σ (.constInt .i64 0) = .bits .i64 0#64 := rfl
    simp only [stepInstrBy, hb, e0, icmpEval, σ1]
    by_cases h0 : b = 0#64
    · subst h0; simp
    · simp only [h0, ite_false]
      exact congrArg (fun q : Bool => Sum.inr (bindReg σ (tmpReg st.nextTmp) (.bits .i1 (if q = true then 1#1 else 0#1))))
        (decide_eq_false h0)
  have e2 : stepInstrBy rc σ1 (.select (tmpReg (st.nextTmp + 1)) (.reg (tmpReg st.nextTmp)) (.int .i64) (.constInt .i64 1) oy) = .inr σ2 := by
    have h1 := (evalTypedOperand_of_opOldJ σ1 (.int .i64) hy.old).trans ((s1.eval hy.old).trans hb)
    have z1 : evalOperand σ1 (.reg (tmpReg st.nextTmp)) = .bits .i1 (if b = 0#64 then 1#1 else 0#1) := eval_bind ..
    by_cases h0 : b = 0#64
    · replace z1 := z1.trans (congrArg (LLVMVal.bits .i1) (ite_eq_left h0))
      have hd' : d = 1#64 := ite_eq_left h0
      simp only [stepInstrBy, z1, σ2, hd']; rfl
    · replace z1 := z1.trans (congrArg (LLVMVal.bits .i1) (ite_eq_right h0))
      have hd' : d = b := ite_eq_right h0
      simp only [stepInstrBy, z1, σ2, hd', h1]; rfl
  have e3 := hJ σ2 d ((s2.eval hx.old).trans ha) (eval_bind ..) hd
  refine ⟨bindReg σ3 (tmpReg (st.nextTmp + 3)) (.bits .i64 r), ?_, eval_bind .., s3.bind _ (fresh_tmp (by omega))⟩
  have e4 : stepInstrBy rc σ3 (.select (tmpReg (st.nextTmp + 3)) (.reg (tmpReg st.nextTmp)) (.int .i64) fb
      (.reg (tmpReg (st.nextTmp + 2)))) = .inr (bindReg σ3 (tmpReg (st.nextTmp + 3)) (.bits .i64 r)) := by
    by_cases h0 : b = 0#64
    · replace z3 := z3.trans (congrArg (LLVMVal.bits .i1) (ite_eq_left h0))
      rw [ite_eq_left h0] at hr
      simp only [stepInstrBy, z3, hf σ3 s3, hr]; rfl
    · replace z3 := z3.trans (congrArg (LLVMVal.bits .i1) (ite_eq_right h0))
      rw [ite_eq_right h0] at hr
      have : evalTypedOperand σ3 (.int .i64) (.reg (tmpReg (st.nextTmp + 2))) = .bits .i64 (R a b) := by
        have : d = b := ite_eq_right h0
        rw [← this]; exact eval_bind ..
      simp only [stepInstrBy, z3, this, hr]; rfl
  simp only [execInstrsBy, e1, e2, e3, e4, σ3]

theorem op_code {st : LowerState} {x y : VarId} {ox oy : Operand} (c : VarId) (hx : Look st i64 x ox)
    (hy : Look st i64 y oy) (op : Op) :
    OpCode st c .i64 op.prim x y ox oy fun a b => (op.eval a b).toBitVec := by
  have h1 := hx.look
  have h2 := hy.look
  have go : ∀ ins : LLVMInstr, lowerPrimOp st c i64 op.prim [x, y] =
        some ([ins], { st with nextTmp := st.nextTmp + 1 }.bindVar c i64 (.reg (varReg c st.nextTmp))) →
      isCall ins = false →
      (∀ rc σ a b, evalOperand σ ox = .bits .i64 (UInt64.toBitVec a) → evalOperand σ oy = .bits .i64 (UInt64.toBitVec b) →
        stepInstrBy rc σ ins = .inr (bindReg σ (varReg c st.nextTmp) (.bits .i64 (op.eval a b).toBitVec))) →
      OpCode st c .i64 op.prim x y ox oy fun a b => (op.eval a b).toBitVec := by
    intro ins e1 e2 e3
    refine ⟨[ins], _, _, e1, grow_var st c i64 _ (Nat.le_succ _), look_var st c i64 (Nat.lt_succ_self _),
      by simpa using e2, fun rc σ a b ha hb => ⟨bindReg σ (varReg c st.nextTmp) (.bits .i64 (op.eval a b).toBitVec),
        ?_, eval_bind .., (Same.refl st σ).bind _ (fresh_var c (Nat.le_refl _))⟩⟩
    simp only [execInstrsBy, e3 rc σ a b ha hb]
  cases op
  case add =>
    refine go (.add (varReg c st.nextTmp) .none .i64 ox oy) ?_ rfl fun rc σ a b ha hb => ?_
    · simp [Op.prim, lowerPrimOp, h1, h2, LowerState.freshVarReg, intWidthOfScalar]
    · simp only [stepInstrBy, binResult, ha, hb]
      simp [Op.eval, noFlags]
      try rfl
  case sub =>
    refine go (.sub (varReg c st.nextTmp) .none .i64 ox oy) ?_ rfl fun rc σ a b ha hb => ?_
    · simp [Op.prim, lowerPrimOp, h1, h2, LowerState.freshVarReg, intWidthOfScalar]
    · simp only [stepInstrBy, binResult, ha, hb]
      simp [Op.eval, noFlags]
      try rfl
  case mul =>
    refine go (.mul (varReg c st.nextTmp) .none .i64 ox oy) ?_ rfl fun rc σ a b ha hb => ?_
    · simp [Op.prim, lowerPrimOp, h1, h2, LowerState.freshVarReg, intWidthOfScalar]
    · simp only [stepInstrBy, binResult, ha, hb]
      simp [Op.eval, noFlags]
      try rfl
  case and =>
    refine go (.and_ (varReg c st.nextTmp) .i64 ox oy) ?_ rfl fun rc σ a b ha hb => ?_
    · simp [Op.prim, lowerPrimOp, h1, h2, LowerState.freshVarReg, intWidthOfScalar]
    · simp only [stepInstrBy, binResult, ha, hb]
      simp [Op.eval, noFlags]
      try rfl
  case or =>
    refine go (.or_ (varReg c st.nextTmp) .i64 ox oy) ?_ rfl fun rc σ a b ha hb => ?_
    · simp [Op.prim, lowerPrimOp, h1, h2, LowerState.freshVarReg, intWidthOfScalar]
    · simp only [stepInstrBy, binResult, ha, hb]
      simp [Op.eval, noFlags]
      try rfl
  case xor =>
    refine go (.xor (varReg c st.nextTmp) .i64 ox oy) ?_ rfl fun rc σ a b ha hb => ?_
    · simp [Op.prim, lowerPrimOp, h1, h2, LowerState.freshVarReg, intWidthOfScalar]
    · simp only [stepInstrBy, binResult, ha, hb]
      simp [Op.eval, noFlags]
      try rfl
  case div =>
    refine ⟨[.icmp (tmpReg st.nextTmp) .eq (.int .i64) oy (.constInt .i64 0),
        .select (tmpReg (st.nextTmp + 1)) (.reg (tmpReg st.nextTmp)) (.int .i64) (.constInt .i64 1) oy,
        .udiv (tmpReg (st.nextTmp + 2)) false .i64 ox (.reg (tmpReg (st.nextTmp + 1))),
        .select (tmpReg (st.nextTmp + 3)) (.reg (tmpReg st.nextTmp)) (.int .i64) (.constInt .i64 0) (.reg (tmpReg (st.nextTmp + 2)))],
      { st with nextTmp := st.nextTmp + 4 }.bindVar c i64 (.reg (tmpReg (st.nextTmp + 3))), _, ?_,
      grow_var st c i64 _ (by omega), look_tmp st c i64 (by omega), by simp [isCall], fun rc σ a b ha hb => ?_⟩
    · simp [Op.prim, lowerPrimOp, h1, h2, emitSafeDivRem, LowerState.freshTmp, intWidthOfScalar]
    · refine div_exec hx hy (R := fun a d => a / d) ha hb (fun τ d h h' hd => ?_) (fun _ _ => rfl) ?_
      · simp only [stepInstrBy, divOrRem, h, h']
        simp only [↓reduceDIte, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ite_eq_right fun e => hd (of_decide_eq_true e)
      · have e : (b.toBitVec = 0#64) = (b = 0) := by rw [← UInt64.toBitVec_inj]; rfl
        by_cases h0 : b = 0
        · subst h0; simp [Op.eval]; try rfl
        · simp [Op.eval, e, h0]
  case mod =>
    refine ⟨[.icmp (tmpReg st.nextTmp) .eq (.int .i64) oy (.constInt .i64 0),
        .select (tmpReg (st.nextTmp + 1)) (.reg (tmpReg st.nextTmp)) (.int .i64) (.constInt .i64 1) oy,
        .urem (tmpReg (st.nextTmp + 2)) .i64 ox (.reg (tmpReg (st.nextTmp + 1))),
        .select (tmpReg (st.nextTmp + 3)) (.reg (tmpReg st.nextTmp)) (.int .i64) ox (.reg (tmpReg (st.nextTmp + 2)))],
      { st with nextTmp := st.nextTmp + 4 }.bindVar c i64 (.reg (tmpReg (st.nextTmp + 3))), _, ?_,
      grow_var st c i64 _ (by omega), look_tmp st c i64 (by omega), by simp [isCall], fun rc σ a b ha hb => ?_⟩
    · simp [Op.prim, lowerPrimOp, h1, h2, emitSafeDivRem, LowerState.freshTmp, intWidthOfScalar]
    · refine div_exec hx hy (R := fun a d => a % d) ha hb (fun τ d h h' hd => ?_) (fun τ h => (evalTypedOperand_of_opOldJ τ _ hx.old).trans ((h.eval hx.old).trans ha)) ?_
      · simp only [stepInstrBy, divOrRem, h, h']
        simp only [↓reduceDIte, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ite_eq_right fun e => hd (of_decide_eq_true e)
      · have e : (b.toBitVec = 0#64) = (b = 0) := by rw [← UInt64.toBitVec_inj]; rfl
        by_cases h0 : b = 0
        · subst h0; simp [Op.eval]; try rfl
        · simp [Op.eval, e, h0]

/-- A comparison gives a bit. -/
theorem cmp_code {st : LowerState} {x y : VarId} {ox oy : Operand} (c : VarId) (hx : Look st i64 x ox)
    (hy : Look st i64 y oy) (op : Cmp) :
    OpCode st c .i1 op.prim x y ox oy fun a b => BitVec.ofBool (op.eval a b) := by
  have h1 := hx.look
  have h2 := hy.look
  have go : ∀ pr : ICmpPred, lowerPrimOp st c (.scalar .i1) op.prim [x, y] =
        some ([.icmp (tmpReg st.nextTmp) pr (.int .i64) ox oy],
          { st with nextTmp := st.nextTmp + 1 }.bindVar c (.scalar .i1) (.reg (tmpReg st.nextTmp))) →
      (∀ a b : UInt64, icmpEval pr .i64 a.toBitVec b.toBitVec = op.eval a b) →
      OpCode st c .i1 op.prim x y ox oy fun a b => BitVec.ofBool (op.eval a b) := by
    intro pr e1 e2
    refine ⟨_, _, _, e1, grow_var st c _ _ (Nat.le_succ _), look_tmp st c _ (Nat.lt_succ_self _), by simp [isCall],
      fun rc σ a b ha hb => ⟨bindReg σ (tmpReg st.nextTmp) (.bits .i1 (BitVec.ofBool (op.eval a b))),
        ?_, eval_bind .., (Same.refl st σ).bind _ (fresh_tmp (Nat.le_refl _))⟩⟩
    simp only [execInstrsBy, stepInstrBy, ha, hb]
    simp only [e2, ↓reduceDIte]
    cases op.eval a b <;> rfl
  cases op
  case eq =>
    refine go .eq ?_ fun a b => ?_
    · simp [Cmp.prim, lowerPrimOp, h1, h2, emitCmpToTy, LowerState.freshTmp, intWidthOfScalar]
    · simp [icmpEval, Cmp.eval, ← UInt64.toBitVec_inj]; rfl
  case lt =>
    refine go .ult ?_ fun a b => rfl
    simp [Cmp.prim, lowerPrimOp, h1, h2, emitCmpToTy, LowerState.freshTmp, intWidthOfScalar]
  case le =>
    refine go .ule ?_ fun a b => rfl
    simp [Cmp.prim, lowerPrimOp, h1, h2, emitCmpToTy, LowerState.freshTmp, intWidthOfScalar]

theorem select_code {st : LowerState} {x y z : VarId} {ox oy oz : Operand} (c : VarId)
    (hx : Look st (.scalar .i1) x ox) (hy : Look st i64 y oy) (hz : Look st i64 z oz) :
    ∃ ins st1 o, lowerPrimOp st c i64 (.select .i64) [x, y, z] = some (ins, st1) ∧ Grow st st1 c ∧
    Look st1 i64 c o ∧ (∀ i ∈ ins, isCall i = false) ∧
    ∀ rc σ (p : Bool) (a b : UInt64), evalOperand σ ox = .bits .i1 (BitVec.ofBool p) →
      evalOperand σ oy = .bits .i64 a.toBitVec → evalOperand σ oz = .bits .i64 b.toBitVec →
      ∃ σ', execInstrsBy rc σ ins = .inr σ' ∧
        evalOperand σ' o = .bits .i64 (if p then a else b).toBitVec ∧ Same st σ σ' := by
  have h1 := hx.look
  have h2 := hy.look
  have h3 := hz.look
  refine ⟨[.select (varReg c st.nextTmp) ox (.int .i64) oy oz],
      { st with nextTmp := st.nextTmp + 1 }.bindVar c i64 (.reg (varReg c st.nextTmp)), _, ?_,
      grow_var st c i64 _ (Nat.le_succ _), look_var st c i64 (Nat.lt_succ_self _), ?_, ?_⟩
  · simp [lowerPrimOp, h1, h2, h3, LowerState.freshVarReg, intWidthOfScalar]
  · simp [isCall]
  · intro rc σ p a b ha hb hc
    refine ⟨bindReg σ (varReg c st.nextTmp) (.bits .i64 (if p then a else b).toBitVec), ?_, eval_bind .., (Same.refl st σ).bind _ (fresh_var c (Nat.le_refl _))⟩
    have e1 := evalTypedOperand_of_opOldJ σ (.int .i64) hy.old
    have e2 := evalTypedOperand_of_opOldJ σ (.int .i64) hz.old
    simp only [execInstrsBy, stepInstrBy, ha, e1, e2, hb, hc, intWidthOfScalar]
    cases p <;> rfl

/-! ## Expressions -/

theorem cfg_letOp {st st1 : LowerState} {c : VarId} {t : LNIRType} {p : PrimOp} {args : List VarId}
    {ins : List LLVMInstr} (h : lowerPrimOp st c t p args = some (ins, st1)) (ty F lbl phis acc) (k : Code) :
    lowerCodeCFG ty F lbl phis acc st (.letOp c t p args k) =
      lowerCodeCFG ty (F - 1) lbl phis (acc ++ ins) st1 k := by
  cases F with
  | zero => simp only [Nat.zero_sub, lowerCodeCFG]
  | succ F => simp only [lowerCodeCFG, h, Nat.add_sub_cancel]; rfl

theorem cfg_lit (st : LowerState) (c : VarId) (v : BitVec 64) (ty F lbl phis acc) (k : Code) :
    lowerCodeCFG ty F lbl phis acc st (.letLit c i64 (.word .i64 v) k) =
      lowerCodeCFG ty (F - 1) lbl phis acc (st.bindVar c i64 (.constInt .i64 v)) k := by
  cases F with
  | zero => simp only [Nat.zero_sub, lowerCodeCFG]
  | succ F =>
    have : constWordOp .i64 v = .constInt .i64 v := by
      have e : ScalarTy.i64.clamp v = v := by
        rw [ScalarTy.clamp, show ScalarTy.i64.mask64 = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
      show Operand.constInt .i64 (BitVec.ofNat 64 (ScalarTy.i64.clamp v).toNat) = _
      rw [e]
      exact congrArg (Operand.constInt .i64) (BitVec.eq_of_toNat_eq (by simp))
    simp [lowerCodeCFG, Nat.add_sub_cancel, this]

theorem look_lit (st : LowerState) (c : VarId) (v : BitVec 64) :
    Look (st.bindVar c i64 (.constInt .i64 v)) i64 c (.constInt .i64 v) :=
  ⟨by rw [lookupVar_bindVar, ite_eq_left rfl], .inr ⟨_, _, rfl⟩⟩

/-- The variables an expression may use are words, and numbers from `c` on are free. -/
structure Vars (np : Nat) (iv av : VarId) (st : LowerState) (c : Nat) : Prop where
  param : ∀ p, p < np → ∃ o, Look st i64 p o
  idx : ∃ o, Look st i64 iv o
  acc : ∃ o, Look st i64 av o
  np : np ≤ c
  iv : iv < c
  av : av < c

theorem Vars.grow {np : Nat} {iv av : VarId} {st st1 : LowerState} {c c' : VarId} (h : Vars np iv av st c) (g : Grow st st1 c) (hc : c ≤ c') :
    Vars np iv av st1 c' :=
  ⟨fun p hp => (h.param p hp).imp fun _ l => l.grow g (Nat.lt_of_lt_of_le hp h.np),
    h.idx.imp fun _ l => l.grow g h.iv, h.acc.imp fun _ l => l.grow g h.av,
    Nat.le_trans h.np hc, Nat.lt_of_lt_of_le h.iv hc, Nat.lt_of_lt_of_le h.av hc⟩

/-- In `σ` the variable `x` is the word `v`. -/
def Is (st : LowerState) (σ : ExecState) (x : VarId) (v : UInt64) : Prop :=
  ∀ o, Look st i64 x o → evalOperand σ o = .bits .i64 v.toBitVec

theorem Is.carry {st st1 : LowerState} {σ σ1 : ExecState} {x : VarId} {v : UInt64} {c : Nat} (h : Is st σ x v) (hl : ∃ o, Look st i64 x o) (g : Grow st st1 c)
    (hx : x < c) (s : Same st σ σ1) : Is st1 σ1 x v := by
  intro o ho
  obtain ⟨o', l⟩ := hl
  have e := ho.look
  rw [g.vars x hx, l.look] at e
  cases e
  exact (s.eval l.old).trans (h _ l)

structure Holds (np : Nat) (iv av : VarId) (st : LowerState) (σ : ExecState)
    (vs : List LeanNative.Replace.Val) (i a : UInt64) : Prop where
  param : ∀ p, p < np → Is st σ p (LeanNative.Replace.arg vs p).word
  idx : Is st σ iv i
  acc : Is st σ av a

theorem Holds.carry {np : Nat} {iv av : VarId} {st st1 : LowerState} {σ σ1 : ExecState}
    {vs : List LeanNative.Replace.Val} {i a : UInt64} {c : VarId} (h : Holds np iv av st σ vs i a)
    (hv : Vars np iv av st c) (g : Grow st st1 c) (s : Same st σ σ1) : Holds np iv av st1 σ1 vs i a :=
  ⟨fun p hp => (h.param p hp).carry (hv.param p hp) g (Nat.lt_of_lt_of_le hp hv.np) s,
    h.idx.carry hv.idx g hv.iv s, h.acc.carry hv.acc g hv.av s⟩

/-- What `exp_code` says of one expression. -/
def ExpCode (np : Nat) (iv av : VarId) (st : LowerState) (c : Nat) (e : Exp) : Prop :=
  ∃ ins st1, ∃ x : Nat, ∃ o, (∀ ty F lbl phis acc k, lowerCodeCFG ty F lbl phis acc st (e.code iv av c k) =
      lowerCodeCFG ty (F - e.fresh) lbl phis (acc ++ ins) st1 (k x (c + e.fresh))) ∧
    Grow st st1 c ∧ x < c + e.fresh ∧ Look st1 i64 x o ∧ (∀ i ∈ ins, isCall i = false) ∧
    ∀ rc σ vs i a, Holds np iv av st σ vs i a →
      ∃ σ', execInstrsBy rc σ ins = .inr σ' ∧ evalOperand σ' o = .bits .i64 (e.eval vs i a).toBitVec ∧
        Same st σ σ'

theorem exec_append {rc : RunCall} {a b : List LLVMInstr} {s t u : ExecState}
    (h : execInstrsBy rc s a = .inr t) (h' : execInstrsBy rc t b = .inr u) :
    execInstrsBy rc s (a ++ b) = .inr u := (execInstrs_append rc a b s t h).trans h'

theorem noCall_append {a b : List LLVMInstr} (h : ∀ i ∈ a, isCall i = false)
    (h' : ∀ i ∈ b, isCall i = false) : ∀ i ∈ a ++ b, isCall i = false := fun i hi =>
  (List.mem_append.mp hi).elim (h i) (h' i)

theorem exp_code {ps : List LeanNative.Replace.Ty} (hps : ∀ t ∈ ps, t = .u64) {iv av : VarId} {ui ua : Bool} (e : Exp) :
    ∀ {st : LowerState} {c : Nat}, e.wf ps ui ua = true → Vars ps.length iv av st c →
      ExpCode ps.length iv av st c e := by
  induction e with
  | lit n =>
    intro st c h v
    refine ⟨[], st.bindVar c i64 (.constInt .i64 (BitVec.ofNat 64 n)), c, _, ?_, grow_var st c i64 _ (Nat.le_refl _),
      Nat.lt_succ_self _, look_lit .., by simp, fun rc σ vs i a _ => ⟨σ, rfl, rfl, .refl _ _⟩⟩
    intro ty F lbl phis acc k
    simp only [Exp.code, Exp.fresh, List.append_nil]
    exact cfg_lit ..
  | param p =>
    intro st c h v
    have hp : p < ps.length := by
      simp only [Exp.wf, beq_iff_eq] at h
      exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨o, l⟩ := v.param p hp
    exact ⟨[], st, p, o, by intros; simp [Exp.code, Exp.fresh], .refl _ _, Nat.lt_of_lt_of_le hp v.np, l,
      by simp, fun rc σ vs i a H => ⟨σ, rfl, H.param p hp o l, .refl _ _⟩⟩
  | idx =>
    intro st c h v
    obtain ⟨o, l⟩ := v.idx
    exact ⟨[], st, iv, o, by intros; simp [Exp.code, Exp.fresh], .refl _ _, v.iv, l,
      by simp, fun rc σ vs i a H => ⟨σ, rfl, H.idx o l, .refl _ _⟩⟩
  | acc =>
    intro st c h v
    obtain ⟨o, l⟩ := v.acc
    exact ⟨[], st, av, o, by intros; simp [Exp.code, Exp.fresh], .refl _ _, v.av, l,
      by simp, fun rc σ vs i a H => ⟨σ, rfl, H.acc o l, .refl _ _⟩⟩
  | size p =>
    intro st c h v
    simp only [Exp.wf, beq_iff_eq] at h
    cases hps _ (List.mem_of_getElem? h)
  | read p j =>
    intro st c h v
    simp only [Exp.wf, Bool.and_eq_true, beq_iff_eq] at h
    cases hps _ (List.mem_of_getElem? h.1)
  | bin op a b iha ihb =>
    intro st c h v
    simp only [Exp.wf, Bool.and_eq_true] at h
    obtain ⟨i1, s1, x, ox, c1, g1, x1, l1, n1, r1⟩ := iha h.1 v
    have v1 := v.grow g1 (Nat.le_add_right c a.fresh)
    obtain ⟨i2, s2, y, oy, c2, g2, y2, l2, n2, r2⟩ := ihb h.2 v1
    have l1' := l1.grow g2 x1
    obtain ⟨i3, s3, o, c3, g3, l3, n3, r3⟩ := op_code (c + a.fresh + b.fresh) l1' l2 op
    refine ⟨i1 ++ i2 ++ i3, s3, c + a.fresh + b.fresh, o, ?_, (g1.trans g2 (by omega)).trans g3 (by omega),
      by simp only [Exp.fresh]; omega, l3, noCall_append (noCall_append n1 n2) n3, ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, c2, cfg_letOp c3]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd]
    · intro rc σ vs i ac H
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs i ac H
      have H1 := H.carry v g1 q1
      obtain ⟨σ2, e2, w2, q2⟩ := r2 rc σ1 vs i ac H1
      obtain ⟨σ3, e3, w3, q3⟩ := r3 rc σ2 _ _ ((q2.eval l1.old).trans w1) w2
      exact ⟨σ3, exec_append (exec_append e1 e2) e3, w3, (q1.trans g1 q2).trans (g1.trans g2 (by omega)) q3⟩
  | ite op a b t e iha ihb iht ihe =>
    intro st c h v
    simp only [Exp.wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, ht⟩, he⟩ := h
    obtain ⟨i1, s1, x, ox, c1, g1, x1, l1, n1, r1⟩ := iha ha v
    have v1 := v.grow g1 (Nat.le_add_right c a.fresh)
    obtain ⟨i2, s2, y, oy, c2, g2, y2, l2, n2, r2⟩ := ihb hb v1
    have v2 := v1.grow g2 (Nat.le_add_right _ b.fresh)
    obtain ⟨i3, s3, u, ou, c3, g3, u3, l3, n3, r3⟩ := iht ht v2
    have v3 := v2.grow g3 (Nat.le_add_right _ t.fresh)
    obtain ⟨i4, s4, w, ow, c4, g4, w4, l4, n4, r4⟩ := ihe he v3
    have g24 := g3.trans g4 (Nat.le_add_right _ t.fresh)
    have g14 := g2.trans g24 (Nat.le_add_right _ b.fresh)
    have lx := l1.grow g14 x1
    have ly := l2.grow g24 y2
    have lu := l3.grow g4 u3
    obtain ⟨i5, s5, o5, c5, g5, l5, n5, r5⟩ := cmp_code (c + a.fresh + b.fresh + t.fresh + e.fresh) lx ly op
    have lu5 := lu.grow g5 (Nat.lt_of_lt_of_le u3 (Nat.le_add_right _ _))
    have lw5 := l4.grow g5 w4
    obtain ⟨i6, s6, o6, c6, g6, l6, n6, r6⟩ := select_code (c + a.fresh + b.fresh + t.fresh + e.fresh + 1) l5 lu5 lw5
    refine ⟨i1 ++ (i2 ++ (i3 ++ (i4 ++ (i5 ++ i6)))), s6, _, o6, ?_,
      g1.trans (g14.trans (g5.trans g6 (by omega)) (by omega)) (by omega),
      by simp only [Exp.fresh]; omega, l6,
      noCall_append n1 (noCall_append n2 (noCall_append n3 (noCall_append n4 (noCall_append n5 n6)))), ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, c2, c3, c4, cfg_letOp c5, cfg_letOp c6]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd]
    · intro rc σ vs i ac H
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs i ac H
      have H1 := H.carry v g1 q1
      obtain ⟨σ2, e2, w2, q2⟩ := r2 rc σ1 vs i ac H1
      have H2 := H1.carry v1 g2 q2
      obtain ⟨σ3, e3, w3, q3⟩ := r3 rc σ2 vs i ac H2
      have H3 := H2.carry v2 g3 q3
      obtain ⟨σ4, e4, w4, q4⟩ := r4 rc σ3 vs i ac H3
      have q24 := q3.trans g3 q4
      have q14 := q2.trans g2 q24
      obtain ⟨σ5, e5, w5, q5⟩ := r5 rc σ4 _ _ ((q14.eval l1.old).trans w1) ((q24.eval l2.old).trans w2)
      obtain ⟨σ6, e6, w6, q6⟩ := r6 rc σ5 _ _ _ w5 ((q5.eval lu.old).trans ((q4.eval l3.old).trans w3))
        ((q5.eval l4.old).trans w4)
      refine ⟨σ6, exec_append e1 (exec_append e2 (exec_append e3 (exec_append e4 (exec_append e5 e6)))), ?_,
        q1.trans g1 (q14.trans g14 (q5.trans g5 q6))⟩
      rw [w6]
      simp only [Exp.eval]

end ThreadRules.LL
