import LeanNative.Proofs.Par.LL.Calc
import LeanNative.Proofs.Lowering.LowerJPDag
import LeanNative.Proofs.Replace.LowerProof

/-!
# The LLVM code of a word expression

`exp_code`: the code generator turns `Exp.code` into instructions, for every fuel, and running them puts
the value of the expression into the operand of the result. Nothing else that existed before changes.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim (OpOldJ RegBelowJ RegBelow lookupVar_bindVar
  evalOperand_bindReg_oldJ evalTypedOperand_of_opOldJ varReg_freshJ tmpReg_freshJ tmpReg_inj varReg_toList jpPhiReg_toList ppInt_toList)
open LeanNative.Replace (Exp Op Cmp)

/-- Variable `x` has type `ty`, and `op` holds it. -/
structure Look (st : LowerState) (ty : LNIRType) (x : VarId) (op : Operand) : Prop where
  look : st.lookupVar? x = some (ty, op)
  old : OpOldJ st.nextTmp st.nextJpUid op

/-- From `st` to `st1` only counters of registers grew, variables from `c` on were bound, and calls were noted. -/
structure Grow (st st1 : LowerState) (c : Nat) : Prop where
  eq : st1 = { st with nextTmp := st1.nextTmp, varTys := st1.varTys, varOps := st1.varOps, externs := st1.externs }
  tmp : st.nextTmp ≤ st1.nextTmp
  vars : ∀ x, x < c → st1.lookupVar? x = st.lookupVar? x

/-- The code generator knows the read of a byte as a call of a function outside. -/
structure Sig (st : LowerState) : Prop where
  loc : st.localSigs.find? (·.1 == LeanNative.Replace.readByte) = none
  ext : ∃ s, st.externSigs.find? (·.1 == LeanNative.Replace.readByte) = some (s, [i64, i64], i64)

theorem Grow.sig {st st1 : LowerState} {c : Nat} (g : Grow st st1 c) (h : Sig st) : Sig st1 := by
  rw [g.eq]; exact ⟨h.loc, h.ext⟩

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
  simp [evalOperand, lookupReg, bindReg]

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
    · simp only [h0]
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
    · simp [icmpEval, Cmp.eval]; rfl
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
    simp only [execInstrsBy, stepInstrBy, ha, e1, e2, hb, hc]
    cases p <;> rfl

/-! The three add no variable but their own. -/

theorem op_else {st st1 : LowerState} {x y c : VarId} {ox oy : Operand} (hx : Look st i64 x ox) (hy : Look st i64 y oy)
    (op : Op) {ins : List LLVMInstr} (h : lowerPrimOp st c i64 op.prim [x, y] = some (ins, st1)) (z : VarId) (hz : z ≠ c) :
    st1.lookupVar? z = st.lookupVar? z := by
  have h1 := hx.look
  have h2 := hy.look
  cases op <;> simp [Op.prim, lowerPrimOp, h1, h2, emitSafeDivRem, LowerState.freshTmp, LowerState.freshVarReg, intWidthOfScalar] at h <;>
    (rw [← h.2, lookupVar_bindVar, ite_eq_right hz]; rfl)

theorem cmp_else {st st1 : LowerState} {x y c : VarId} {ox oy : Operand} (hx : Look st i64 x ox) (hy : Look st i64 y oy)
    (op : Cmp) {ins : List LLVMInstr} (h : lowerPrimOp st c (.scalar .i1) op.prim [x, y] = some (ins, st1)) (z : VarId) (hz : z ≠ c) :
    st1.lookupVar? z = st.lookupVar? z := by
  have h1 := hx.look
  have h2 := hy.look
  cases op <;> simp [Cmp.prim, lowerPrimOp, h1, h2, emitCmpToTy, LowerState.freshTmp, intWidthOfScalar] at h <;>
    (rw [← h.2, lookupVar_bindVar, ite_eq_right hz]; rfl)

theorem select_else {st st1 : LowerState} {x y u c : VarId} {ox oy ou : Operand} (hx : Look st (.scalar .i1) x ox)
    (hy : Look st i64 y oy) (hu : Look st i64 u ou) {ins : List LLVMInstr}
    (h : lowerPrimOp st c i64 (.select .i64) [x, y, u] = some (ins, st1)) (z : VarId) (hz : z ≠ c) :
    st1.lookupVar? z = st.lookupVar? z := by
  have h1 := hx.look
  have h2 := hy.look
  have h3 := hu.look
  simp [lowerPrimOp, h1, h2, h3, LowerState.freshVarReg, intWidthOfScalar] at h
  rw [← h.2, lookupVar_bindVar, ite_eq_right hz]; rfl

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
    simp [lowerCodeCFG, this]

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
    (ws : Nat → UInt64) (i a : UInt64) : Prop where
  param : ∀ p, p < np → Is st σ p (ws p)
  idx : Is st σ iv i
  acc : Is st σ av a

theorem Holds.carry {np : Nat} {iv av : VarId} {st st1 : LowerState} {σ σ1 : ExecState}
    {ws : Nat → UInt64} {i a : UInt64} {c : VarId} (h : Holds np iv av st σ ws i a)
    (hv : Vars np iv av st c) (g : Grow st st1 c) (s : Same st σ σ1) : Holds np iv av st1 σ1 ws i a :=
  ⟨fun p hp => (h.param p hp).carry (hv.param p hp) g (Nat.lt_of_lt_of_le hp hv.np) s,
    h.idx.carry hv.idx g hv.iv s, h.acc.carry hv.acc g hv.av s⟩

/-! ## Byte arrays in memory -/

/-- The bytes of `v` lie in memory from the address `w` on, in one live block. A size of 2^63 or more does not
exist on a 64-bit machine; `getelementptr` reads its index as a signed number. -/
structure Bytes (μ : ByteMem) (w : UInt64) (v : LeanNative.Replace.Val) : Prop where
  heap : Heap μ
  block : ∃ k ∈ μ.allocs, k.base ≤ w.toNat ∧ w.toNat + v.size ≤ k.base + k.size
  small : v.size < 2 ^ 63
  byte : ∀ i, i < v.size → ∃ b : BitVec 8, μ.readByte (w.toNat + i) = .init b ∧ b.setWidth 64 = (v.get i).toBitVec

/-- The words `ws` stand for the arguments `vs`: a word for itself, an array for the address of its first byte. -/
structure Fits (ps : List LeanNative.Replace.Ty) (vs : List LeanNative.Replace.Val) (ws : Nat → UInt64) (μ : ByteMem) : Prop where
  u64 : ∀ p : Nat, ps[p]? = some .u64 → (LeanNative.Replace.arg vs p).word = ws p
  bytes : ∀ p : Nat, ps[p]? = some .bytes → Bytes μ (ws p) (LeanNative.Replace.arg vs p)

/-- The code with the operations on arrays written as loads. -/
abbrev low (is : List LLVMInstr) : List LLVMInstr := is.flatMap readOp

theorem readOp_id {is : List LLVMInstr} (h : ∀ i ∈ is, isCall i = false) : is.flatMap readOp = is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    have := h i List.mem_cons_self
    have : readOp i = [i] := by cases i <;> first | rfl | cases this
    rw [this]; rfl

/-- What `exp_code` says of one expression. Its code always is `ins`. The run needs `Exp.Runs`: only arrays of
bytes are read, and only inside. -/
def ExpCode (ps : List LeanNative.Replace.Ty) (iv av : VarId) (st : LowerState) (c : Nat) (e : Exp) : Prop :=
  ∃ ins st1, ∃ x : Nat, ∃ o, (∀ ty F lbl phis acc k, lowerCodeCFG ty F lbl phis acc st (e.code iv av c k) =
      lowerCodeCFG ty (F - e.fresh) lbl phis (acc ++ ins) st1 (k x (c + e.fresh))) ∧
    Grow st st1 c ∧ ((∀ z : Nat, c + e.fresh ≤ z → st1.lookupVar? z = st.lookupVar? z) ∧
      (c ≤ x ∨ x = iv ∨ x = av ∨ x < ps.length)) ∧ x < c + e.fresh ∧ Look st1 i64 x o ∧ (∀ i ∈ low ins, isCall i = false) ∧
    ∀ rc σ vs ws i a, Holds ps.length iv av st σ ws i a → Fits ps vs ws σ.mem → e.Runs ps vs i a →
      ∃ σ', execInstrsBy rc σ (low ins) = .inr σ' ∧ evalOperand σ' o = .bits .i64 (e.eval vs i a).toBitVec ∧
        Same st σ σ'

theorem exec_append {rc : RunCall} {a b : List LLVMInstr} {s t u : ExecState}
    (h : execInstrsBy rc s a = .inr t) (h' : execInstrsBy rc t b = .inr u) :
    execInstrsBy rc s (a ++ b) = .inr u := (execInstrs_append rc a b s t h).trans h'

theorem noCall_append {a b : List LLVMInstr} (h : ∀ i ∈ a, isCall i = false)
    (h' : ∀ i ∈ b, isCall i = false) : ∀ i ∈ a ++ b, isCall i = false := fun i hi =>
  (List.mem_append.mp hi).elim (h i) (h' i)

/-! ## The read of a byte -/

theorem digits_last (n : Nat) : ∃ c, (natDigits n).getLast? = some c ∧ c ∉ ['b', 'p', 'c'] := by
  have key : ∀ fuel n acc, (∃ c, acc.getLast? = some c ∧ c ∉ ['b', 'p', 'c']) → ∃ c, (natDigitsAux fuel n acc).getLast? = some c ∧ c ∉ ['b', 'p', 'c'] := by
    intro fuel
    induction fuel with
    | zero => intro n acc h; exact h
    | succ fuel ih =>
      intro n acc h
      have h' : ∃ c, (digitChar (n % 10) :: acc).getLast? = some c ∧ c ∉ ['b', 'p', 'c'] := by
        cases acc with
        | nil => obtain ⟨c, h, -⟩ := h; cases h
        | cons x xs => rwa [List.getLast?_cons_cons]
      simp only [natDigitsAux]
      split
      · exact h'
      · exact ih _ _ h'
  have dig : ∀ d, d < 10 → digitChar d ∉ ['b', 'p', 'c'] := by decide
  have d0 := dig (n % 10) (Nat.mod_lt _ (by decide))
  simp only [natDigits, natDigitsAux]
  split
  · exact ⟨_, rfl, d0⟩
  · exact key _ _ _ ⟨_, rfl, d0⟩

/-- A register of the code generator ends in a digit. -/
theorem below_last {nt nj : Nat} {r : RegName} (h : RegBelowJ nt nj r) : ∃ c, r.toList.getLast? = some c ∧ c ∉ ['b', 'p', 'c'] := by
  have cat : ∀ (a : List Char) (n : Nat), ∃ c, (a ++ natDigits n).getLast? = some c ∧ c ∉ ['b', 'p', 'c'] := by
    intro a n
    obtain ⟨c, h, h'⟩ := digits_last n
    exact ⟨c, by rw [List.getLast?_append, h]; rfl, h'⟩
  rcases h with (⟨v, k, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨u, p, -, rfl⟩
  · have := cat ('v' :: (natDigits v ++ ['_'])) k
    rw [varReg_toList]; simpa using this
  · have := cat ['t'] k
    simpa [tmpReg, ppInt_toList] using this
  · have := cat ('j' :: 'p' :: 'h' :: 'i' :: (natDigits u ++ ['_'])) p
    rw [jpPhiReg_toList]; simpa using this

theorem suffix_ne {nt nj : Nat} {r r' : RegName} (h : RegBelowJ nt nj r') {s : String} {c : Char}
    (hs : s.toList = ['_', c]) (hc : c ∈ ['b', 'p', 'c']) : r ++ s ≠ r' := by
  intro e
  obtain ⟨c', h1, h2⟩ := below_last h
  rw [← e, String.toList_append, List.getLast?_append, hs] at h1
  cases h1
  exact h2 hc

/-- The four instructions of a read. -/
def readI (r : RegName) (b j : Operand) : List LLVMInstr :=
  [.inttoptr (r ++ "_b") .i64 b 0, .getelementptr (r ++ "_p") false (.int .i8) (.reg (r ++ "_b")) [(.i64, j)],
   .load (r ++ "_c") false (.int .i8) (.reg (r ++ "_p")) 1, .zext r .i8 (.reg (r ++ "_c")) .i64]

theorem load1 (rc : RunCall) {st : ExecState} (d : RegName) {o : Operand} {p : Nat} {b : BitVec 8}
    (hm : Heap st.mem) (hp : evalOperand st o = .ptr (BitVec.ofNat 64 p))
    {k : AllocBlock} (hk : k ∈ st.mem.allocs) (h1 : k.base ≤ p) (h2 : p + 1 ≤ k.base + k.size) (hb : st.mem.readByte p = .init b) :
    stepInstrBy rc st (.load d false (.int .i8) o 1) = .inr (bindReg st d (.bits .i8 b)) := by
  have h3 := (hm.sane k hk).2.2
  have e : (BitVec.ofNat 64 p).toNat = p := ofNat_toNat (by omega)
  have he : effectiveAlign (.int .i8) 1 = 1 := rfl
  have hc := access_ok hm hk (n := 1) (a := BitVec.ofNat 64 p) (by omega) (by omega) (by omega) false (fun h => by cases h)
  have hv : loadVal st.mem (BitVec.ofNat 64 p) (.int .i8) = .bits .i8 b := by
    unfold loadVal
    rw [e]
    show deserializeVal (.int .i8) [st.mem.readByte p] = _
    rw [hb]
    have := ByteMem.bytesToBv?_initBytes 8 [b]
    have h' : ByteMem.bvFromLEBytes 8 [b] = b := by
      apply BitVec.eq_of_toNat_eq
      have := b.isLt
      simp [ByteMem.bvFromLEBytes, ByteMem.natFromLEBytes]
    rw [h'] at this
    simp only [deserializeVal, deserializeValAux]
    exact congrArg (fun q : Option (BitVec 8) => match q with | some v => LLVMVal.bits .i8 v | none => .poison) this
  simp only [stepInstrBy, hp, he, show (LLVMType.int IntWidth.i8).byteSize = 1 from rfl, hc, hv]

theorem read_run {st : LowerState} {σ : ExecState} {ob oj : Operand} {w : UInt64} {v : LeanNative.Replace.Val} {j : UInt64} (c : VarId)
    (hb : evalOperand σ ob = .bits .i64 w.toBitVec) (hj : evalOperand σ oj = .bits .i64 j.toBitVec) (oldj : OpOldJ st.nextTmp st.nextJpUid oj)
    (B : Bytes σ.mem w v) (h : j.toNat < v.size) (rc : RunCall) :
    ∃ σ', execInstrsBy rc σ (readI (varReg c st.nextTmp) ob oj) = .inr σ' ∧
      evalOperand σ' (.reg (varReg c st.nextTmp)) = .bits .i64 (v.get j.toNat).toBitVec ∧ Same st σ σ' := by
  let r := varReg c st.nextTmp
  obtain ⟨k, hk, k1, k2⟩ := B.block
  obtain ⟨b, b1, b2⟩ := B.byte _ h
  let σ1 := bindReg σ (r ++ "_b") (.ptr w.toBitVec)
  let σ2 := bindReg σ1 (r ++ "_p") (.ptr (BitVec.ofNat 64 (w.toNat + j.toNat)))
  let σ3 := bindReg σ2 (r ++ "_c") (.bits .i8 b)
  let σ4 := bindReg σ3 r (.bits .i64 (v.get j.toNat).toBitVec)
  have s1 : Same st σ σ1 := (Same.refl st σ).bind _ fun r' h => suffix_ne h (c := 'b') rfl (by decide)
  have s2 : Same st σ σ2 := s1.bind _ fun r' h => suffix_ne h (c := 'p') rfl (by decide)
  have s3 : Same st σ σ3 := s2.bind _ fun r' h => suffix_ne h (c := 'c') rfl (by decide)
  have e1 : stepInstrBy rc σ (.inttoptr (r ++ "_b") .i64 ob 0) = .inr σ1 := by
    simp only [stepInstrBy, hb, σ1, ↓reduceDIte]
    exact congrArg (fun q => Sum.inr (bindReg σ (r ++ "_b") (.ptr q))) (BitVec.setWidth_eq _)
  have e2 : stepInstrBy rc σ1 (.getelementptr (r ++ "_p") false (.int .i8) (.reg (r ++ "_b")) [(.i64, oj)]) = .inr σ2 :=
    step_gepi rc σ1 _ (eval_bind ..) ((s1.eval oldj).trans hj) (Nat.lt_trans h B.small)
  have e3 : stepInstrBy rc σ2 (.load (r ++ "_c") false (.int .i8) (.reg (r ++ "_p")) 1) = .inr σ3 :=
    load1 rc _ (st := σ2) B.heap (eval_bind ..) hk (Nat.le_trans k1 (Nat.le_add_right _ _)) (by omega) b1
  have e4 : stepInstrBy rc σ3 (.zext r .i8 (.reg (r ++ "_c")) .i64) = .inr σ4 := by
    have : evalOperand σ3 (.reg (r ++ "_c")) = .bits .i8 b := eval_bind ..
    simp only [stepInstrBy, this, σ4, ← b2]
    rfl
  exact ⟨σ4, by simp only [readI, execInstrsBy]; simp only [r] at e1 e2 e3 e4; simp only [e1, e2, e3, e4], eval_bind .., s3.bind _ (fresh_var c (Nat.le_refl _))⟩

theorem lookup_extern (st : LowerState) (s : String) (x : VarId) : (st.needExtern s).lookupVar? x = st.lookupVar? x := by
  unfold LowerState.needExtern; split <;> rfl

theorem need_eq (st : LowerState) (s : String) : st.needExtern s = { st with externs := (st.needExtern s).externs } := by
  unfold LowerState.needExtern; split <;> rfl

/-- The state after a read. -/
def didRead (st : LowerState) (c : VarId) : LowerState :=
  ({ st with nextTmp := st.nextTmp + 1 }.needExtern LeanNative.Replace.readByte).bindVar c i64 (.reg (varReg c st.nextTmp))

theorem grow_read (st : LowerState) (c : VarId) : Grow st (didRead st c) c := by
  unfold didRead
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [need_eq]; rfl
  · rw [need_eq]; exact Nat.le_succ _
  · rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_lt hx), lookup_extern]; rfl

theorem look_read (st : LowerState) (c : VarId) : Look (didRead st c) i64 c (.reg (varReg c st.nextTmp)) := by
  unfold didRead
  refine ⟨by rw [lookupVar_bindVar, ite_eq_left rfl], .inl ⟨_, rfl, .inl (.inl ⟨c, st.nextTmp, ?_, rfl⟩)⟩⟩
  rw [need_eq]; exact Nat.lt_succ_self _

/-- The read as the code generator writes it. -/
def readC (r : RegName) (b j : Operand) : LLVMInstr :=
  .call (some r) (.int .i64) LeanNative.Replace.readByte [(.int .i64, b), (.int .i64, j)]

theorem low_read (r : RegName) (b j : Operand) : low [readC r b j] = readI r b j := by
  simp [low, readC, readOp, readI]

theorem cfg_read {st : LowerState} (hs : Sig st) {p x : VarId} {op ox : Operand} (hp : Look st i64 p op) (hx : Look st i64 x ox)
    (c : VarId) (ty F lbl phis acc) (k : Code) :
    lowerCodeCFG ty F lbl phis acc st (.call c i64 LeanNative.Replace.readByte [p, x] k) =
      lowerCodeCFG ty (F - 1) lbl phis (acc ++ [readC (varReg c st.nextTmp) op ox]) (didRead st c) k := by
  cases F with
  | zero => simp only [Nat.zero_sub, lowerCodeCFG]
  | succ F =>
    obtain ⟨s, he⟩ := hs.ext
    have h1 : (LeanNative.Replace.readByte.startsWith "lean_native_rt_") = false := by decide +kernel
    simp only [lowerCodeCFG, List.mapM_cons, List.mapM_nil, hp.look, hx.look, LowerState.freshVarReg, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, h1, hs.loc, he, Nat.add_sub_cancel]
    simp [llvmTypeOfLNIR, didRead, readC]
    rfl

theorem above_lit {st : LowerState} {c z : Nat} {o : Operand} (h : c + 1 ≤ z) :
    (st.bindVar c i64 o).lookupVar? z = st.lookupVar? z := by
  rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_gt h)]

theorem above_read {st : LowerState} {c z : Nat} (h : c + 1 ≤ z) : (didRead st c).lookupVar? z = st.lookupVar? z := by
  unfold didRead
  rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_gt h), lookup_extern]; rfl

theorem exp_code {ps : List LeanNative.Replace.Ty} (hps : ∀ t ∈ ps, t = .u64 ∨ t = .bytes) {iv av : VarId} {ui ua : Bool} (e : Exp) :
    ∀ {st : LowerState} {c : Nat}, e.wf ps ui ua = true → (.bytes ∈ ps → Sig st) → Vars ps.length iv av st c →
      ExpCode ps iv av st c e := by
  induction e with
  | lit n =>
    intro st c h hs v
    refine ⟨[], st.bindVar c i64 (.constInt .i64 (BitVec.ofNat 64 n)), c, _, ?_, grow_var st c i64 _ (Nat.le_refl _),
      ⟨fun z hz => above_lit hz, .inl (Nat.le_refl _)⟩, Nat.lt_succ_self _, look_lit .., by simp, fun rc σ vs ws i a _ _ _ => ⟨σ, rfl, rfl, .refl _ _⟩⟩
    intro ty F lbl phis acc k
    simp only [Exp.code, Exp.fresh, List.append_nil]
    exact cfg_lit ..
  | param p =>
    intro st c h hs v
    have hp : p < ps.length := by
      simp only [Exp.wf, beq_iff_eq] at h
      exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨o, l⟩ := v.param p hp
    exact ⟨[], st, p, o, by intros; simp [Exp.code, Exp.fresh], .refl _ _, ⟨fun _ _ => rfl, .inr (.inr (.inr hp))⟩, Nat.lt_of_lt_of_le hp v.np, l,
      by simp, fun rc σ vs ws i a H M _ => ⟨σ, rfl, (H.param p hp o l).trans (by rw [← M.u64 p (beq_iff_eq.mp h)]; rfl), .refl _ _⟩⟩
  | idx =>
    intro st c h hs v
    obtain ⟨o, l⟩ := v.idx
    exact ⟨[], st, iv, o, by intros; simp [Exp.code, Exp.fresh], .refl _ _, ⟨fun _ _ => rfl, .inr (.inl rfl)⟩, v.iv, l,
      by simp, fun rc σ vs ws i a H _ _ => ⟨σ, rfl, H.idx o l, .refl _ _⟩⟩
  | acc =>
    intro st c h hs v
    obtain ⟨o, l⟩ := v.acc
    exact ⟨[], st, av, o, by intros; simp [Exp.code, Exp.fresh], .refl _ _, ⟨fun _ _ => rfl, .inr (.inr (.inl rfl))⟩, v.av, l,
      by simp, fun rc σ vs ws i a H _ _ => ⟨σ, rfl, H.acc o l, .refl _ _⟩⟩
  | size p =>
    intro st c h hs v
    refine ⟨[], st.bindVar c i64 (.constInt .i64 0#64), c, _, ?_, grow_var st c i64 _ (Nat.le_refl _),
      ⟨fun z hz => above_lit hz, .inl (Nat.le_refl _)⟩, Nat.lt_succ_self _, look_lit .., by simp, fun rc σ vs ws i a _ _ r => r.elim⟩
    intro ty F lbl phis acc k
    simp only [Exp.code, Exp.fresh, List.append_nil]
    exact cfg_lit ..
  | read p j ih =>
    intro st c h hs v
    simp only [Exp.wf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hb : ps[p]? = some .bytes := h.1.resolve_left fun e => by
      rcases hps _ (List.mem_of_getElem? e) with h | h <;> cases h
    have hp : p < ps.length := (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨i1, s1, x, ox, c1, g1, a1, x1, l1, n1, r1⟩ := ih h.2 hs v
    obtain ⟨op, lp⟩ := v.param p hp
    have lp1 := lp.grow g1 (Nat.lt_of_lt_of_le hp v.np)
    refine ⟨i1 ++ [readC (varReg (c + j.fresh) s1.nextTmp) op ox], didRead s1 (c + j.fresh), c + j.fresh, _, ?_,
      g1.trans (grow_read ..) (Nat.le_add_right _ _),
      ⟨fun z hz => by
        simp only [Exp.fresh] at hz
        rw [above_read (by omega), a1.1 z (by omega)], .inl (by omega)⟩,
      Nat.lt_succ_self _, look_read .., ?_, ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, cfg_read (g1.sig (hs (List.mem_of_getElem? hb))) lp1 l1]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc]
    · rw [low, List.flatMap_append]
      refine noCall_append n1 ?_
      rw [show List.flatMap readOp [_] = _ from low_read ..]
      simp [readI, isCall]
    · intro rc σ vs ws i ac H M r
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs ws i ac H M r.2.1
      have H1 := H.carry v g1 q1
      obtain ⟨σ2, e2, w2, q2⟩ := read_run (st := s1) (c + j.fresh) (H1.param p hp _ lp1) w1 l1.old (by rw [q1.mem]; exact M.bytes p hb) r.2.2 rc
      refine ⟨σ2, ?_, w2, q1.trans g1 q2⟩
      rw [low, List.flatMap_append, show List.flatMap readOp [_] = _ from low_read ..]
      exact exec_append e1 e2
  | bin op a b iha ihb =>
    intro st c h hs v
    simp only [Exp.wf, Bool.and_eq_true] at h
    obtain ⟨i1, s1, x, ox, c1, g1, a1, x1, l1, n1, r1⟩ := iha h.1 hs v
    have v1 := v.grow g1 (Nat.le_add_right c a.fresh)
    obtain ⟨i2, s2, y, oy, c2, g2, a2, y2, l2, n2, r2⟩ := ihb h.2 (fun m => g1.sig (hs m)) v1
    have l1' := l1.grow g2 x1
    obtain ⟨i3, s3, o, c3, g3, l3, n3, r3⟩ := op_code (c + a.fresh + b.fresh) l1' l2 op
    refine ⟨i1 ++ i2 ++ i3, s3, c + a.fresh + b.fresh, o, ?_, (g1.trans g2 (by omega)).trans g3 (by omega),
      ⟨fun z hz => by
        simp only [Exp.fresh] at hz
        rw [op_else l1' l2 op c3 z (Nat.ne_of_gt (by omega)), a2.1 z (by omega), a1.1 z (by omega)], .inl (by omega)⟩,
      by simp only [Exp.fresh]; omega, l3, by simp only [low, List.flatMap_append, readOp_id n3]; exact noCall_append (noCall_append n1 n2) n3, ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, c2, cfg_letOp c3]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc]
    · intro rc σ vs ws i ac H M r
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs ws i ac H M r.1
      have H1 := H.carry v g1 q1
      obtain ⟨σ2, e2, w2, q2⟩ := r2 rc σ1 vs ws i ac H1 (by rw [q1.mem]; exact M) r.2
      obtain ⟨σ3, e3, w3, q3⟩ := r3 rc σ2 _ _ ((q2.eval l1.old).trans w1) w2
      exact ⟨σ3, by simp only [low, List.flatMap_append, readOp_id n3]; exact exec_append (exec_append e1 e2) e3, w3, (q1.trans g1 q2).trans (g1.trans g2 (by omega)) q3⟩
  | ite op a b t e iha ihb iht ihe =>
    intro st c h hs v
    simp only [Exp.wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, ht⟩, he⟩ := h
    obtain ⟨i1, s1, x, ox, c1, g1, a1, x1, l1, n1, r1⟩ := iha ha hs v
    have v1 := v.grow g1 (Nat.le_add_right c a.fresh)
    obtain ⟨i2, s2, y, oy, c2, g2, a2, y2, l2, n2, r2⟩ := ihb hb (fun m => g1.sig (hs m)) v1
    have v2 := v1.grow g2 (Nat.le_add_right _ b.fresh)
    obtain ⟨i3, s3, u, ou, c3, g3, a3, u3, l3, n3, r3⟩ := iht ht (fun m => g2.sig (g1.sig (hs m))) v2
    have v3 := v2.grow g3 (Nat.le_add_right _ t.fresh)
    obtain ⟨i4, s4, w, ow, c4, g4, a4, w4, l4, n4, r4⟩ := ihe he (fun m => g3.sig (g2.sig (g1.sig (hs m)))) v3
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
      ⟨fun z hz => by
        simp only [Exp.fresh] at hz
        rw [select_else l5 lu5 lw5 c6 z (Nat.ne_of_gt (by omega)), cmp_else lx ly op c5 z (Nat.ne_of_gt (by omega)),
          a4.1 z (by omega), a3.1 z (by omega), a2.1 z (by omega), a1.1 z (by omega)], .inl (by omega)⟩,
      by simp only [Exp.fresh]; omega, l6,
      by simp only [low, List.flatMap_append, readOp_id n5, readOp_id n6]; exact noCall_append n1 (noCall_append n2 (noCall_append n3 (noCall_append n4 (noCall_append n5 n6)))), ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, c2, c3, c4, cfg_letOp c5, cfg_letOp c6]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd]
    · intro rc σ vs ws i ac H M r
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs ws i ac H M r.1
      have H1 := H.carry v g1 q1
      obtain ⟨σ2, e2, w2, q2⟩ := r2 rc σ1 vs ws i ac H1 (by rw [q1.mem]; exact M) r.2.1
      have H2 := H1.carry v1 g2 q2
      obtain ⟨σ3, e3, w3, q3⟩ := r3 rc σ2 vs ws i ac H2 (by rw [q2.mem, q1.mem]; exact M) r.2.2.1
      have H3 := H2.carry v2 g3 q3
      obtain ⟨σ4, e4, w4, q4⟩ := r4 rc σ3 vs ws i ac H3 (by rw [q3.mem, q2.mem, q1.mem]; exact M) r.2.2.2
      have q24 := q3.trans g3 q4
      have q14 := q2.trans g2 q24
      obtain ⟨σ5, e5, w5, q5⟩ := r5 rc σ4 _ _ ((q14.eval l1.old).trans w1) ((q24.eval l2.old).trans w2)
      obtain ⟨σ6, e6, w6, q6⟩ := r6 rc σ5 _ _ _ w5 ((q5.eval lu.old).trans ((q4.eval l3.old).trans w3))
        ((q5.eval l4.old).trans w4)
      refine ⟨σ6, by simp only [low, List.flatMap_append, readOp_id n5, readOp_id n6]; exact exec_append e1 (exec_append e2 (exec_append e3 (exec_append e4 (exec_append e5 e6)))), ?_,
        q1.trans g1 (q14.trans g14 (q5.trans g5 q6))⟩
      rw [w6]
      simp only [Exp.eval]

/-! ## Expressions of the total alone

The code of the last step of the parent reads its operand from a variable above the fresh ones. -/

theorem Look.over {st st1 : LowerState} {c : Nat} {ty : LNIRType} {x : VarId} {op : Operand} (h : Look st ty x op) (g : Grow st st1 c)
    (hx : st1.lookupVar? x = st.lookupVar? x) : Look st1 ty x op :=
  ⟨hx.trans h.look, h.old.mono g.tmp (by rw [g.uid]; exact Nat.le_refl _)⟩

/-- `exp_code` for an expression of the total alone. The total may be a variable above the fresh ones. -/
theorem acc_code {av : Nat} (iv : Nat) (e : Exp) : ∀ {st : LowerState} {c : Nat} {ov : Operand}, e.wf [] false true = true →
    Look st i64 av ov → (av < c ∨ c + e.fresh ≤ av) →
    ∃ ins st1, ∃ x : Nat, ∃ o, (∀ ty F lbl phis acc k, lowerCodeCFG ty F lbl phis acc st (e.code iv av c k) =
        lowerCodeCFG ty (F - e.fresh) lbl phis (acc ++ ins) st1 (k x (c + e.fresh))) ∧
      Grow st st1 c ∧ (x = av ∨ c ≤ x ∧ x < c + e.fresh) ∧
      (∀ z : Nat, c + e.fresh ≤ z → st1.lookupVar? z = st.lookupVar? z) ∧
      Look st1 i64 x o ∧ (∀ i ∈ ins, isCall i = false) ∧
      ∀ rc σ vs i (a : UInt64), evalOperand σ ov = .bits .i64 a.toBitVec →
        ∃ σ', execInstrsBy rc σ ins = .inr σ' ∧ evalOperand σ' o = .bits .i64 (e.eval vs i a).toBitVec ∧ Same st σ σ' := by
  have keep : ∀ {st st1 : LowerState} {c n m x : Nat}, Grow st st1 (c + n) → (∀ z : Nat, c + n + m ≤ z → st1.lookupVar? z = st.lookupVar? z) →
      (av < c ∨ c + n + m ≤ av) → (x = av ∨ c ≤ x ∧ x < c + n) → st1.lookupVar? x = st.lookupVar? x := by
    intro st st1 c n m x g h ha hx
    rcases hx with rfl | hx
    · rcases ha with ha | ha
      · exact g.vars _ (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))
      · exact h _ ha
    · exact g.vars _ hx.2
  induction e with
  | lit n =>
    intro st c ov h l ha
    refine ⟨[], st.bindVar c i64 (.constInt .i64 (BitVec.ofNat 64 n)), c, _, ?_, grow_var st c i64 _ (Nat.le_refl _),
      .inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, fun z hz => ?_, look_lit .., by simp, fun rc σ vs i a _ => ⟨σ, rfl, rfl, .refl _ _⟩⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code, Exp.fresh, List.append_nil]
      exact cfg_lit ..
    · rw [lookupVar_bindVar, ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hz))]
  | acc =>
    intro st c ov h l ha
    exact ⟨[], st, av, ov, by intros; simp [Exp.code, Exp.fresh], .refl _ _, .inl rfl, fun _ _ => rfl, l,
      by simp, fun rc σ vs i a H => ⟨σ, rfl, H, .refl _ _⟩⟩
  | param p => intro st c ov h; simp [Exp.wf] at h
  | idx => intro st c ov h; simp [Exp.wf] at h
  | size p => intro st c ov h; simp [Exp.wf] at h
  | read p j ih => intro st c ov h; simp [Exp.wf] at h
  | bin op a b iha ihb =>
    intro st c ov h l ha
    simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [Exp.fresh] at ha
    obtain ⟨i1, s1, x, ox, c1, g1, x1, t1, l1, n1, r1⟩ := iha (c := c) h.1 l (by omega)
    have l' : Look s1 i64 av ov := l.over g1 (by
      rcases ha with ha | ha
      · exact g1.vars _ ha
      · exact t1 _ (by omega))
    obtain ⟨i2, s2, y, oy, c2, g2, y2, t2, l2, n2, r2⟩ := ihb (c := c + a.fresh) h.2 l' (by omega)
    have l1' : Look s2 i64 x ox := l1.over g2 (keep g2 t2 (by omega) x1)
    obtain ⟨i3, s3, o, c3, g3, l3, n3, r3⟩ := op_code (c + a.fresh + b.fresh) l1' l2 op
    have t3 := op_else l1' l2 op c3
    refine ⟨i1 ++ i2 ++ i3, s3, c + a.fresh + b.fresh, o, ?_, (g1.trans g2 (by omega)).trans g3 (by omega),
      .inr ⟨by omega, by simp only [Exp.fresh]; omega⟩, fun z hz => ?_, l3, noCall_append (noCall_append n1 n2) n3, ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, c2, cfg_letOp c3]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc]
    · simp only [Exp.fresh] at hz
      rw [t3 z (Nat.ne_of_gt (by omega)), t2 z (by omega), t1 z (by omega)]
    · intro rc σ vs i ac H
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs i ac H
      obtain ⟨σ2, e2, w2, q2⟩ := r2 rc σ1 vs i ac ((q1.eval l.old).trans H)
      obtain ⟨σ3, e3, w3, q3⟩ := r3 rc σ2 _ _ ((q2.eval l1.old).trans w1) w2
      exact ⟨σ3, exec_append (exec_append e1 e2) e3, w3, (q1.trans g1 q2).trans (g1.trans g2 (by omega)) q3⟩
  | ite op a b t e iha ihb iht ihe =>
    intro st c ov h l ha
    simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [Exp.fresh] at ha
    obtain ⟨⟨⟨wa, wb⟩, wt⟩, we⟩ := h
    obtain ⟨i1, s1, x, ox, c1, g1, x1, t1, l1, n1, r1⟩ := iha (c := c) wa l (by omega)
    have la1 : Look s1 i64 av ov := l.over g1 (by
      rcases ha with ha | ha
      · exact g1.vars _ ha
      · exact t1 _ (by omega))
    obtain ⟨i2, s2, y, oy, c2, g2, y2, t2, l2, n2, r2⟩ := ihb (c := c + a.fresh) wb la1 (by omega)
    have la2 : Look s2 i64 av ov := la1.over g2 (keep (x := av) (n := a.fresh) g2 t2 (by omega) (.inl rfl))
    obtain ⟨i3, s3, u, ou, c3, g3, u3, t3, l3, n3, r3⟩ := iht (c := c + a.fresh + b.fresh) wt la2 (by omega)
    have la3 : Look s3 i64 av ov := la2.over g3 (keep (x := av) (n := b.fresh) g3 t3 (by omega) (.inl rfl))
    obtain ⟨i4, s4, w, ow, c4, g4, w4, t4, l4, n4, r4⟩ := ihe (c := c + a.fresh + b.fresh + t.fresh) we la3 (by omega)
    have g24 := g3.trans g4 (Nat.le_add_right _ t.fresh)
    have g14 := g2.trans g24 (Nat.le_add_right _ b.fresh)
    have t24 : ∀ z : Nat, c + a.fresh + b.fresh + (t.fresh + e.fresh) ≤ z → s4.lookupVar? z = s2.lookupVar? z := fun z hz => by
      rw [t4 z (by omega), t3 z (by omega)]
    have t14 : ∀ z : Nat, c + a.fresh + (b.fresh + t.fresh + e.fresh) ≤ z → s4.lookupVar? z = s1.lookupVar? z := fun z hz => by
      rw [t24 z (by omega), t2 z (by omega)]
    have lx := l1.over g14 (keep g14 t14 (by omega) x1)
    have ly := l2.over g24 (keep g24 t24 (by omega) y2)
    have lu := l3.over g4 (keep g4 t4 (by omega) u3)
    obtain ⟨i5, s5, o5, c5, g5, l5, n5, r5⟩ := cmp_code (c + a.fresh + b.fresh + t.fresh + e.fresh) lx ly op
    have t5 := cmp_else lx ly op c5
    have lu5 : Look s5 i64 u ou := lu.over g5 (t5 _ (by
      rcases u3 with rfl | u3
      · exact fun e => absurd (show (_ : Nat) = _ from e) (by omega)
      · exact Nat.ne_of_lt (by omega)))
    have lw5 : Look s5 i64 w ow := l4.over g5 (t5 _ (by
      rcases w4 with rfl | w4
      · exact fun e => absurd (show (_ : Nat) = _ from e) (by omega)
      · exact Nat.ne_of_lt (by omega)))
    obtain ⟨i6, s6, o6, c6, g6, l6, n6, r6⟩ := select_code (c + a.fresh + b.fresh + t.fresh + e.fresh + 1) l5 lu5 lw5
    have t6 := select_else l5 lu5 lw5 c6
    refine ⟨i1 ++ (i2 ++ (i3 ++ (i4 ++ (i5 ++ i6)))), s6, _, o6, ?_,
      g1.trans (g14.trans (g5.trans g6 (by omega)) (by omega)) (by omega),
      .inr ⟨by omega, by simp only [Exp.fresh]; omega⟩, fun z hz => ?_, l6,
      noCall_append n1 (noCall_append n2 (noCall_append n3 (noCall_append n4 (noCall_append n5 n6)))), ?_⟩
    · intro ty F lbl phis acc k
      simp only [Exp.code]
      rw [c1, c2, c3, c4, cfg_letOp c5, cfg_letOp c6]
      simp only [Exp.fresh, List.append_assoc, Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd]
    · simp only [Exp.fresh] at hz
      rw [t6 z (Nat.ne_of_gt (by omega)), t5 z (Nat.ne_of_gt (by omega)), t14 z (by omega), t1 z (by omega)]
    · intro rc σ vs i ac H
      obtain ⟨σ1, e1, w1, q1⟩ := r1 rc σ vs i ac H
      have H1 := (q1.eval l.old).trans H
      obtain ⟨σ2, e2, w2, q2⟩ := r2 rc σ1 vs i ac H1
      have H2 := (q2.eval la1.old).trans H1
      obtain ⟨σ3, e3, w3, q3⟩ := r3 rc σ2 vs i ac H2
      obtain ⟨σ4, e4, w4, q4⟩ := r4 rc σ3 vs i ac ((q3.eval la2.old).trans H2)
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
