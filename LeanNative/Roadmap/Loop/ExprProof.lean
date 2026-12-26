import LeanNative.Roadmap.Loop.Pop
import LeanNative.Backend.LLVMAst.Eval
import Std.Data.String.ToNat

/-! # Registers, and the correctness of `lowerExp` -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

theorem rn_inj {i j : Nat} (h : rn i = rn j) : i = j := by
  apply Nat.repr_injective
  have := congrArg String.toList h
  simp only [rn, String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_inj.mp this

theorem bn_inj {i j : Nat} (h : bn i = bn j) : i = j := by
  apply Nat.repr_injective
  have := congrArg String.toList h
  simp only [bn, String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_inj.mp this

/-- An operand of the lowering: a constant, or a register below `n`. -/
inductive Op (n : Nat) : Operand → Prop where
  | const (w : IntWidth) (v : BitVec w.bits) : Op n (.constInt w v)
  | null : Op n .constNull
  | lanes (w : IntWidth) (v : BitVec w.bits) (k : Nat) : Op n (constLanes w v k)
  | reg (i : Nat) (h : i < n) : Op n (reg i)

theorem Op.mono {n m : Nat} {o : Operand} (h : Op n o) (hle : n ≤ m) : Op m o := by
  cases h with
  | const => exact .const ..
  | null => exact .null
  | lanes => exact .lanes ..
  | reg i h => exact .reg i (by omega)

/-- `st'` agrees with `st` on the registers below `n`. -/
def Frame (n : Nat) (st st' : ExecState) : Prop :=
  ∀ i, i < n → lookupReg st' (rn i) = lookupReg st (rn i)

theorem Frame.trans {n m : Nat} {a b c : ExecState} (h : Frame n a b) (h' : Frame m b c)
    (hle : n ≤ m) : Frame n a c :=
  fun i hi => (h' i (by omega)).trans (h i hi)

theorem Frame.mono {n m : Nat} {a b : ExecState} (h : Frame m a b) (hle : n ≤ m) : Frame n a b :=
  fun i hi => h i (by omega)

theorem eval_lanes (st : ExecState) (w : IntWidth) (v : BitVec w.bits) (k : Nat) :
    evalOperand st (constLanes w v k) = .ofList (List.replicate k (.bits w v)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [constLanes, evalOperand, ih, List.replicate_succ, LLVMVal.ofList]

theorem typed_lanes (st : ExecState) (w : IntWidth) (v : BitVec w.bits) (k : Nat) :
    evalTypedOperand st (.vec k (.int w)) (constLanes w v k) = evalOperand st (constLanes w v k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [constLanes, evalOperand, evalTypedOperand, ite_true] at ih ⊢
      rw [ih]

theorem Op.eval {n : Nat} {o : Operand} (h : Op n o) {st st' : ExecState} (hf : Frame n st st') :
    evalOperand st' o = evalOperand st o := by
  cases h with
  | const => rfl
  | null => rfl
  | lanes => rw [eval_lanes, eval_lanes]
  | reg i h => simp [Loop.reg, evalOperand, hf i h]

theorem Op.typed {n : Nat} {o : Operand} (h : Op n o) (st : ExecState) (w : IntWidth) :
    evalTypedOperand st (.int w) o = evalOperand st o := by
  cases h with
  | lanes _ _ k => cases k <;> rfl
  | _ => rfl

theorem Op.typedPtr {n : Nat} {o : Operand} (h : Op n o) (st : ExecState) :
    evalTypedOperand st ptrTy o = evalOperand st o := by
  cases h with
  | lanes _ _ k => cases k <;> rfl
  | _ => rfl

/-- An operand that can also be read at type `t`. -/
structure OpT (n : Nat) (t : Ty) (o : Operand) : Prop where
  op : Op n o
  typed : ∀ st, evalTypedOperand st t.ll o = evalOperand st o

theorem Op.int {n : Nat} {o : Operand} (h : Op n o) (w : IntWidth) : OpT n (.int w) o :=
  ⟨h, fun st => h.typed st w⟩

theorem OpT.reg {n : Nat} (t : Ty) (i : Nat) (h : i < n) : OpT n t (reg i) := ⟨.reg i h, fun _ => rfl⟩

theorem OpT.lanes {n : Nat} (w : IntWidth) (v : BitVec w.bits) (k : Nat) :
    OpT n (.vec k w) (constLanes w v k) := ⟨.lanes .., fun st => typed_lanes st w v k⟩

theorem OpT.mono {n m : Nat} {t : Ty} {o : Operand} (h : OpT n t o) (hle : n ≤ m) : OpT m t o :=
  ⟨h.op.mono hle, h.typed⟩

theorem OpT.eval {n : Nat} {t : Ty} {o : Operand} (h : OpT n t o) {st st' : ExecState}
    (hf : Frame n st st') : evalOperand st' o = evalOperand st o := h.op.eval hf

/-- The machine value of a word or a vector. -/
def Ty.toVal : (t : Ty) → t.Val → LLVMVal
  | .int w, b => .bits w b
  | .vec _ w, v => .ofList (v.toList.map (.bits w))

@[simp] theorem lookup_bind_same (st : ExecState) (r : RegName) (v : LLVMVal) :
    lookupReg (bindReg st r v) r = some v := by
  simp [lookupReg, bindReg]

theorem lookup_bind_ne (st : ExecState) {r r' : RegName} (v : LLVMVal) (h : r' ≠ r) :
    lookupReg (bindReg st r v) r' = lookupReg st r' := by
  simp [lookupReg, bindReg, List.lookup, beq_eq_false_iff_ne.mpr h]

@[simp] theorem eval_reg_bind (st : ExecState) (i : Nat) (v : LLVMVal) :
    evalOperand (bindReg st (rn i) v) (reg i) = v := by
  simp [reg, evalOperand]

theorem eval_reg_bind_ne (st : ExecState) {i j : Nat} (v : LLVMVal) (h : i ≠ j) :
    evalOperand (bindReg st (rn j) v) (reg i) = evalOperand st (reg i) := by
  simp [reg, evalOperand, lookup_bind_ne st v (fun e => h (rn_inj e))]

theorem Frame.bind (st : ExecState) {n j : Nat} (v : LLVMVal) (h : n ≤ j) :
    Frame n st (bindReg st (rn j) v) :=
  fun i hi => lookup_bind_ne st v (fun e => by have := rn_inj e; omega)

@[simp] theorem bind_mem (st : ExecState) (r : RegName) (v : LLVMVal) :
    (bindReg st r v).mem = st.mem := rfl

@[simp] theorem eval_const (st : ExecState) (w : IntWidth) (v : BitVec w.bits) :
    evalOperand st (.constInt w v) = .bits w v := rfl

/-- A handler for calls that gives the intrinsics their meaning, as the interpreter's own does
(`runCallWith_intrinsic`). -/
abbrev RunCall := { rc : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
    List LLVMVal → ExecOutcome ⊕ ExecState //
  ∀ st d cc ty g args v, g ≠ "llvm.trap" → intrinsicResult g args = some v →
    rc st (some d) cc ty g args = .inr (bindReg st d v) }

theorem runCallWith_intrinsic (M : LLVMModule) (f : Nat)
    (O : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) (st : ExecState) (d : RegName)
    (cc : CallingConv) (ty : LLVMType) (g : GlobalSym) (args : List LLVMVal) (v : LLVMVal)
    (hg : g ≠ "llvm.trap") (h : intrinsicResult g args = some v) :
    runCallWith M f st (some d) cc ty g args O = .inr (bindReg st d v) := by
  cases f <;> simp only [runCallWith, beq_eq_false_iff_ne.mpr hg, h, Bool.false_eq_true, ite_false]

theorem execInstrs_append (rc : RunCall) (a b : List LLVMInstr) (st st' : ExecState)
    (h : execInstrsBy rc st a = .inr st') :
    execInstrsBy rc st (a ++ b) = execInstrsBy rc st' b := by
  induction a generalizing st with
  | nil => simp only [execInstrsBy, Sum.inr.injEq] at h; subst h; rfl
  | cons i r ih =>
    simp only [List.cons_append, execInstrsBy] at h ⊢
    split at h
    · cases h
    · exact ih _ h

/-! ## Single instructions -/

theorem two_pow_bits (w : IntWidth) : 2 ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
  have := w.bits_pos
  rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel this]

theorem bvSigned_eq (w : IntWidth) (v : BitVec w.bits) : bvSigned w v = v.toInt := by
  unfold bvSigned
  rw [BitVec.toInt_eq_toNat_cond]
  have h := two_pow_bits w
  have h1 : (2 : Int) ^ w.bits = ((2 ^ w.bits : Nat) : Int) := by simp
  have h2 : (2 : Int) ^ (w.bits - 1) = ((2 ^ (w.bits - 1) : Nat) : Int) := by simp
  simp only [h1, h2, Int.ofNat_eq_natCast]
  generalize 2 ^ w.bits = P at *
  generalize 2 ^ (w.bits - 1) = Q at *
  split <;> split <;> omega

theorem icmp_ok (op : CmpOp) (w : IntWidth) (a b : BitVec w.bits) :
    (if icmpEval (cmpPred op) w a b then 1#1 else 0#1) = BitVec.ofBool (op.eval a b) := by
  have : icmpEval (cmpPred op) w a b = op.eval a b := by
    cases op <;> simp [cmpPred, icmpEval, CmpOp.eval, bvSigned_eq, BitVec.ult, BitVec.ule,
      BitVec.slt, BitVec.sle]
  rw [this]
  cases op.eval a b <;> rfl

theorem step_icmp (rc : RunCall) (st : ExecState) (d : RegName) (op : CmpOp) (w : IntWidth)
    {a b : Operand} {x y : BitVec w.bits} (ha : evalOperand st a = .bits w x)
    (hb : evalOperand st b = .bits w y) :
    stepInstrBy rc st (.icmp d (cmpPred op) (.int w) a b) =
      .inr (bindReg st d (.bits .i1 (BitVec.ofBool (op.eval x y)))) := by
  have := icmp_ok op w x y
  simp only [stepInstrBy, ha, hb, ↓reduceDIte]
  rw [← this]

theorem step_select (rc : RunCall) (st : ExecState) (d : RegName) (w : IntWidth) {n : Nat}
    {c a b : Operand} {t : BitVec 1} (hc : evalOperand st c = .bits .i1 t) (oa : Op n a)
    (ob : Op n b) :
    stepInstrBy rc st (.select d c (.int w) a b) =
      .inr (bindReg st d (if truth t then evalOperand st a else evalOperand st b)) := by
  simp only [stepInstrBy, hc, oa.typed, ob.typed]
  rcases BitVec.eq_zero_or_eq_one t with rfl | rfl <;> rfl

theorem width_toNat (w : IntWidth) : (BitVec.ofNat w.bits w.bits).toNat = w.bits := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt Nat.lt_two_pow_self]

theorem beq_zero (w : IntWidth) (v : BitVec w.bits) : (v == 0#w.bits) = decide (v.toNat = 0) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem width_ne_zero (w : IntWidth) : (BitVec.ofNat w.bits w.bits == 0#w.bits) = false := by
  have := w.bits_pos
  rw [beq_zero, width_toNat]; simp; omega

theorem one_ne_zero (w : IntWidth) : ((1 : BitVec w.bits) == 0#w.bits) = false := by
  have : 1 < 2 ^ w.bits := Nat.one_lt_two_pow (by have := w.bits_pos; omega)
  rw [beq_zero]; simp [Nat.mod_eq_of_lt this]

@[simp] theorem truth_ofBool (b : Bool) : truth (BitVec.ofBool b) = b := by cases b <;> rfl

theorem step_amt (rc : RunCall) (st : ExecState) (d : RegName) (w : IntWidth) {b : Operand}
    {y : BitVec w.bits} (hb : evalOperand st b = .bits w y) :
    stepInstrBy rc st (.urem d w b (.constInt w (BitVec.ofNat w.bits w.bits))) =
      .inr (bindReg st d (.bits w (y % BitVec.ofNat w.bits w.bits))) := by
  simp only [stepInstrBy, divOrRem, hb, eval_const, ↓reduceDIte, width_ne_zero,
    Bool.false_eq_true, ite_false, Bool.false_and, ite_true]

theorem amt_toNat (w : IntWidth) (y : BitVec w.bits) :
    (y % BitVec.ofNat w.bits w.bits).toNat = y.toNat % w.bits := by
  rw [BitVec.toNat_umod, width_toNat]

theorem amt_lt (w : IntWidth) (y : BitVec w.bits) :
    ¬ w.bits ≤ (y % BitVec.ofNat w.bits w.bits).toNat := by
  rw [amt_toNat]; have := Nat.mod_lt y.toNat w.bits_pos; omega

/-- What the code of an expression does: it only adds registers from `n` on. -/
structure ERuns (n : Nat) (st : ExecState) (c : ECode) (v : LLVMVal) : Prop where
  run : ∃ st', (∀ rc : RunCall, execInstrsBy rc st c.is = .inr st') ∧ evalOperand st' c.op = v ∧
    Frame n st st' ∧ st'.mem = st.mem
  le : n ≤ c.n
  op : Op c.n c.op

theorem lowerDiv_ok (r : Bool) (w : IntWidth) {a b : Operand} {n : Nat} {st : ExecState}
    {x y : BitVec w.bits} (oa : Op n a) (ob : Op n b) (ha : evalOperand st a = .bits w x)
    (hb : evalOperand st b = .bits w y) :
    ERuns n st (lowerBin (if r then .urem else .udiv) w a b n)
      (.bits w ((if r then BinOp.urem else .udiv).eval x y)) := by
  have f1 : ∀ v, Frame n st (bindReg st (rn n) v) := fun v => .bind st v (Nat.le_refl _)
  let z := BitVec.ofBool (y == 0)
  let d := if truth z then (1 : BitVec w.bits) else y
  have hd : (d == 0#w.bits) = false := by
    simp only [d, z, truth_ofBool]
    by_cases h : y = 0
    · simpa [h] using one_ne_zero w
    · have h' : ¬ y = 0#w.bits := h
      simp [h']
  let s1 := bindReg st (rn n) (.bits .i1 z)
  let s2 := bindReg s1 (rn (n + 1)) (.bits w d)
  have h1 : ∀ rc : RunCall, stepInstrBy rc st (.icmp (rn n) .eq (.int w) b (.constInt w 0)) = .inr s1 :=
    fun rc => step_icmp rc st _ .eq w hb (eval_const st w 0)
  have h2 : ∀ rc : RunCall, stepInstrBy rc s1
      (.select (rn (n + 1)) (reg n) (.int w) (.constInt w 1) b) = .inr s2 := fun rc => by
    rw [step_select rc s1 _ w (eval_reg_bind _ _ _) (.const (n := n) w 1) ob, ob.eval (f1 _), hb]
    simp only [s2, d, eval_const]
    split <;> rfl
  have f2 : Frame n st s2 := (f1 _).trans (.bind _ _ (Nat.le_succ _)) (Nat.le_refl _)
  have e2 : evalOperand s2 (reg (n + 1)) = .bits w d := eval_reg_bind _ _ _
  have z2 : ∀ v, evalOperand (bindReg s2 (rn (n + 2)) v) (reg n) = .bits .i1 z := fun v => by
    rw [eval_reg_bind_ne _ _ (by omega), eval_reg_bind_ne _ _ (by omega)]
    exact eval_reg_bind _ _ _
  have f3 : ∀ v, Frame n st (bindReg s2 (rn (n + 2)) v) := fun v =>
    f2.trans (.bind _ _ (by omega)) (Nat.le_refl _)
  have hv : (if r then BinOp.urem else .udiv).eval x y =
      if truth z then (if r then x else 0) else if r then x % d else x / d := by
    by_cases h : y = 0
    · have ht : truth z = true := by simp only [z, h, BEq.rfl, truth_ofBool]
      rw [ht]; cases r <;> simp [h, BinOp.eval]
    · have h' : ¬ y = 0#w.bits := h
      cases r <;> simp [z, d, h', BinOp.eval]
  have hl : (lowerBin (if r then .urem else .udiv) w a b n).op = reg (n + 3) := by cases r <;> rfl
  have hn : (lowerBin (if r then .urem else .udiv) w a b n).n = n + 4 := by cases r <;> rfl
  rw [hv]
  refine ⟨⟨bindReg (bindReg s2 (rn (n + 2)) (.bits w (if r then x % d else x / d)))
    (rn (n + 3)) (.bits w (if truth z then (if r then x else 0) else if r then x % d else x / d)), fun rc => ?_,
    hl ▸ eval_reg_bind _ _ _, (f3 _).trans (.bind _ _ (by omega)) (Nat.le_refl _), rfl⟩,
    by omega, by rw [hl, hn]; exact .reg _ (Nat.lt_succ_self _)⟩
  · let s3 := bindReg s2 (rn (n + 2)) (.bits w (if r then x % d else x / d))
    have h4 : ∀ {c : Operand} {v : BitVec w.bits}, Op n c → evalOperand st c = .bits w v →
        stepInstrBy rc s3 (.select (rn (n + 3)) (reg n) (.int w) c (reg (n + 2))) =
          .inr (bindReg s3 (rn (n + 3))
            (.bits w (if truth z then v else if r then x % d else x / d))) := fun {c v} oc hc => by
      rw [step_select rc s3 _ w (z2 _) (oc.mono (Nat.le_add_right n 3)) (.reg (n + 2) (by omega)),
        oc.eval (f3 _), hc, eval_reg_bind]
      split <;> rfl
    cases r
    · have h3 : stepInstrBy rc s2 (.udiv (rn (n + 2)) false w a (reg (n + 1))) =
          .inr s3 := by
        simp only [stepInstrBy, divOrRem, oa.eval f2, ha, e2, ↓reduceDIte, hd, Bool.false_eq_true,
          ite_false, Bool.false_and]
        rfl
      have h5 := h4 (.const w 0) rfl
      simp only [Bool.false_eq_true, ite_false, ite_true, lowerBin, execInstrsBy, h1, h2, h3] at h5 ⊢
      rw [h5]
      rfl
    · have h3 : stepInstrBy rc s2 (.urem (rn (n + 2)) w a (reg (n + 1))) =
          .inr s3 := by
        simp only [stepInstrBy, divOrRem, oa.eval f2, ha, e2, ↓reduceDIte, hd, Bool.false_eq_true,
          ite_false, Bool.false_and]
        rfl
      have h5 := h4 oa ha
      simp only [Bool.false_eq_true, ite_false, ite_true, lowerBin, execInstrsBy, h1, h2, h3] at h5 ⊢
      rw [h5]
      rfl

theorem lowerBin_ok (op : BinOp) (w : IntWidth) {a b : Operand} {n : Nat} {st : ExecState}
    {x y : BitVec w.bits} (oa : Op n a) (ob : Op n b) (ha : evalOperand st a = .bits w x)
    (hb : evalOperand st b = .bits w y) :
    ERuns n st (lowerBin op w a b n) (.bits w (op.eval x y)) := by
  have f1 : ∀ v, Frame n st (bindReg st (rn n) v) := fun v => .bind st v (Nat.le_refl _)
  cases op
  case add | sub | mul | and_ | or_ | xor =>
    refine ⟨⟨bindReg st (rn n) (.bits w _), fun rc => ?_, eval_reg_bind _ _ _, f1 _, rfl⟩,
      Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
    simp only [lowerBin, execInstrsBy, stepInstrBy, binResult, ha, hb, flagsOverflow, ↓reduceDIte,
      Bool.false_eq_true, ite_false]
    rfl
  case shl | lshr | ashr =>
    refine ⟨⟨bindReg (bindReg st (rn n) (.bits w (y % BitVec.ofNat w.bits w.bits))) (rn (n + 1))
      (.bits w _), fun rc => ?_, eval_reg_bind _ _ _,
      (f1 _).trans (.bind _ _ (Nat.le_succ _)) (Nat.le_refl _), rfl⟩,
      Nat.le_add_right _ _, .reg _ (Nat.lt_succ_self _)⟩
    simp only [lowerBin, execInstrsBy, step_amt rc st _ w hb]
    simp only [stepInstrBy, shiftResult, oa.eval (f1 _), ha, eval_reg_bind, ↓reduceDIte,
      amt_lt, ite_false, flagsOverflow, Bool.false_and, Bool.false_eq_true]
    simp only [BinOp.eval, ← amt_toNat]
    try rfl
  case udiv => exact lowerDiv_ok false w oa ob ha hb
  case urem => exact lowerDiv_ok true w oa ob ha hb

theorem lowerConv_ok (signed : Bool) (w w' : IntWidth) {a : Operand} {n : Nat} {st : ExecState}
    {x : BitVec w.bits} (oa : Op n a) (ha : evalOperand st a = .bits w x) :
    ERuns n st (lowerConv signed w w' a n)
      (.bits w' (if signed then x.signExtend w'.bits else x.setWidth w'.bits)) := by
  unfold lowerConv
  split
  · rename_i h; subst h
    exact ⟨⟨st, fun _ => rfl, by simp [ha], fun _ _ => rfl, rfl⟩, Nat.le_refl _, oa⟩
  · split
    · rename_i h
      refine ⟨⟨bindReg st (rn n) (.bits w' (x.setWidth w'.bits)), fun rc => ?_, ?_,
        .bind _ _ (Nat.le_refl _), rfl⟩, Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
      · simp only [execInstrsBy, stepInstrBy, ha, ↓reduceDIte, h, ite_true]
      · rw [eval_reg_bind, BitVec.signExtend_eq_setWidth_of_le _ h]; simp
    · rename_i h
      have h' : w.bits ≤ w'.bits := by omega
      split
      · refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _,
          .bind _ _ (Nat.le_refl _), rfl⟩, Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
        simp only [execInstrsBy, stepInstrBy, ha, ↓reduceDIte, h', ite_true]
      · refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _,
          .bind _ _ (Nat.le_refl _), rfl⟩, Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
        simp only [execInstrsBy, stepInstrBy, ha, ↓reduceDIte, h', ite_true]

theorem step_lshr (rc : RunCall) (st : ExecState) (d : RegName) {a : Operand} {x : BitVec 64}
    (k : Nat) (hk : k < 64) (ha : evalOperand st a = .bits .i64 x) :
    stepInstrBy rc st (.lshr d false .i64 a (.constInt .i64 (BitVec.ofNat 64 k))) =
      .inr (bindReg st d (.bits .i64 (x >>> k))) := by
  have h1 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have h2 : ¬ 64 ≤ (BitVec.ofNat 64 k).toNat := by omega
  simp only [stepInstrBy, shiftResult, ha, evalOperand, ↓reduceDIte]
  refine (ite_eq_right h2).trans ?_
  show Sum.inr (bindReg st d (.bits .i64 (x >>> (BitVec.ofNat 64 k).toNat))) = _
  rw [h1]

theorem step_arith (rc : RunCall) (st : ExecState) (d : RegName) {a b : Operand} {x y : BitVec 64}
    (ha : evalOperand st a = .bits .i64 x) (hb : evalOperand st b = .bits .i64 y) :
    stepInstrBy rc st (.add d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x + y))) ∧
    stepInstrBy rc st (.sub d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x - y))) ∧
    stepInstrBy rc st (.mul d .none .i64 a b) = .inr (bindReg st d (.bits .i64 (x * y))) ∧
    stepInstrBy rc st (.and_ d .i64 a b) = .inr (bindReg st d (.bits .i64 (x &&& y))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [stepInstrBy, binResult, ha, hb, flagsOverflow, ↓reduceDIte, Bool.false_eq_true,
      ite_false]
    rfl

theorem lowerPop_ok {a : Operand} {n : Nat} {st : ExecState} {x : BitVec 64} (oa : Op n a)
    (ha : evalOperand st a = .bits .i64 x) :
    ERuns n st (lowerPop a n) (.bits .i64 (BitVec.ofNat 64 (ones x))) := by
  rw [← Pop.swar_eq]
  let c (v : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 v)
  let bn' (s : ExecState) (i : Nat) (v : BitVec 64) := bindReg s (rn (n + i)) (.bits .i64 v)
  let x0 := x >>> 1; let x1 := x0 &&& 0x5555555555555555#64; let x2 := x - x1
  let x3 := x2 &&& 0x3333333333333333#64; let x4 := x2 >>> 2
  let x5 := x4 &&& 0x3333333333333333#64; let x6 := x3 + x5; let x7 := x6 >>> 4
  let x8 := x6 + x7; let x9 := x8 &&& 0x0f0f0f0f0f0f0f0f#64
  let x10 := x9 * 0x0101010101010101#64; let x11 := x10 >>> 56
  let s0 := bn' st 0 x0; let s1 := bn' s0 1 x1; let s2 := bn' s1 2 x2; let s3 := bn' s2 3 x3
  let s4 := bn' s3 4 x4; let s5 := bn' s4 5 x5; let s6 := bn' s5 6 x6; let s7 := bn' s6 7 x7
  let s8 := bn' s7 8 x8; let s9 := bn' s8 9 x9; let s10 := bn' s9 10 x10; let s11 := bn' s10 11 x11
  have fr : ∀ {s t : ExecState} (i : Nat) (v : BitVec 64), Frame n s t → Frame n s (bn' t i v) :=
    fun i v h => h.trans (.bind _ _ (Nat.le_add_right n i)) (Nat.le_refl _)
  have f0 : Frame n st s0 := fr 0 _ (fun _ _ => rfl)
  have f1 : Frame n st s1 := fr 1 _ f0
  have same : ∀ (s : ExecState) (i : Nat) (v : BitVec 64),
      evalOperand (bn' s i v) (reg (n + i)) = .bits .i64 v := fun s i v => eval_reg_bind _ _ _
  have other : ∀ (s : ExecState) (i j : Nat) (v : BitVec 64), i ≠ j →
      evalOperand (bn' s i v) (reg (n + j)) = evalOperand s (reg (n + j)) := fun s i j v h =>
    eval_reg_bind_ne _ _ (by omega)
  refine ⟨⟨s11, fun rc => ?_, same _ _ _, ?_, rfl⟩, Nat.le_add_right _ _, .reg _ (by
    show n + 11 < n + 12; omega)⟩
  · have h0 : stepInstrBy rc st _ = .inr s0 := step_lshr rc st (rn (n + 0)) 1 (by decide) ha
    have h1 : stepInstrBy rc s0 _ = .inr s1 :=
      (step_arith rc s0 (rn (n + 1)) (b := c 0x5555555555555555) (same _ _ _) rfl).2.2.2
    have h2 : stepInstrBy rc s1 _ = .inr s2 :=
      (step_arith rc s1 (rn (n + 2)) ((oa.eval f1).trans ha) (same _ _ _)).2.1
    have h3 : stepInstrBy rc s2 _ = .inr s3 :=
      (step_arith rc s2 (rn (n + 3)) (b := c 0x3333333333333333) (same _ _ _) rfl).2.2.2
    have h4 : stepInstrBy rc s3 _ = .inr s4 := step_lshr rc s3 (rn (n + 4)) 2 (by decide)
      ((other _ 3 2 _ (by decide)).trans (same _ _ _))
    have h5 : stepInstrBy rc s4 _ = .inr s5 :=
      (step_arith rc s4 (rn (n + 5)) (b := c 0x3333333333333333) (same _ _ _) rfl).2.2.2
    have h6 : stepInstrBy rc s5 _ = .inr s6 :=
      (step_arith rc s5 (rn (n + 6)) ((other _ 5 3 _ (by decide)).trans
        ((other _ 4 3 _ (by decide)).trans (same _ _ _))) (same _ _ _)).1
    have h7 : stepInstrBy rc s6 _ = .inr s7 := step_lshr rc s6 (rn (n + 7)) 4 (by decide)
      (same _ _ _)
    have h8 : stepInstrBy rc s7 _ = .inr s8 :=
      (step_arith rc s7 (rn (n + 8)) ((other _ 7 6 _ (by decide)).trans (same _ _ _))
        (same _ _ _)).1
    have h9 : stepInstrBy rc s8 _ = .inr s9 :=
      (step_arith rc s8 (rn (n + 9)) (b := c 0x0f0f0f0f0f0f0f0f) (same _ _ _) rfl).2.2.2
    have h10 : stepInstrBy rc s9 _ = .inr s10 :=
      (step_arith rc s9 (rn (n + 10)) (b := c 0x0101010101010101) (same _ _ _) rfl).2.2.1
    have h11 : stepInstrBy rc s10 _ = .inr s11 := step_lshr rc s10 (rn (n + 11)) 56 (by decide)
      (same _ _ _)
    simp only [lowerPop, execInstrsBy, c, Nat.add_zero] at *
    rw [h0]; simp only []
    rw [h1]; simp only []
    rw [h2]; simp only []
    rw [h3]; simp only []
    rw [h4]; simp only []
    rw [h5]; simp only []
    rw [h6]; simp only []
    rw [h7]; simp only []
    rw [h8]; simp only []
    rw [h9]; simp only []
    rw [h10]; simp only []
    rw [h11]
  · exact fr 11 _ (fr 10 _ (fr 9 _ (fr 8 _ (fr 7 _ (fr 6 _ (fr 5 _ (fr 4 _ (fr 3 _ (fr 2 _ f1)))))))))

/-! ## Expressions -/

/-- The operands of the variables exist below `n`. -/
def VBound (n : Nat) (vm : VMap) : Prop := ∀ v, OpT n v.1 (vm v)

/-- The operands hold the values of the environment. -/
def VRel (vm : VMap) (env : Env) (st : ExecState) : Prop :=
  ∀ v, evalOperand st (vm v) = v.1.toVal (env.get v)

theorem VBound.mono {n m : Nat} {vm : VMap} (h : VBound n vm) (hle : n ≤ m) : VBound m vm :=
  fun v => (h v).mono hle

theorem VRel.frame {n : Nat} {vm : VMap} {env : Env} {st st' : ExecState} (h : VRel vm env st)
    (hb : VBound n vm) (hf : Frame n st st') : VRel vm env st' :=
  fun v => ((hb v).eval hf).trans (h v)

/-- Code `c` followed by code `d`. -/
theorem ERuns.append {n : Nat} {st : ExecState} {c d e : ECode} {v u : LLVMVal}
    (hc : ERuns n st c v)
    (hd : ∀ st', Frame n st st' → evalOperand st' c.op = v → ERuns c.n st' d u)
    (hi : e.is = c.is ++ d.is) (ho : e.op = d.op) (hn : e.n = d.n) : ERuns n st e u := by
  obtain ⟨⟨s1, r1, e1, f1, m1⟩, l1, o1⟩ := hc
  obtain ⟨⟨s2, r2, e2, f2, m2⟩, l2, o2⟩ := hd s1 f1 e1
  refine ⟨⟨s2, fun rc => ?_, ho ▸ e2, f1.trans f2 l1, m2.trans m1⟩, hn ▸ Nat.le_trans l1 l2,
    ho ▸ hn ▸ o2⟩
  rw [hi, execInstrs_append rc _ _ _ _ (r1 rc), r2 rc]

theorem lowerE_ok {w : IntWidth} (e : Exp w) {vm : VMap} {env : Env} {n : Nat} {st : ExecState}
    (hb : VBound n vm) (hv : VRel vm env st) :
    ERuns n st (lowerExp vm e n) (.bits w (e.eval env)) := by
  induction e generalizing n st with
  | lit v => exact ⟨⟨st, fun _ => rfl, rfl, fun _ _ => rfl, rfl⟩, Nat.le_refl _, .const _ _⟩
  | var i => exact ⟨⟨st, fun _ => rfl, hv _, fun _ _ => rfl, rfl⟩, Nat.le_refl _, (hb _).op⟩
  | bin op a b iha ihb =>
    have ha := iha hb hv
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    refine (ihb (hb.mono ha.le) (hv.frame hb f1)).append (fun s2 f2 e2 => ?_) rfl rfl rfl
    have hle := (ihb (hb.mono ha.le) (hv.frame hb f1)).le
    exact lowerBin_ok op _ (ha.op.mono hle) (ihb (hb.mono ha.le) (hv.frame hb f1)).op
      ((ha.op.eval f2).trans e1) e2
  | cmp op a b iha ihb =>
    have ha := iha hb hv
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    refine (ihb (hb.mono ha.le) (hv.frame hb f1)).append (d := ⟨_, _, _⟩)
      (fun s2 f2 e2 => ?_) rfl rfl rfl
    refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _, .bind _ _ (Nat.le_refl _), rfl⟩,
      Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
    simp only [execInstrsBy, step_icmp rc s2 _ op _ ((ha.op.eval f2).trans e1) e2]
    rfl
  | sel c a b ihc iha ihb =>
    have hc := ihc hb hv
    refine hc.append (d := ⟨_, _, _⟩) (fun s0 f0 e0 => ?_) rfl rfl rfl
    have ha := iha (hb.mono hc.le) (hv.frame hb f0)
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    have hb' := ihb (hb.mono (Nat.le_trans hc.le ha.le))
      ((hv.frame hb f0).frame (hb.mono hc.le) f1)
    refine hb'.append (d := ⟨_, _, _⟩) (fun s2 f2 e2 => ?_) rfl rfl rfl
    refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _, .bind _ _ (Nat.le_refl _), rfl⟩,
      Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
    have hc2 := ((hc.op.eval f1).trans e0)
    have hc3 := ((hc.op.mono ha.le).eval f2).trans hc2
    simp only [execInstrsBy, step_select rc s2 _ _ hc3 (ha.op.mono hb'.le) hb'.op,
      (ha.op.eval f2).trans e1, e2]
    simp only [Exp.eval]
    split <;> rfl
  | conv signed w' a iha =>
    have ha := iha hb hv
    exact ha.append (fun s1 f1 e1 => lowerConv_ok signed _ w' ha.op e1) rfl rfl rfl
  | popcount a iha =>
    have ha := iha hb hv
    exact ha.append (fun s1 f1 e1 => lowerPop_ok ha.op e1) rfl rfl rfl

end LeanNative.Loop
