import LeanNative.Proofs.Par.LL.WorkerFn

/-!
# The code generator, one node of the parent at a time

Each lemma takes a successful run on a node and gives the run on the rest, with the instructions
that were added. The list of external names (`externs`) is not followed.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering

theorem extern_eq (st : LowerState) (s : String) : ∃ ex, st.needExtern s = { st with externs := ex } := by
  unfold LowerState.needExtern; split
  · exact ⟨st.externs, rfl⟩
  · exact ⟨_, rfl⟩

theorem emit_eq {st st1 : LowerState} {d : Option RegName} {ty : LLVMType} {sym : String} {args : List (LLVMType × Operand)} {i : LLVMInstr}
    (h : emitRtCall st d ty sym args = some (i, st1)) : i = .call d ty sym args ∧ ∃ ex, st1 = { st with externs := ex } := by
  unfold emitRtCall at h
  split at h
  · cases h; exact ⟨rfl, extern_eq _ _⟩
  · cases h

def allocI (r : RegName) (n : Nat) : LLVMInstr :=
  .call (some r) (.ptr 0) "lean_native_rt_alloc_ctor" [(.int .i32, .constInt .i32 0), (.int .i32, .constInt .i32 0), (.int .i32, .constInt .i32 (BitVec.ofNat 32 n))]
def setI (r : RegName) (n : Nat) (o : Operand) : LLVMInstr :=
  .call none .void "lean_native_rt_ctor_set_uint64" [(.ptr 0, .reg r), (.int .i32, .constInt .i32 (BitVec.ofNat 32 n)), (.int .i64, o)]
def decI (r : RegName) : LLVMInstr := .call none .void "lean_native_rt_dec" [(.ptr 0, .reg r)]

variable {ty : LLVMType} {F : Nat} {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {st s : LowerState}

theorem peel_dec {x : VarId} {r : RegName} {k : Code} (hx : st.lookupVar? x = some (.obj, .reg r))
    (h : lowerCodeCFG ty F lbl phis acc st (.rcDec x 1 k) = some s) :
    ∃ F' ex, lowerCodeCFG ty F' lbl phis (acc ++ [decI r]) { st with externs := ex } k = some s := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp only [lowerCodeCFG, hx, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, st1⟩, h1, h2⟩ := h
    obtain ⟨rfl, ex, rfl⟩ := emit_eq h1
    exact ⟨F, ex, h2⟩

theorem peel_call {x : VarId} {t : ScalarTy} {g : String} {args : List VarId} {ps : List (LLVMType × Operand)} {k : Code}
    (ha : args.mapM (fun v => (st.lookupVar? v).map fun p => (llvmTypeOfLNIR p.1, p.2)) = some ps)
    (h : lowerCodeCFG ty F lbl phis acc st (.call x (.scalar t) g args k) = some s) :
    ∃ F' ex, lowerCodeCFG ty F' lbl phis (acc ++ [.call (some (varReg x st.nextTmp)) (.int (intWidthOfScalar t)) g ps])
      ({ st with externs := ex, nextTmp := st.nextTmp + 1 }.bindVar x (.scalar t) (.reg (varReg x st.nextTmp))) k = some s := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    have hm : (args.mapM fun v => do
        let (vTy, op) ← st.lookupVar? v
        some (llvmTypeOfLNIR vTy, op)) = some ps := by
      rw [← ha]; congr 1; funext v; cases st.lookupVar? v <;> rfl
    simp only [lowerCodeCFG] at h
    rw [hm] at h
    have hu : ((LNIRType.scalar t == LNIRType.unit) = false) := by rfl
    simp only [hu, Option.bind_eq_bind, Option.bind_some, Bool.false_and, Bool.false_eq_true, ite_false] at h
    split at h
    · obtain ⟨⟨i, st1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, ex, rfl⟩ := emit_eq h1
      exact ⟨F, ex, h2⟩
    · split at h
      · split at h
        · exact ⟨F, st.externs, h⟩
        · cases h
      · split at h
        · split at h
          · obtain ⟨ex, he⟩ := extern_eq { st with nextTmp := st.nextTmp + 1 } g
            simp only [LowerState.freshVarReg] at h
            rw [he] at h
            exact ⟨F, ex, h⟩
          · cases h
        · cases h

theorem rt_alloc (st : LowerState) (r : RegName) (n : BitVec 32) :
    emitRtCall st (some r) (.ptr 0) "lean_native_rt_alloc_ctor"
      [(.int .i32, .constInt .i32 0#32), (.int .i32, .constInt .i32 0#32), (.int .i32, .constInt .i32 n)] =
    some (.call (some r) (.ptr 0) "lean_native_rt_alloc_ctor"
      [(.int .i32, .constInt .i32 0#32), (.int .i32, .constInt .i32 0#32), (.int .i32, .constInt .i32 n)],
      st.needExtern "lean_native_rt_alloc_ctor") := rfl

theorem rt_set (st : LowerState) (r : RegName) (n : BitVec 32) (o : Operand) :
    emitRtCall st none .void "lean_native_rt_ctor_set_uint64" [(.ptr 0, .reg r), (.int .i32, .constInt .i32 n), (.int .i64, o)] =
    some (.call none .void "lean_native_rt_ctor_set_uint64" [(.ptr 0, .reg r), (.int .i32, .constInt .i32 n), (.int .i64, o)],
      st.needExtern "lean_native_rt_ctor_set_uint64") := rfl

/-- An object without pointer fields and with two or three words. -/
theorem peel_alloc {x : VarId} {scs : List (VarId × Operand)} {k : Code}
    (hs : scs.length = 2 ∨ scs.length = 3) (hl : ∀ p ∈ scs, st.lookupVar? p.1 = some (i64, p.2))
    (h : lowerCodeCFG ty F lbl phis acc st (.alloc x 0 [] (scs.map fun p => (p.1, .i64)) k) = some s) :
    ∃ F' ex, lowerCodeCFG ty F' lbl phis (acc ++ allocI (varReg x st.nextTmp) (8 * scs.length) ::
        scs.zipIdx.map fun p => setI (varReg x st.nextTmp) (8 * p.2) p.1.2)
      ({ st with externs := ex, nextTmp := st.nextTmp + 1 }.bindVar x .obj (.reg (varReg x st.nextTmp))) k = some s := by
  have hl' : ∀ p ∈ scs, LowerState.lookupVar? { st with nextTmp := st.nextTmp + 1 } p.1 = some (i64, p.2) := hl
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    match scs, hs with
    | [(a, oa), (b, ob)], _ =>
      have la := hl' (a, oa) (by simp)
      have lb := hl' (b, ob) (by simp)
      simp [lowerCodeCFG, LowerState.freshVarReg, emitCtorInitSeq, la, lb, ctorSetScalarShim?, ScalarTy.byteSize, rt_alloc, rt_set] at h
      obtain ⟨e1, h1⟩ := extern_eq { st with nextTmp := st.nextTmp + 1 } "lean_native_rt_alloc_ctor"
      rw [h1] at h
      obtain ⟨e2, h2⟩ := extern_eq { st with externs := e1, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h2] at h
      obtain ⟨e3, h3⟩ := extern_eq { st with externs := e2, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h3] at h
      exact ⟨F, e3, h⟩
    | [(a, oa), (b, ob), (c, oc)], _ =>
      have la := hl' (a, oa) (by simp)
      have lb := hl' (b, ob) (by simp)
      have lc := hl' (c, oc) (by simp)
      simp [lowerCodeCFG, LowerState.freshVarReg, emitCtorInitSeq, la, lb, lc, ctorSetScalarShim?, ScalarTy.byteSize, rt_alloc, rt_set] at h
      obtain ⟨e1, h1⟩ := extern_eq { st with nextTmp := st.nextTmp + 1 } "lean_native_rt_alloc_ctor"
      rw [h1] at h
      obtain ⟨e2, h2⟩ := extern_eq { st with externs := e1, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h2] at h
      obtain ⟨e3, h3⟩ := extern_eq { st with externs := e2, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h3] at h
      obtain ⟨e4, h4⟩ := extern_eq { st with externs := e3, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h4] at h
      exact ⟨F, e4, h⟩

theorem peel_get {x a : VarId} {r : RegName} {n : Nat} {k : Code} (hx : st.lookupVar? a = some (.obj, .reg r)) (hn : n < 2 ^ 31)
    (h : lowerCodeCFG ty F lbl phis acc st (.letOp x i64 (.projScalar n .i64) [a] k) = some s) :
    ∃ F' ex, lowerCodeCFG ty F' lbl phis (acc ++ [getAt (varReg x st.nextTmp) r n])
      ({ st with externs := ex, nextTmp := st.nextTmp + 1 }.bindVar x i64 (.reg (varReg x st.nextTmp))) k = some s := by
  rw [cfg_letOp (get_op hx hn), got] at h
  obtain ⟨ex, he⟩ := extern_eq { st with nextTmp := st.nextTmp + 1 } getSym
  rw [he] at h
  exact ⟨_, ex, h⟩

theorem peel_add {x a b : VarId} {oa ob : Operand} {k : Code} (ha : st.lookupVar? a = some (i64, oa)) (hb : st.lookupVar? b = some (i64, ob))
    (h : lowerCodeCFG ty F lbl phis acc st (.letOp x i64 (.add .i64) [a, b] k) = some s) :
    ∃ F', lowerCodeCFG ty F' lbl phis (acc ++ [.add (varReg x st.nextTmp) .none .i64 oa ob])
      ({ st with nextTmp := st.nextTmp + 1 }.bindVar x i64 (.reg (varReg x st.nextTmp))) k = some s := by
  have : lowerPrimOp st x i64 (.add .i64) [a, b] = some ([.add (varReg x st.nextTmp) .none .i64 oa ob],
      { st with nextTmp := st.nextTmp + 1 }.bindVar x i64 (.reg (varReg x st.nextTmp))) := by
    simp [lowerPrimOp, ha, hb, LowerState.freshVarReg, intWidthOfScalar]
  rw [cfg_letOp this] at h
  exact ⟨_, h⟩

theorem peel_ret {x : VarId} {o : Operand} (hx : st.lookupVar? x = some (i64, o))
    (h : lowerCodeCFG (.int .i64) F lbl phis acc st (.ret x) = some s) :
    s = st.addBlock { label := lbl, phis := phis, body := acc, term := .ret (some (.int .i64, o)) } := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp [lowerCodeCFG, hx, llvmTypeOfLNIR, intWidthOfScalar] at h
    exact h.symm

/-- The state after the block that ends with a choice. -/
def forked (st : LowerState) (B : LLVMBlock) : LowerState :=
  { st with nextTmp := st.nextTmp + 1, nextBlk := st.nextBlk + 2, blocks := st.blocks ++ [B] }

/-- The variables of `st` in a later state. -/
def scope (s5 st : LowerState) : LowerState := { s5 with varTys := st.varTys, varOps := st.varOps, activeJps := st.activeJps }

/-- Choose by a status: 0 goes to `A`. -/
theorem peel_cases {x : VarId} {o : Operand} {A D : Code} (hx : st.lookupVar? x = some (.scalar .i32, o))
    (h : lowerCodeCFG ty F lbl phis acc st (.cases x [.litAlt (.word .i32 0) A] (some D)) = some s) :
    ∃ F1 F2 s5, lowerCodeCFG ty F1 (blkLabel st.nextBlk) [] [] (forked st
        { label := lbl, phis := phis, body := acc ++ [.icmp (tmpReg st.nextTmp) .eq (.int .i32) o (.constInt .i32 0)],
          term := .condBr (.reg (tmpReg st.nextTmp)) (blkLabel st.nextBlk) (blkLabel (st.nextBlk + 1)) }) A = some s5 ∧
      lowerCodeCFG ty F2 (blkLabel (st.nextBlk + 1)) [] [] (scope s5 st) D = some s := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ G =>
    simp only [lowerCodeCFG, hx, Option.bind_eq_bind, Option.bind_some] at h
    have e : constWordOp .i32 0 = .constInt .i32 0 := rfl
    match G with
    | 0 => simp [lowerCodeCFG.emitScalarAlts] at h
    | 1 =>
      simp only [lowerCodeCFG.emitScalarAlts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, ⟨⟩⟩ := h
    | F + 2 =>
      simp only [lowerCodeCFG.emitScalarAlts, beq_self_eq_true, ite_true, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, LowerState.freshTmp, LowerState.freshBlk, LowerState.addBlock, e] at h
      obtain ⟨s5, h1, h2⟩ := h
      exact ⟨_, _, s5, h1, h2⟩

/-- The guard of the parent. -/
theorem peel_guard {x y : VarId} {ox oy : Operand} {A D : Code} (hx : st.lookupVar? x = some (i64, ox)) (hy : st.lookupVar? y = some (i64, oy))
    (h : lowerCodeCFG ty F lbl phis acc st (.guard (.wordUlt .i64 x y) A D) = some s) :
    ∃ F1 F2 s5, lowerCodeCFG ty F1 (blkLabel st.nextBlk) [] [] (forked st
        { label := lbl, phis := phis, body := acc ++ [.icmp (tmpReg st.nextTmp) .ult (.int .i64) ox oy],
          term := .condBr (.reg (tmpReg st.nextTmp)) (blkLabel st.nextBlk) (blkLabel (st.nextBlk + 1)) }) A = some s5 ∧
      lowerCodeCFG ty F2 (blkLabel (st.nextBlk + 1)) [] [] (scope s5 st) D = some s := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp [lowerCodeCFG, lowerGuardCond, hx, hy, LowerState.freshTmp, LowerState.freshBlk, LowerState.addBlock,
      intWidthOfScalar, Option.bind_eq_some_iff] at h
    obtain ⟨s5, h1, h2⟩ := h
    exact ⟨_, _, s5, h1, h2⟩

/-! ## The one pending join point -/

/-- The join point of a chunk. -/
def pend (st : LowerState) (k x : Nat) (body : Code) (inc : List (BlockLabel × List Operand)) (el : Bool) : JPInfo :=
  { uid := k, origId := k, params := [{ id := x, ty := i64 }], body, capVars := st.varTys, capOps := st.varOps,
    capActiveJps := (k, k) :: st.activeJps.filter (·.1 != k), incoming := inc, backedge := [], elaborated := el }

/-- The state with that join point added. -/
def withJp (st : LowerState) (k x : Nat) (body : Code) : LowerState :=
  { st with activeJps := (k, k) :: st.activeJps.filter (·.1 != k), allJps := st.allJps ++ [pend st k x body [] false], nextJpUid := k + 1, armCountdown := false }

theorem peel_jp {k x : Nat} {body c : Code} (hu : st.nextJpUid = k) (ha : st.armCountdown = false)
    (h : lowerCodeCFG ty F lbl phis acc st (.jp k [{ id := x, ty := i64 }] body c) = some s) :
    ∃ F', lowerCodeCFG ty F' lbl phis acc (withJp st k x body) c = some s := by
  subst hu
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp [lowerCodeCFG, LowerState.registerJP, hasNoDupNat, ha] at h
    exact ⟨F, h⟩

theorem peel_jmp {k x y : Nat} {o : Operand} {act : List (JoinPointId × Nat)} {old : List JPInfo} {J : JPInfo}
    (ha : st.activeJps = (k, k) :: act) (hj : st.allJps = old ++ [J]) (ho : ∀ I ∈ old, I.uid < k)
    (hu : J.uid = k) (hp : J.params = [{ id := x, ty := i64 }]) (hd : st.countdownUid = none) (hy : st.lookupVar? y = some (i64, o))
    (h : lowerCodeCFG ty F lbl phis acc st (.jmp k [y]) = some s) :
    s = { st with allJps := old ++ [{ J with incoming := J.incoming ++ [(lbl, [o])] }],
                  blocks := st.blocks ++ [{ label := lbl, phis := phis, body := acc, term := .br (jpLabel k) }] } := by
  have hf : old.find? (fun I => I.uid == k) = none := by
    rw [List.find?_eq_none]; intro I hI; have := ho I hI; simp; omega
  have hm : ∀ g : JPInfo → JPInfo, old.map (fun I => if I.uid = k then g I else I) = old := by
    intro g
    conv => rhs; rw [← List.map_id old]
    refine List.map_congr_left fun I hI => ?_
    rw [ite_eq_right (Nat.ne_of_lt (ho I hI))]; rfl
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp [lowerCodeCFG, LowerState.recordJump, ha, hj, hu, hp, hd, hf, hm, hy, llvmTypeOfLNIR, LowerState.addBlock] at h
    rw [← h]
    simp [ha, hu, hp, hd]

end ThreadRules.LL
