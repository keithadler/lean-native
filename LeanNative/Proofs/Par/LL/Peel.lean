import LeanNative.Proofs.Par.LL.WorkerFn

/-!
# The code generator, one node of the parent at a time

Each lemma takes a successful run on a node and gives the run on the rest, with the instructions
that were added. The list of external names (`externs`) is not followed.
-/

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

theorem look_ne {st : LowerState} {x y : VarId} {t : LNIRType} {o : Operand} (h : y ≠ x) :
    (st.bindVar x t o).lookupVar? y = st.lookupVar? y := by rw [lookupVar_bindVar, ite_eq_right h]
theorem look_eq {st : LowerState} {x : VarId} {t : LNIRType} {o : Operand} :
    (st.bindVar x t o).lookupVar? x = some (t, o) := by rw [lookupVar_bindVar, ite_eq_left rfl]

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
    simp only [lowerCodeCFG, hx, Option.bind_eq_bind, Option.bind_some] at h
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

/-- An object without pointer fields and with two, three or four words. -/
theorem peel_alloc {x : VarId} {scs : List (VarId × Operand)} {k : Code}
    (hs : scs.length = 2 ∨ scs.length = 3 ∨ scs.length = 4) (hl : ∀ p ∈ scs, st.lookupVar? p.1 = some (i64, p.2))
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
    | [(a, oa), (b, ob), (c, oc), (d, od)], _ =>
      have la := hl' (a, oa) (by simp)
      have lb := hl' (b, ob) (by simp)
      have lc := hl' (c, oc) (by simp)
      have ld := hl' (d, od) (by simp)
      simp [lowerCodeCFG, LowerState.freshVarReg, emitCtorInitSeq, la, lb, lc, ld, ctorSetScalarShim?, ScalarTy.byteSize, rt_alloc, rt_set] at h
      obtain ⟨e1, h1⟩ := extern_eq { st with nextTmp := st.nextTmp + 1 } "lean_native_rt_alloc_ctor"
      rw [h1] at h
      obtain ⟨e2, h2⟩ := extern_eq { st with externs := e1, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h2] at h
      obtain ⟨e3, h3⟩ := extern_eq { st with externs := e2, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h3] at h
      obtain ⟨e4, h4⟩ := extern_eq { st with externs := e3, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h4] at h
      obtain ⟨e5, h5⟩ := extern_eq { st with externs := e4, nextTmp := st.nextTmp + 1 } "lean_native_rt_ctor_set_uint64"
      rw [h5] at h
      exact ⟨F, e5, h⟩

theorem peel_get {x a : VarId} {r : RegName} {n : Nat} {k : Code} (hx : st.lookupVar? a = some (.obj, .reg r)) (hn : n < 2 ^ 31)
    (h : lowerCodeCFG ty F lbl phis acc st (.letOp x i64 (.projScalar n .i64) [a] k) = some s) :
    ∃ F' ex, lowerCodeCFG ty F' lbl phis (acc ++ [getAt (varReg x st.nextTmp) r n])
      ({ st with externs := ex, nextTmp := st.nextTmp + 1 }.bindVar x i64 (.reg (varReg x st.nextTmp))) k = some s := by
  rw [cfg_letOp (get_op hx hn), got] at h
  obtain ⟨ex, he⟩ := extern_eq { st with nextTmp := st.nextTmp + 1 } getSym
  rw [he] at h
  exact ⟨_, ex, h⟩

theorem peel_ret {x : VarId} {t : ScalarTy} {o : Operand} (hx : st.lookupVar? x = some (.scalar t, o))
    (h : lowerCodeCFG (.int (intWidthOfScalar t)) F lbl phis acc st (.ret x) = some s) :
    s = st.addBlock { label := lbl, phis := phis, body := acc, term := .ret (some (.int (intWidthOfScalar t), o)) } := by
  cases F with
  | zero => simp [lowerCodeCFG] at h
  | succ F =>
    simp [lowerCodeCFG, hx, llvmTypeOfLNIR] at h
    exact h.symm

/-- Only registers, variables and external names differ. -/
structure Off (st st' : LowerState) : Prop where
  jps : st'.allJps = st.allJps
  blocks : st'.blocks = st.blocks
  blk : st'.nextBlk = st.nextBlk
  uid : st'.nextJpUid = st.nextJpUid
  arm : st'.armCountdown = st.armCountdown
  watch : st'.countdownUid = st.countdownUid
  fast : st'.fastArmUid = st.fastArmUid

theorem Grow.off {st st1 : LowerState} {c : Nat} (g : Grow st st1 c) : Off st st1 := by
  rw [g.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Registers from before are the same, and so are the memory and the symbols. -/
structure Keep (nt nj : Nat) (σ σ' : ExecState) : Prop where
  regs : ∀ r, RegBelowJ nt nj r → lookupReg σ' r = lookupReg σ r
  mem : σ'.mem = σ.mem
  globals : σ'.globals = σ.globals

theorem Same.keep {st : LowerState} {σ σ' : ExecState} (h : Same st σ σ') : Keep st.nextTmp st.nextJpUid σ σ' :=
  ⟨h.regs, h.mem, h.globals⟩

/-! ## The join of one chunk -/

/-- The code that joins the result of a chunk to the total: instructions, the new total, the next free register. -/
structure Link where
  ins : List LLVMInstr
  o : Operand
  t : Nat

/-- What a link computes, from n, the number of chunks, the total before (`o`) and the result of the chunk. -/
structure LinkOk (p : Plan) (W : Nat) (nO wO : Operand) (k t : Nat) (o : Operand) (L : Link) : Prop where
  le : t ≤ L.t
  old : OpOldJ L.t (k + 1) L.o
  calls : ∀ i ∈ low L.ins, isCall i = false
  run : ∀ rc σ (n w s r : UInt64), evalOperand σ nO = .bits .i64 n.toBitVec → evalOperand σ wO = .bits .i64 w.toBitVec →
    evalOperand σ o = .bits .i64 s.toBitVec → evalOperand σ (.reg (jpPhiReg k (V k 4))) = .bits .i64 r.toBitVec →
    ∃ σ', execInstrsBy rc σ (low L.ins) = .inr σ' ∧
      evalOperand σ' L.o = .bits .i64 ((p.join (chunkLenExp W k)).eval [.u64 n, .u64 w] r s).toBitVec ∧ Keep t (k + 1) σ σ'

theorem peel_join {p : Plan} {W k x : Nat} {nO wO o : Operand} {rest : VarId → Code}
    (hw : (p.join (chunkLenExp W k)).wf [.u64, .u64] true true = true) (hf : (p.join (chunkLenExp W k)).fresh ≤ 247)
    (h0 : Look st i64 0 nO) (h1 : Look st i64 1 wO) (hx : Look st i64 x o) (hlt : x < 256 * (k + 1))
    (hr : Look st i64 (V k 4) (.reg (jpPhiReg k (V k 4)))) (hk : st.nextJpUid = k + 1)
    (h : lowerCodeCFG ty F lbl phis acc st ((p.join (chunkLenExp W k)).code (V k 4) x (V k 9) fun s _ => rest s) = some s) :
    ∃ F' L st1, ∃ y : Nat, lowerCodeCFG ty F' lbl phis (acc ++ L.ins) st1 (rest y) = some s ∧ L.t = st1.nextTmp ∧ Off st st1 ∧
      y < 256 * (k + 2) ∧ (y < 2 ∨ y = x ∨ 256 ≤ y) ∧ Look st1 i64 y L.o ∧ (∀ z : Nat, z < V k 9 → st1.lookupVar? z = st.lookupVar? z) ∧
      (∀ z : Nat, 256 * (k + 2) ≤ z → st1.lookupVar? z = st.lookupVar? z) ∧ LinkOk p W nO wO k st.nextTmp o L := by
  have hV : ∀ a, V k a = 256 * (k + 1) + a := fun _ => rfl
  have v : Vars [LeanNative.Replace.Ty.u64, .u64].length (V k 4) x st (V k 9) :=
    ⟨fun p hp => by
      have : p = 0 ∨ p = 1 := by have : p < 2 := hp; omega
      rcases this with rfl | rfl
      · exact ⟨_, h0⟩
      · exact ⟨_, h1⟩, ⟨_, hr⟩, ⟨_, hx⟩,
      by show 2 ≤ V k 9; rw [hV]; omega, by show V k 4 < V k 9; rw [hV, hV]; omega, by show x < V k 9; rw [hV]; omega⟩
  obtain ⟨ins, st1, y, oy, c1, g1, a1, y1, l1, n1, r1⟩ := exp_code (by simp) _ hw (by simp) v
  rw [c1] at h
  refine ⟨_, ⟨ins, oy, st1.nextTmp⟩, st1, y, h, rfl, g1.off, by rw [hV] at y1; omega, ?_, l1, g1.vars, fun z hz => a1.1 z (by rw [hV]; omega), g1.tmp,
    by rw [← hk, ← g1.uid]; exact l1.old, n1, fun rc σ n w s r e0 e1 es er => ?_⟩
  · rcases a1.2 with h | h | h | h
    · right; right; rw [hV] at h; omega
    · right; right; rw [h, hV]; omega
    · exact .inr (.inl h)
    · exact .inl h
  have one : ∀ {x : Nat} {o : Operand} {v : UInt64}, Look st i64 x o → evalOperand σ o = .bits .i64 v.toBitVec → Is st σ x v := by
    intro x o v l e o' l'
    have := l'.look
    rw [l.look] at this
    cases this
    exact e
  obtain ⟨σ', e, w1, q⟩ := r1 rc σ [.u64 n, .u64 w] (fun p => if p = 0 then n else w) r s
    ⟨fun p hp => by
      have : p = 0 ∨ p = 1 := by have : p < 2 := hp; omega
      rcases this with rfl | rfl
      · exact one h0 e0
      · exact one h1 e1, one hr er, one hx es⟩
    ⟨fun p hp => by
      match p, hp with
      | 0, _ => rfl
      | 1, _ => rfl, fun p hp => by
      match p, hp with
      | 0, h => cases h
      | 1, h => cases h⟩ (LeanNative.Replace.Exp.runs_scalar (by simp) _ hw)
  have q := q.keep
  rw [hk] at q
  exact ⟨σ', e, w1, q⟩

/-! ## The result -/

/-- The width of the result. -/
def scal (p : Plan) : ScalarTy := match p.ret with | .scalar s => s | _ => .i64

theorem scal_ret (p : Plan) : p.ret = .scalar (scal p) := by
  rcases ret_cases p with h | h | h <;> simp only [scal, h]

/-- The LLVM value of the result, for a last total. -/
def outV (p : Plan) (s : UInt64) : LLVMVal :=
  .bits (intWidthOfScalar (scal p)) ((p.finish.eval [] 0 s).toBitVec.truncate (intWidthOfScalar (scal p)).bits)

/-- The code of the result: instructions and the operand that is returned. -/
structure Last where
  ins : List LLVMInstr
  o : Operand

structure LastOk (p : Plan) (o : Operand) (E : Last) : Prop where
  calls : ∀ i ∈ E.ins, isCall i = false
  run : ∀ rc σ (s : UInt64), evalOperand σ o = .bits .i64 s.toBitVec →
    ∃ σ', execInstrsBy rc σ E.ins = .inr σ' ∧ evalTypedOperand σ' (.int (intWidthOfScalar (scal p))) E.o = outV p s ∧ σ'.mem = σ.mem

theorem peel_last {p : Plan} {x c iv : Nat} {o : Operand} (hw : p.finish.wf [] false true = true) (hx : Look st i64 x o)
    (hc : x < c ∨ c + p.finish.fresh ≤ x)
    (h : lowerCodeCFG (.int (intWidthOfScalar (scal p))) F lbl phis acc st (p.finish.code iv x c p.fin) = some s) :
    ∃ E st1, s = st1.addBlock { label := lbl, phis, body := acc ++ E.ins, term := .ret (some (.int (intWidthOfScalar (scal p)), E.o)) } ∧
      Off st st1 ∧ st.nextTmp ≤ st1.nextTmp ∧ LastOk p o E := by
  obtain ⟨ins, st1, y, oy, c1, g1, -, -, l1, n1, r1⟩ := acc_code iv p.finish hw hx hc
  rw [c1] at h
  have run0 := fun rc σ s e => r1 rc σ [] 0 s e
  have narrow : ∀ t : ScalarTy, (t = .i32 ∨ t = .i8) → p.ret = .scalar t → scal p = t →
      ∃ E st1, s = st1.addBlock { label := lbl, phis, body := acc ++ E.ins, term := .ret (some (.int (intWidthOfScalar (scal p)), E.o)) } ∧
      Off st st1 ∧ st.nextTmp ≤ st1.nextTmp ∧ LastOk p o E := by
    intro t ht hr hs
    rw [hs] at h ⊢
    have e : lowerPrimOp st1 (c + p.finish.fresh) (.scalar t) (.trunc .i64 t) [y] =
        some ([.trunc (varReg (c + p.finish.fresh) st1.nextTmp) .i64 oy (intWidthOfScalar t)],
          { st1 with nextTmp := st1.nextTmp + 1 }.bindVar (c + p.finish.fresh) (.scalar t) (.reg (varReg (c + p.finish.fresh) st1.nextTmp))) := by
      rcases ht with rfl | rfl <;>
        simp +decide [lowerPrimOp, l1.look, LowerState.freshVarReg, intWidthOfScalar]
    have hc : p.fin y (c + p.finish.fresh) =
        .letOp (c + p.finish.fresh) (.scalar t) (.trunc .i64 t) [y] (.ret (c + p.finish.fresh)) := by
      rcases ht with rfl | rfl <;> simp only [Plan.fin, hr]
    rw [hc, cfg_letOp e] at h
    replace h := peel_ret look_eq h
    refine ⟨⟨ins ++ [_], _⟩, _, by rw [h, List.append_assoc], ?_, Nat.le_succ_of_le g1.tmp,
      noCall_append n1 (by simp [isCall]), fun rc σ s hs' => ?_⟩
    · have O := g1.off; exact ⟨O.jps, O.blocks, O.blk, O.uid, O.arm, O.watch, O.fast⟩
    · obtain ⟨σ1, e1, w1, q1⟩ := run0 rc σ s hs'
      refine ⟨bindReg σ1 (varReg (c + p.finish.fresh) st1.nextTmp) (outV p s), exec_append e1 ?_, ?_, q1.mem⟩
      · unfold outV
        rw [hs]
        rcases ht with rfl | rfl <;> simp [execInstrsBy, stepInstrBy, w1, intWidthOfScalar, IntWidth.bits]
      · exact eval_bind ..
  rcases ret_cases p with hr | hr | hr
  · have hs : scal p = .i64 := by simp only [scal, hr]
    rw [hs] at h ⊢
    simp only [Plan.fin, hr] at h
    replace h := peel_ret l1.look h
    refine ⟨⟨ins, oy⟩, st1, h, g1.off, g1.tmp, n1, fun rc σ s hs' => ?_⟩
    obtain ⟨σ1, e1, w1, q1⟩ := run0 rc σ s hs'
    refine ⟨σ1, e1, (evalTypedOperand_of_opOldJ σ1 _ l1.old).trans (w1.trans ?_), q1.mem⟩
    unfold outV
    rw [hs]
    exact congrArg (LLVMVal.bits .i64) (BitVec.setWidth_eq _).symm
  · exact narrow _ (.inl rfl) hr (by simp only [scal, hr])
  · exact narrow _ (.inr rfl) hr (by simp only [scal, hr])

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
      simp only [lowerCodeCFG.emitScalarAlts, Option.bind_eq_bind] at h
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
