import LeanNative.Roadmap.Loop.LowerProof

/-! # Lanes: vector expressions and statements are translated correctly -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Vector values of the interpreter -/

/-- The machine value of a list of words. -/
def vv (w : IntWidth) (l : List (BitVec w.bits)) : LLVMVal := .ofList (l.map (.bits w))

theorem toVal_vec {k : Nat} {w : IntWidth} (v : Vector (BitVec w.bits) k) :
    (Ty.vec k w).toVal v = vv w v.toList := rfl

theorem toList_ofList (l : List LLVMVal) : (LLVMVal.ofList l).toList? = some l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [LLVMVal.ofList, LLVMVal.toList?, ih]

theorem agg_ofList (l : List LLVMVal) : LLVMVal.agg l = .ofList l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [LLVMVal.agg, List.foldr_cons, LLVMVal.ofList] at ih ⊢
    rw [ih]

theorem vv_notPoison {w : IntWidth} (l : List (BitVec w.bits)) : isPoison (vv w l) = false := by
  cases l <;> rfl

theorem vv_lanes {w : IntWidth} (l : List (BitVec w.bits)) : vecPoison (vv w l) = false := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [vv, List.map_cons, LLVMVal.ofList, vecPoison, Bool.false_or] at ih ⊢
    exact ih

theorem eval_const_lanes (st : ExecState) (w : IntWidth) (v : BitVec w.bits) (k : Nat) :
    evalOperand st (constLanes w v k) = vv w (List.replicate k v) := by
  rw [eval_lanes, vv, List.map_replicate]

theorem seqOpt_some (l : List LLVMVal) : seqOpt (l.map some) = some l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.map_cons, seqOpt, ih, Option.map_some]

/-! ## Single instructions -/

variable {n nl : Nat} {st : ExecState}

theorem idx_toNat {i : Nat} (hi : i < nl) (hl : nl < 2 ^ 32) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem step_lane (rc : RunCall) (d : Nat) {w : IntWidth} {v : Operand} {l : List (BitVec w.bits)}
    (hl : l.length = nl) (hn : nl < 2 ^ 32) (ov : OpT n (.vec nl w) v)
    (hv : evalOperand st v = vv w l) {i : Nat} (hi : i < nl) :
    stepInstrBy rc st (lane w d nl v i) = .inr (bindReg st (rn d) (.bits w (l[i]'(hl ▸ hi)))) := by
  obtain ⟨c, hc, h1⟩ : ∃ c : BitVec IntWidth.i64.bits, c = BitVec.ofNat 64 i ∧ c.toNat = i :=
    ⟨_, rfl, idx_toNat hi hn⟩
  have h2 : evalTypedOperand st (.vec nl (.int w)) v = vv w l := (ov.typed st).trans hv
  unfold lane
  rw [← hc]
  simp only [stepInstrBy, eval_const, ↓reduceDIte, h2, vv_notPoison, Bool.false_eq_true, ite_false]
  rw [h1, ite_eq_right (by omega), vv, toList_ofList]
  simp [List.getD_eq_getElem?_getD, hl, hi]

theorem step_insert (rc : RunCall) (d : Nat) {w : IntWidth} {v e : Operand}
    {l : List (BitVec w.bits)} {x : BitVec w.bits} (hn : nl < 2 ^ 32) (ov : OpT n (.vec nl w) v)
    (hv : evalOperand st v = vv w l) (oe : Op n e) (he : evalOperand st e = .bits w x) {i : Nat}
    (hi : i < nl) :
    stepInstrBy rc st (.insertelement (rn d) nl (.int w) v e .i64
      (.constInt .i64 (BitVec.ofNat 64 i))) = .inr (bindReg st (rn d) (vv w (l.set i x))) := by
  obtain ⟨c, hc, h1⟩ : ∃ c : BitVec IntWidth.i64.bits, c = BitVec.ofNat 64 i ∧ c.toNat = i :=
    ⟨_, rfl, idx_toNat hi hn⟩
  have h2 : evalTypedOperand st (.vec nl (.int w)) v = vv w l := (ov.typed st).trans hv
  rw [← hc]
  simp only [stepInstrBy, eval_const, ↓reduceDIte, h2, vv_notPoison, Bool.false_eq_true, ite_false]
  rw [h1, ite_eq_right (by omega), oe.typed, he]
  simp only [vv, toList_ofList, agg_ofList, List.map_set]

theorem step_shuffle (rc : RunCall) (d : Nat) {m : Nat} {w : IntWidth} {a b : Operand}
    {la lb : List (BitVec w.bits)} (oa : OpT n (.vec m w) a) (ob : OpT n (.vec m w) b)
    (ha : evalOperand st a = vv w la) (hb : evalOperand st b = vv w lb) (mask : List Nat)
    (hm : ∀ i ∈ mask, i < (la ++ lb).length) :
    stepInstrBy rc st (.shufflevector (rn d) m m (.int w) a b mask) =
      .inr (bindReg st (rn d) (vv w (mask.map fun i => (la ++ lb).getD i 0))) := by
  have h1 : evalTypedOperand st (.vec m (.int w)) a = vv w la := (oa.typed st).trans ha
  have h2 : evalTypedOperand st (.vec m (.int w)) b = vv w lb := (ob.typed st).trans hb
  simp only [stepInstrBy, h1, h2, vv_notPoison, Bool.or_false, Bool.false_eq_true, ite_false]
  simp only [vv, toList_ofList, agg_ofList, ← List.map_append, List.map_map]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  have := hm i hi
  simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]

theorem step_vbin (rc : RunCall) (d : Nat) (op : VBinOp) {w : IntWidth} {a b : Operand}
    {la lb : List (BitVec w.bits)} (oa : OpT n (.vec nl w) a) (ob : OpT n (.vec nl w) b)
    (ha : evalOperand st a = vv w la) (hb : evalOperand st b = vv w lb)
    (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hf : ∀ x, ∀ y ∈ lb, vbinLane? op w (.bits w x) (.bits w y) = some (.bits w (f x y))) :
    stepInstrBy rc st (.vbin (rn d) op nl w a b) =
      .inr (bindReg st (rn d) (vv w (List.zipWith f la lb))) := by
  have h1 : evalTypedOperand st (.vec nl (.int w)) a = vv w la := (oa.typed st).trans ha
  have h2 : evalTypedOperand st (.vec nl (.int w)) b = vv w lb := (ob.typed st).trans hb
  have h3 : ∀ (la lb : List (BitVec w.bits)), (∀ x, ∀ y ∈ lb,
      vbinLane? op w (.bits w x) (.bits w y) = some (.bits w (f x y))) →
      List.zipWith (vbinLane? op w) (la.map (.bits w)) (lb.map (.bits w)) =
        ((List.zipWith f la lb).map (.bits w)).map some := by
    intro la
    induction la with
    | nil => intro _ _; rfl
    | cons x la ih =>
      intro lb h
      cases lb with
      | nil => rfl
      | cons y lb =>
        simp only [List.map_cons, List.zipWith_cons_cons, h x y (List.mem_cons_self ..)]
        rw [ih lb fun x y hy => h x y (List.mem_cons_of_mem _ hy)]
  simp only [stepInstrBy, vbinValue, h1, h2, vv_lanes, Bool.or_false, Bool.false_eq_true, ite_false]
  simp only [vv, toList_ofList, h3 la lb hf, seqOpt_some, Option.map_some, agg_ofList]

/-! ## Compare and select, lane by lane -/

theorem lowerSel_ok (op : CmpOp) (w' w : IntWidth) (hn : nl < 2 ^ 32) {a b t e : Operand} {n0 : Nat}
    (oa : OpT n0 (.vec nl w') a) (ob : OpT n0 (.vec nl w') b) (ot : OpT n0 (.vec nl w) t)
    (oe : OpT n0 (.vec nl w) e) {va vb : Vector (BitVec w'.bits) nl}
    {vt ve z : Vector (BitVec w.bits) nl}
    (hz : ∀ i (h : i < nl), z[i] = if op.eval va[i] vb[i] then vt[i] else ve[i]) (k : Nat) :
    ∀ {i : Nat} {r : Operand} {n : Nat} {st : ExecState} {l : List (BitVec w.bits)}, i + k = nl →
      n0 ≤ n → evalOperand st a = vv w' va.toList → evalOperand st b = vv w' vb.toList →
      evalOperand st t = vv w vt.toList → evalOperand st e = vv w ve.toList →
      OpT n (.vec nl w) r → evalOperand st r = vv w l → l.length = nl →
      l.take i = z.toList.take i →
      ERuns n st (lowerSel op w' w nl a b t e k i r n) (vv w z.toList) := by
  induction k with
  | zero =>
    intro i r n st l hi _ _ _ _ _ or hr hl hp
    have hlz : l = z.toList := by
      rwa [List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)] at hp
    exact ⟨⟨st, fun _ => rfl, hlz ▸ hr, fun _ _ => rfl, rfl⟩, Nat.le_refl _, or.op⟩
  | succ k ih =>
    intro i r n st l hi hle ha hb ht he or hr hl hp
    have hin : i < nl := by omega
    let s0 := bindReg st (rn n) (.bits w' va[i])
    let s1 := bindReg s0 (rn (n + 1)) (.bits w' vb[i])
    let s2 := bindReg s1 (rn (n + 2)) (.bits .i1 (BitVec.ofBool (op.eval va[i] vb[i])))
    let s3 := bindReg s2 (rn (n + 3)) (.bits w vt[i])
    let s4 := bindReg s3 (rn (n + 4)) (.bits w ve[i])
    let s5 := bindReg s4 (rn (n + 5)) (.bits w z[i])
    let s6 := bindReg s5 (rn (n + 6)) (vv w (l.set i z[i]))
    have f0 : Frame n st s0 := .bind _ _ (Nat.le_refl _)
    have f1 : Frame n st s1 := f0.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    have f2 : Frame n st s2 := f1.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    have f3 : Frame n st s3 := f2.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    have f4 : Frame n st s4 := f3.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    have f5 : Frame n st s5 := f4.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    have f6 : Frame n st s6 := f5.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    have h0 : ∀ rc, stepInstrBy rc st (lane w' n nl a i) = .inr s0 := fun rc =>
      step_lane rc n (by simp) hn oa ha hin
    have h1 : ∀ rc, stepInstrBy rc s0 (lane w' (n + 1) nl b i) = .inr s1 := fun rc =>
      step_lane rc (n + 1) (by simp) hn ob ((ob.eval (f0.mono hle)).trans hb) hin
    have h2 : ∀ rc, stepInstrBy rc s1 (.icmp (rn (n + 2)) (cmpPred op) (.int w') (reg n)
        (reg (n + 1))) = .inr s2 := fun rc =>
      step_icmp rc s1 _ op w' ((eval_reg_bind_ne _ _ (by omega)).trans (eval_reg_bind _ _ _))
        (eval_reg_bind _ _ _)
    have h3 : ∀ rc, stepInstrBy rc s2 (lane w (n + 3) nl t i) = .inr s3 := fun rc =>
      step_lane rc (n + 3) (by simp) hn ot ((ot.eval (f2.mono hle)).trans ht) hin
    have h4 : ∀ rc, stepInstrBy rc s3 (lane w (n + 4) nl e i) = .inr s4 := fun rc =>
      step_lane rc (n + 4) (by simp) hn oe ((oe.eval (f3.mono hle)).trans he) hin
    have h5 : ∀ rc, stepInstrBy rc s4 (.select (rn (n + 5)) (reg (n + 2)) (.int w) (reg (n + 3))
        (reg (n + 4))) = .inr s5 := fun rc => by
      rw [step_select rc s4 _ w (n := n + 5) (t := BitVec.ofBool (op.eval va[i] vb[i])) ?_
        (.reg _ (by omega)) (.reg _ (by omega)), truth_ofBool]
      · have e3 : evalOperand s4 (reg (n + 3)) = .bits w vt[i] :=
          (eval_reg_bind_ne _ _ (by omega)).trans (eval_reg_bind _ _ _)
        have e4 : evalOperand s4 (reg (n + 4)) = .bits w ve[i] := eval_reg_bind _ _ _
        rw [e3, e4]
        simp only [s5, hz i hin]
        split <;> rfl
      · exact (eval_reg_bind_ne _ _ (by omega)).trans
          ((eval_reg_bind_ne _ _ (by omega)).trans (eval_reg_bind _ _ _))
    have h6 : ∀ rc, stepInstrBy rc s5 (.insertelement (rn (n + 6)) nl (.int w) r (reg (n + 5)) .i64
        (.constInt .i64 (BitVec.ofNat 64 i))) = .inr s6 := fun rc =>
      step_insert rc (n + 6) hn (or.mono (Nat.le_add_right n 6)) ((or.eval f5).trans hr)
        (.reg (n + 5) (by omega)) (eval_reg_bind _ _ _) hin
    have hstep : ERuns n st ⟨[lane w' n nl a i, lane w' (n + 1) nl b i,
        .icmp (rn (n + 2)) (cmpPred op) (.int w') (reg n) (reg (n + 1)),
        lane w (n + 3) nl t i, lane w (n + 4) nl e i,
        .select (rn (n + 5)) (reg (n + 2)) (.int w) (reg (n + 3)) (reg (n + 4)),
        .insertelement (rn (n + 6)) nl (.int w) r (reg (n + 5)) .i64
          (.constInt .i64 (BitVec.ofNat 64 i))], reg (n + 6), n + 7⟩ (vv w (l.set i z[i])) := by
      refine ⟨⟨s6, fun rc => ?_, eval_reg_bind _ _ _, f6, rfl⟩, Nat.le_add_right _ _,
        .reg _ (Nat.lt_succ_self _)⟩
      simp only [execInstrsBy, h0, h1, h2, h3, h4, h5, h6]
    refine hstep.append (d := lowerSel op w' w nl a b t e k (i + 1) (reg (n + 6)) (n + 7))
      (fun s' f' e' => ?_) rfl rfl rfl
    refine ih (l := l.set i z[i]) (by omega) (Nat.le_trans hle (Nat.le_add_right n 7)) ((oa.eval (f'.mono hle)).trans ha)
      ((ob.eval (f'.mono hle)).trans hb) ((ot.eval (f'.mono hle)).trans ht)
      ((oe.eval (f'.mono hle)).trans he) (.reg _ _ (Nat.lt_succ_self _)) e' (by simp [hl]) ?_
    rw [List.take_add_one, List.take_add_one, List.take_set_of_le (Nat.le_refl i), hp]
    congr 1
    simp [List.getElem?_set, hl, hin]

/-! ## Lane-wise operations -/

theorem bits_pow (w : IntWidth) : ∃ k, w.bits = 2 ^ k := by
  cases w
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩

theorem mask_toNat (w : IntWidth) (b : BitVec w.bits) :
    (b &&& BitVec.ofNat w.bits (w.bits - 1)).toNat = b.toNat % w.bits := by
  have h : (BitVec.ofNat w.bits (w.bits - 1)).toNat = w.bits - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have : w.bits < 2 ^ w.bits := Nat.lt_two_pow_self
    omega
  rw [BitVec.toNat_and, h]
  generalize b.toNat = x
  obtain ⟨k, hk⟩ := bits_pow w
  rw [hk, Nat.and_two_pow_sub_one_eq_mod]

theorem one_ok {w : IntWidth} (o : VBinOp) (op : VBin) {a b : Operand}
    (oa : OpT n (.vec nl w) a) (ob : OpT n (.vec nl w) b) {va vb : Vector (BitVec w.bits) nl}
    (ha : evalOperand st a = vv w va.toList) (hb : evalOperand st b = vv w vb.toList)
    (h : ∀ x y : BitVec w.bits, vbinLane? o w (.bits w x) (.bits w y) = some (.bits w (op.eval x y))) :
    ERuns n st ⟨[.vbin (rn n) o nl w a b], reg n, n + 1⟩ (vv w (Vector.zipWith op.eval va vb).toList) := by
  refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _, .bind _ _ (Nat.le_refl _), rfl⟩, Nat.le_succ _,
    .reg _ (Nat.lt_succ_self _)⟩
  simp only [execInstrsBy, step_vbin rc n o oa ob ha hb op.eval fun x y _ => h x y,
    Vector.toList_zipWith]

theorem shift_ok {w : IntWidth} (o : VBinOp) (op : VBin) {a b : Operand}
    (oa : OpT n (.vec nl w) a) (ob : OpT n (.vec nl w) b) {va vb : Vector (BitVec w.bits) nl}
    (ha : evalOperand st a = vv w va.toList) (hb : evalOperand st b = vv w vb.toList)
    (g : BitVec w.bits → Nat → BitVec w.bits)
    (h : ∀ x y : BitVec w.bits, y.toNat < w.bits →
      vbinLane? o w (.bits w x) (.bits w y) = some (.bits w (g x y.toNat)))
    (he : ∀ x y : BitVec w.bits, op.eval x y = g x (y.toNat % w.bits)) :
    ERuns n st ⟨[.vbin (rn n) .and_ nl w b (constLanes w (BitVec.ofNat w.bits (w.bits - 1)) nl),
      .vbin (rn (n + 1)) o nl w a (reg n)], reg (n + 1), n + 2⟩
      (vv w (Vector.zipWith op.eval va vb).toList) := by
  let c : BitVec w.bits := BitVec.ofNat w.bits (w.bits - 1)
  let lm := List.zipWith (fun x y => x &&& y) vb.toList (List.replicate nl c)
  have hlm : lm = vb.toList.map (· &&& c) := by
    apply List.ext_getElem
    · simp [lm]
    · intro i h1 h2; simp [lm]
  let s0 := bindReg st (rn n) (vv w lm)
  have f0 : Frame n st s0 := .bind _ _ (Nat.le_refl _)
  have h0 : ∀ rc, stepInstrBy rc st (.vbin (rn n) .and_ nl w b (constLanes w c nl)) = .inr s0 :=
    fun rc => step_vbin rc n .and_ ob (.lanes w c nl) hb (eval_const_lanes _ _ _ _) _
      fun x y _ => by simp only [vbinLane?, ↓reduceDIte]
  have h1 : ∀ rc, stepInstrBy rc s0 (.vbin (rn (n + 1)) o nl w a (reg n)) = .inr (bindReg s0
      (rn (n + 1)) (vv w (List.zipWith (fun x y => g x y.toNat) va.toList lm))) := fun rc =>
    step_vbin rc (n + 1) o (oa.mono (Nat.le_succ n)) (.reg _ n (Nat.lt_succ_self n))
      ((oa.eval f0).trans ha) (eval_reg_bind _ _ _) _ fun x y hy => by
        refine h x y ?_
        rw [hlm] at hy
        obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
        rw [mask_toNat]; exact Nat.mod_lt _ w.bits_pos
  have hv : List.zipWith (fun x y => g x y.toNat) va.toList lm =
      (Vector.zipWith op.eval va vb).toList := by
    rw [hlm, List.zipWith_map_right, Vector.toList_zipWith]
    congr 1
    funext x y
    rw [he, mask_toNat]
  rw [← hv]
  refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _, f0.trans (.bind _ _ (Nat.le_succ _))
    (Nat.le_refl _), rfl⟩, Nat.le_add_right _ _, .reg _ (Nat.lt_succ_self _)⟩
  simp only [execInstrsBy, c] at h0 h1 ⊢
  simp only [h0, h1]

theorem lowerVBin_ok (op : VBin) {w : IntWidth} (hn : nl < 2 ^ 32) {a b : Operand}
    (oa : OpT n (.vec nl w) a) (ob : OpT n (.vec nl w) b) {va vb : Vector (BitVec w.bits) nl}
    (ha : evalOperand st a = vv w va.toList) (hb : evalOperand st b = vv w vb.toList) :
    ERuns n st (lowerVBin op nl w a b n) (vv w (Vector.zipWith op.eval va vb).toList) := by
  have hz : evalOperand st (constLanes w 0 nl) = vv w (List.replicate nl 0) :=
    eval_const_lanes _ _ _ _
  cases op
  case add => exact one_ok .add .add oa ob ha hb fun x y => by simp only [vbinLane?, ↓reduceDIte]; rfl
  case sub => exact one_ok .sub .sub oa ob ha hb fun x y => by simp only [vbinLane?, ↓reduceDIte]; rfl
  case mul => exact one_ok .mul .mul oa ob ha hb fun x y => by simp only [vbinLane?, ↓reduceDIte]; rfl
  case and_ =>
    exact one_ok .and_ .and_ oa ob ha hb fun x y => by simp only [vbinLane?, ↓reduceDIte]; rfl
  case or_ => exact one_ok .or_ .or_ oa ob ha hb fun x y => by simp only [vbinLane?, ↓reduceDIte]; rfl
  case xor => exact one_ok .xor .xor oa ob ha hb fun x y => by simp only [vbinLane?, ↓reduceDIte]; rfl
  case shl =>
    exact shift_ok .shl .shl oa ob ha hb (· <<< ·) (fun x y h => by
      simp only [vbinLane?, ↓reduceDIte, Nat.not_le.mpr h, ite_false]; rfl) fun _ _ => rfl
  case lshr =>
    exact shift_ok .lshr .lshr oa ob ha hb (· >>> ·) (fun x y h => by
      simp only [vbinLane?, ↓reduceDIte, Nat.not_le.mpr h, ite_false]; rfl) fun _ _ => rfl
  case ashr =>
    exact shift_ok .ashr .ashr oa ob ha hb (·.sshiftRight ·) (fun x y h => by
      simp only [vbinLane?, ↓reduceDIte, Nat.not_le.mpr h, ite_false]) fun _ _ => rfl
  case umin | smin =>
    exact lowerSel_ok _ w w hn oa ob oa ob (fun i h => by
      simp only [Vector.getElem_zipWith]; rfl) nl (Nat.zero_add _) (Nat.le_refl _) ha hb ha hb
      (.lanes ..) hz (by simp) rfl
  case umax | smax =>
    exact lowerSel_ok _ w w hn oa ob ob oa (fun i h => by
      simp only [Vector.getElem_zipWith]; rfl) nl (Nat.zero_add _) (Nat.le_refl _) ha hb hb ha
      (.lanes ..) hz (by simp) rfl

/-! ## Vector expressions -/

theorem laneCount_ok {k : Nat} (h : laneCount k = true) : k ≠ 0 ∧ k < 2 ^ 32 := by
  simpa [laneCount] using h

theorem VExp.shape {w : IntWidth} (e : VExp nl w) (h : e.check = true) : nl ≠ 0 ∧ nl < 2 ^ 32 := by
  induction e with
  | splat | var => exact laneCount_ok h
  | clmul | compress => decide
  | bin op a b iha ihb => exact iha (Bool.and_eq_true_iff.mp h).1
  | sel op a b t e iha ihb iht ihe =>
    simp only [VExp.check, Bool.and_eq_true] at h; exact iht h.1.2
  | shuffle mask a b iha ihb =>
    simp only [VExp.check, Bool.and_eq_true] at h; exact laneCount_ok h.1.1.1.1

theorem getD_append {α : Type} {m : Nat} (a b : Vector α m) (j : Nat) (d : α) :
    (a.toList ++ b.toList).getD j d = (a ++ b).toArray.getD j d := by
  obtain ⟨⟨a⟩, ha⟩ := a
  obtain ⟨⟨b⟩, hb⟩ := b
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

theorem decode_vv (a : Vector (BitVec IntWidth.i64.bits) 8) : decodePcl (vv .i64 a.toList) = some a := by
  have aux (l : List (BitVec IntWidth.i64.bits)) : (l.map (LLVMVal.bits .i64)).mapM pclWord = some l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons,ih,pclWord]
  simp [decodePcl,vv,toList_ofList,aux]
  apply congrArg some; cases a; simp [Vector.toList];rfl

theorem step_pcl (rc : RunCall) {a b : Operand} {x y : Vector (BitVec IntWidth.i64.bits) 8}
    (oa : OpT n (.vec 8 .i64) a) (ob : OpT n (.vec 8 .i64) b)
    (ha : evalOperand st a = vv .i64 x.toList) (hb : evalOperand st b = vv .i64 y.toList) (high : Bool) :
    stepInstrBy rc st (.call (some (rn n)) pclTy pclName [(pclTy,a),(pclTy,b),(.int .i8,.constInt .i8 (if high then 17 else 0))]) =
      .inr (bindReg st (rn n) (vv .i64 (products high x y).toList)) := by
  have h1 : evalTypedOperand st pclTy a = vv .i64 x.toList := (oa.typed st).trans ha
  have h2 : evalTypedOperand st pclTy b = vv .i64 y.toList := (ob.typed st).trans hb
  simp only [stepInstrBy,List.map_cons,List.map_nil,h1,h2]
  have eq (z : BitVec IntWidth.i8.bits) : evalTypedOperand st (.int .i8) (.constInt .i8 z) = .bits .i8 z := rfl
  rw [eq]; cases high <;> simp only [evalPcl,decode_vv] <;> rfl

theorem laneWord_bits (w : IntWidth) (x : BitVec w.bits) : laneWord w (.bits w x) = some x := by
  simp [laneWord]

theorem decode16_vv {w : IntWidth} (a : Vector (BitVec w.bits) 16) :
    decode16 w (vv w a.toList) = some a := by
  have aux (l : List (BitVec w.bits)) : (l.map (LLVMVal.bits w)).mapM (laneWord w) = some l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons, ih, laneWord_bits]
  simp only [decode16, vv, toList_ofList, aux, Option.bind_eq_bind, Option.bind_some,
    Vector.length_toList, ↓reduceDIte]
  rfl

theorem step_cmp (rc : RunCall) {a b : Operand} {x : Vector (BitVec IntWidth.i1.bits) 16}
    {y : Vector (BitVec IntWidth.i32.bits) 16}
    (oa : OpT n (.vec 16 .i1) a) (ob : OpT n (.vec 16 .i32) b)
    (ha : evalOperand st a = vv .i1 x.toList) (hb : evalOperand st b = vv .i32 y.toList) :
    stepInstrBy rc st (.call (some (rn n)) cmpTy cmpName
      [(cmpTy, b), (cmpMaskTy, a), (cmpTy, constLanes .i32 0 16)]) =
      .inr (bindReg st (rn n) (vv .i32 (compress x y).toList)) := by
  have h1 : evalTypedOperand st cmpMaskTy a = vv .i1 x.toList := (oa.typed st).trans ha
  have h2 : evalTypedOperand st cmpTy b = vv .i32 y.toList := (ob.typed st).trans hb
  have h3 : evalTypedOperand st cmpTy (constLanes .i32 0 16) =
      vv .i32 (Vector.replicate 16 (0 : BitVec IntWidth.i32.bits)).toList :=
    ((OpT.lanes (n := n) .i32 0 16).typed st).trans
      ((eval_const_lanes st .i32 0 16).trans (by rw [Vector.toList_replicate]))
  have e : evalCmp [vv .i32 y.toList, vv .i1 x.toList,
      vv .i32 (Vector.replicate 16 (0 : BitVec IntWidth.i32.bits)).toList] =
      some (vv .i32 (compress x y).toList) := by
    simp only [evalCmp, decode16_vv]; rfl
  simp only [stepInstrBy, List.map_cons, List.map_nil, h1, h2, h3, e]
  rfl

theorem lowerV_ok {w : IntWidth} (e : VExp nl w) (hc : e.check = true) {vm : VMap} {env : Env}
    {n : Nat} {st : ExecState} (hb : VBound n vm) (hv : VRel vm env st) :
    ERuns n st (lowerV vm e n) (vv w (e.eval env).toList) := by
  induction e generalizing n st with
  | @splat nl w e =>
    have he := lowerE_ok e hb hv
    refine he.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    let c := lowerExp vm e n
    let x : BitVec w.bits := e.eval env
    have h0 : ∀ rc, stepInstrBy rc s1 (.insertelement (rn c.n) 1 (.int w) (constLanes w 0 1) c.op
        .i64 (.constInt .i64 0)) = .inr (bindReg s1 (rn c.n) (vv w [x])) := fun rc =>
      step_insert rc c.n (l := [0]) (n := c.n) (by decide) (.lanes w 0 1)
        (eval_const_lanes _ _ _ _) he.op e1 (i := 0) (by decide)
    have h1 := fun rc => step_shuffle (st := bindReg s1 (rn c.n) (vv w [x])) (n := c.n + 1) rc (c.n + 1)
      (la := [x]) (lb := [0]) (.reg (.vec 1 w) c.n (Nat.lt_succ_self _)) (.lanes w 0 1)
      (eval_reg_bind _ _ _) (eval_const_lanes _ _ _ _) (List.replicate nl 0)
      (by intro i hi; rw [(List.mem_replicate.mp hi).2]; exact Nat.zero_lt_succ _)
    have hx : (List.replicate nl 0).map (fun i => ([x] ++ [0]).getD i 0) =
        ((VExp.splat (n := nl) e).eval env).toList := by
      simp [VExp.eval, x]
    rw [← hx]
    refine ⟨⟨bindReg (bindReg s1 (rn c.n) (vv w [x])) (rn (c.n + 1)) _, fun rc => ?_,
      eval_reg_bind _ _ _, (Frame.bind _ _ (Nat.le_refl _)).trans
      (.bind _ _ (Nat.le_succ _)) (Nat.le_refl _), rfl⟩, Nat.le_add_right _ 2,
      .reg _ (Nat.lt_succ_self _)⟩
    simp only [execInstrsBy, c] at h0 h1 ⊢
    simp only [h0, h1]
  | var i => exact ⟨⟨st, fun _ => rfl, hv _, fun _ _ => rfl, rfl⟩, Nat.le_refl _, (hb _).op⟩
  | clmul high a b iha ihb =>
    obtain ⟨c1,c2⟩ := Bool.and_eq_true_iff.mp hc
    have ha := iha c1 hb hv
    have oa := (lowerV_static a hb).2
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    have hb1 := hb.mono ha.le
    have hb' := ihb c2 hb1 (hv.frame hb f1)
    refine hb'.append (d := ⟨_,_,_⟩) (fun s2 f2 e2 => ?_) rfl rfl rfl
    have hs := fun rc => step_pcl rc (x := a.eval env) (y := b.eval env) (oa.mono hb'.le)
      (lowerV_static b hb1).2 ((oa.eval f2).trans e1) e2 high
    refine ⟨⟨bindReg s2 (rn (lowerV vm b (lowerV vm a n).n).n) _, fun rc => ?_,eval_reg_bind _ _ _,
      .bind _ _ (Nat.le_refl _),rfl⟩,Nat.le_succ _,.reg _ (Nat.lt_succ_self _)⟩
    simp only [execInstrsBy,hs];rfl
  | compress a b iha ihb =>
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp hc
    have ha := iha c1 hb hv
    have oa := (lowerV_static a hb).2
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    have hb1 := hb.mono ha.le
    have hb' := ihb c2 hb1 (hv.frame hb f1)
    refine hb'.append (d := ⟨_, _, _⟩) (fun s2 f2 e2 => ?_) rfl rfl rfl
    have hs := fun rc => step_cmp rc (x := a.eval env) (y := b.eval env) (oa.mono hb'.le)
      (lowerV_static b hb1).2 ((oa.eval f2).trans e1) e2
    refine ⟨⟨bindReg s2 (rn (lowerV vm b (lowerV vm a n).n).n) _, fun rc => ?_, eval_reg_bind _ _ _,
      .bind _ _ (Nat.le_refl _), rfl⟩, Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
    simp only [execInstrsBy, hs]; rfl
  | @bin nl w op a b iha ihb =>
    have hn := (VExp.shape _ hc).2
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp hc
    have ha := iha c1 hb hv
    have oa := (lowerV_static a hb).2
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    have hb1 := hb.mono ha.le
    have hb' := ihb c2 hb1 (hv.frame hb f1)
    refine hb'.append (fun s2 f2 e2 => ?_) rfl rfl rfl
    exact lowerVBin_ok op hn (oa.mono hb'.le) (lowerV_static b hb1).2 ((oa.eval f2).trans e1) e2
  | @sel nl w' w op a b t e iha ihb iht ihe =>
    have hn := (VExp.shape _ hc).2
    simp only [VExp.check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have h1 := iha c1 hb hv
    have o1 := (lowerV_static a hb).2
    refine h1.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    have b1 := hb.mono h1.le
    have v1 := hv.frame hb f1
    have h2 := ihb c2 b1 v1
    have o2 := (lowerV_static b b1).2
    refine h2.append (d := ⟨_, _, _⟩) (fun s2 f2 e2 => ?_) rfl rfl rfl
    have b2 := b1.mono h2.le
    have v2 := v1.frame b1 f2
    have h3 := iht c3 b2 v2
    have o3 := (lowerV_static t b2).2
    refine h3.append (d := ⟨_, _, _⟩) (fun s3 f3 e3 => ?_) rfl rfl rfl
    have b3 := b2.mono h3.le
    have h4 := ihe c4 b3 (v2.frame b2 f3)
    have o4 := (lowerV_static e b3).2
    refine h4.append (fun s4 f4 e4 => ?_) rfl rfl rfl
    have o1' := o1.mono h2.le
    have o1'' := o1'.mono h3.le
    have o2' := o2.mono h3.le
    exact lowerSel_ok op w' w hn (o1''.mono h4.le) (o2'.mono h4.le) (o3.mono h4.le) o4
      (fun i h => by simp [VExp.eval]) nl (Nat.zero_add _) (Nat.le_refl _)
      ((o1''.eval f4).trans ((o1'.eval f3).trans ((o1.eval f2).trans e1)))
      ((o2'.eval f4).trans ((o2.eval f3).trans e2)) ((o3.eval f4).trans e3) e4 (.lanes ..)
      (eval_const_lanes _ _ _ _) (by simp) rfl
  | @shuffle nl m w mask a b iha ihb =>
    simp only [VExp.check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
    have hm := (VExp.shape _ c4).1
    have ha := iha c4 hb hv
    have oa := (lowerV_static a hb).2
    have hl : lowerV vm (.shuffle (n := nl) mask a b) n =
        ⟨(lowerV vm a n).is ++ ((lowerV vm b (lowerV vm a n).n).is ++
          [.shufflevector (rn (lowerV vm b (lowerV vm a n).n).n) m m (.int w) (lowerV vm a n).op
            (lowerV vm b (lowerV vm a n).n).op ((List.range nl).map (maskAt mask m))]),
          reg (lowerV vm b (lowerV vm a n).n).n, (lowerV vm b (lowerV vm a n).n).n + 1⟩ :=
      ite_eq_right hm
    rw [hl]
    refine ha.append (d := ⟨_, _, _⟩) (fun s1 f1 e1 => ?_) rfl rfl rfl
    have hb1 := hb.mono ha.le
    have hb' := ihb c5 hb1 (hv.frame hb f1)
    refine hb'.append (d := ⟨_, _, _⟩) (fun s2 f2 e2 => ?_) rfl rfl rfl
    have h1 := fun rc => step_shuffle rc (lowerV vm b (lowerV vm a n).n).n (oa.mono hb'.le)
      (lowerV_static b hb1).2 ((oa.eval f2).trans e1) e2 ((List.range nl).map (maskAt mask m))
      (by
        intro i hi
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
        have := Nat.mod_lt (mask.getD j 0) (show 0 < 2 * m by omega)
        simp only [maskAt, List.length_append, Vector.length_toList]; omega)
    have hx : ((List.range nl).map (maskAt mask m)).map (fun i =>
        ((a.eval env).toList ++ (b.eval env).toList).getD i 0) =
        ((VExp.shuffle (n := nl) mask a b).eval env).toList := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, VExp.eval, Vector.getElem_toList,
          Vector.getElem_ofFn, getD_append]
    rw [← hx]
    refine ⟨⟨_, fun rc => ?_, eval_reg_bind _ _ _, .bind _ _ (Nat.le_refl _), rfl⟩, Nat.le_succ _,
      .reg _ (Nat.lt_succ_self _)⟩
    simp only [execInstrsBy, h1]

/-! ## Vectors in memory -/

theorem repeatMapIdx_eq {α : Type} (k : Nat) (f : Nat → α) :
    repeatMapIdx k f = (List.range k).map f := by
  have h : ∀ k i, repeatMapIdx.go f i k = (List.range' i k).map f := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; simp only [repeatMapIdx.go, ih, List.range'_succ, List.map_cons]
  rw [repeatMapIdx, h, List.range_eq_range']

theorem not_i1 {w : IntWidth} (h : w ≠ .i1) :
    (LLVMType.int w == .int .i1) = false ∧ w.bits = 8 * w.byteSize := by
  cases w
  · exact absurd rfl h
  all_goals exact ⟨rfl, rfl⟩

theorem laneOk_ok {w : IntWidth} (h : laneOk nl w = true) : w ≠ .i1 ∧ nl ≠ 0 ∧
    (LLVMType.vec nl (.int w)).byteSize = nl * w.byteSize ∧
    (nl * w.bits + 7) / 8 = nl * w.byteSize := by
  simp only [laneOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb := (not_i1 h1).2
  have hr : (nl * w.bits + 7) / 8 = nl * w.byteSize := by
    rw [hb, Nat.mul_left_comm]; omega
  have hp : nl * w.bits ≠ 0 := Nat.mul_ne_zero h2 (Nat.pos_iff_ne_zero.mp w.bits_pos)
  refine ⟨h1, h2, ?_, hr⟩
  simp only [LLVMType.byteSize, LLVMType.bitSize, beq_iff_eq, hp, ite_false, hr, h3]

theorem readBytes_slice (m : ByteMem) (a k i j : Nat) (h : i + j ≤ k) :
    ((m.readBytesAt a k).drop i).take j = m.readBytesAt (a + i) j := by
  induction k generalizing a i j with
  | zero =>
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have := ih (a + 1) 0 j (by omega)
        simp only [List.drop_zero, Nat.add_zero] at this
        simp only [ByteMem.readBytesAt, List.drop_zero, List.take_succ_cons, this, Nat.add_zero]
    | succ i =>
      simp only [ByteMem.readBytesAt, List.drop_succ_cons]
      rw [ih (a + 1) i j (by omega), Nat.add_assoc, Nat.add_comm 1 i]

theorem lane_in {i k b : Nat} (h : i < k) : i * b + b ≤ k * b := by
  have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem step_vload (rc : RunCall) (d : Nat) {w : IntWidth} (hk : laneOk nl w = true) {p : Operand}
    {a : BitVec 64} (hp : evalOperand st p = .ptr a)
    (hc : accessCheck st.mem a (nl * w.byteSize) 1 false = none) {x : Nat → Nat}
    (hx : ∀ i, i < nl → ByteMem.bytesToNat? (st.mem.readBytesAt (a.toNat + i * w.byteSize)
      w.byteSize) = some (x i)) :
    stepInstrBy rc st (.load (rn d) false (.vec nl (.int w)) p 1) =
      .inr (bindReg st (rn d) (vv w (Vector.ofFn (n := nl) fun i =>
        BitVec.ofNat w.bits (x i)).toList)) := by
  obtain ⟨h1, _, h3, _⟩ := laneOk_ok hk
  have hl : loadVal st.mem a (.vec nl (.int w)) = vv w (Vector.ofFn (n := nl) fun i =>
      BitVec.ofNat w.bits (x i)).toList := by
    simp only [loadVal, deserializeVal, h3, LLVMType.sizeOfType, deserializeValAux, (not_i1 h1).1,
      Bool.false_eq_true, ite_false, repeatMapIdx_eq, vv]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i g1 g2
      have hi : i < nl := by simpa using g1
      have ht : (st.mem.readBytesAt (a.toNat + i * w.byteSize) w.byteSize).take w.byteSize =
          st.mem.readBytesAt (a.toNat + i * w.byteSize) w.byteSize :=
        List.take_of_length_le (by rw [ByteMem.readBytesAt_length]; exact Nat.le_refl _)
      simp only [List.getElem_map, List.getElem_range, LLVMType.byteSize,
        readBytes_slice _ _ _ _ _ (lane_in hi), ht, ByteMem.bytesToBv?, hx i hi, Option.map_some,
        Vector.getElem_toList, Vector.getElem_ofFn]
  have he : effectiveAlign (.vec nl (.int w)) 1 = 1 := rfl
  simp only [stepInstrBy, hp, he, h3, hc, hl]

/-- The bytes of the words `l`, `k` bytes each. -/
def wordBytes (k : Nat) (l : List Nat) : List MemByte :=
  (l.map fun v => ByteMem.initBytes (ByteMem.natToLEBytes k v)).flatten

theorem wordBytes_length (k : Nat) (l : List Nat) : (wordBytes k l).length = l.length * k := by
  induction l with
  | nil => simp [wordBytes]
  | cons v l ih =>
    simp only [wordBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      ByteMem.initBytes_length, ByteMem.natToLEBytes_length] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem step_vstore (rc : RunCall) {w : IntWidth} (hk : laneOk nl w = true) {p e : Operand}
    {a : BitVec 64} (hp : evalOperand st p = .ptr a) (oe : OpT n (.vec nl w) e)
    {l : List (BitVec w.bits)} (hl : l.length = nl) (hv : evalOperand st e = vv w l)
    (hc : accessCheck st.mem a (nl * w.byteSize) 1 true = none) :
    stepInstrBy rc st (.store false (.vec nl (.int w)) e p 1) =
      .inr { st with mem := (st.mem.writeBytesAt a.toNat
        (wordBytes w.byteSize (l.map BitVec.toNat))) } := by
  obtain ⟨h1, _, h3, h4⟩ := laneOk_ok hk
  have he : effectiveAlign (.vec nl (.int w)) 1 = 1 := rfl
  have h2 : evalTypedOperand st (.vec nl (.int w)) e = vv w l := (oe.typed st).trans hv
  have hw : (List.range nl).map (fun i => serializeTypedValAux 2 (.int w)
      ((l.map (LLVMVal.bits w)).getD i .poison)) =
      (l.map BitVec.toNat).map fun v => ByteMem.initBytes (ByteMem.natToLEBytes w.byteSize v) := by
    apply List.ext_getElem
    · simp [hl]
    · intro i g1 g2
      have hi : i < l.length := by simpa using g2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
        serializeTypedValAux, ↓reduceDIte, ByteMem.bvToLEBytes]
  have hlen := wordBytes_length w.byteSize (l.map BitVec.toNat)
  rw [List.length_map, hl] at hlen
  have hs : serializeTypedVal (.vec nl (.int w)) (vv w l) =
      wordBytes w.byteSize (l.map BitVec.toNat) := by
    simp only [serializeTypedVal, LLVMType.sizeOfType, serializeTypedValAux, vv_notPoison,
      Bool.false_eq_true, ite_false, (not_i1 h1).1, h3, LLVMType.bitSize, h4, repeatMapIdx_eq]
    simp only [vv, toList_ofList]
    rw [show 1 + 1 = 2 from rfl, hw]
    show (wordBytes _ _).take _ ++ ByteMem.zeroBytes (_ - Nat.min ((wordBytes _ _).take _).length _) = _
    rw [List.take_of_length_le (by omega), hlen, show Nat.min (nl * w.byteSize) (nl * w.byteSize) =
      nl * w.byteSize from Nat.min_self _, Nat.sub_self]
    exact List.append_nil _
  simp only [stepInstrBy, hp, he, h3, hc, h2, storeTypedVal, hs]

theorem writeBytes_append (m : ByteMem) (a : Nat) (x y : List MemByte) :
    m.writeBytesAt a (x ++ y) = (m.writeBytesAt a x).writeBytesAt (a + x.length) y := by
  induction x generalizing m a with
  | nil => rfl
  | cons b x ih =>
    simp only [List.cons_append, ByteMem.writeBytesAt, ih, List.length_cons]
    congr 1; omega

theorem modify_modify (bs : Bufs) (b : Nat) (f g : ByteArray → ByteArray) :
    (bs.modify b f).modify b g = bs.modify b fun a => g (f a) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_modify]
    split <;> rfl

theorem modify_id (bs : Bufs) (b : Nat) : (bs.modify b fun a => a) = bs := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_modify]
    split <;> rfl

/-- Words stored one after the other into private buffer `b`. -/
theorem MInv.writes {G : Geo} (hG : G.OK) {b : Nat} {k : Area} (hk : G.lay b = some k) {w : Nat}
    (hw : 0 < w) (l : List Nat) : ∀ {m : ByteMem} {s : St} {o : Nat}, MInv G m s →
      o + l.length * w ≤ (s.bufs.get b).size →
      MInv G (m.writeBytesAt (k.base + o) (wordBytes w l))
        { s with bufs := s.bufs.modify b fun a => writeWords a o w l } := by
  induction l with
  | nil => intro m s o h _; exact h.bufs (modify_id _ _) rfl
  | cons v l ih =>
    intro m s o h hs
    rw [List.length_cons, Nat.succ_mul] at hs
    have h1 := h.write hG hk (o := o) (w := w) (by omega) hw v
    have hb : b < s.bufs.size := lt_of_get_size (by omega)
    have h2 := ih (o := o + w) h1 (by
      simp only [get_modify _ _ _ _ hb, ite_true, size_writeLE]; omega)
    have e : wordBytes w (v :: l) = ByteMem.initBytes (ByteMem.natToLEBytes w v) ++ wordBytes w l :=
      rfl
    rw [e, writeBytes_append, ByteMem.initBytes_length, ByteMem.natToLEBytes_length, Nat.add_assoc]
    exact h2.bufs (modify_modify s.bufs b (fun a => writeLE a o w v)
      (fun a => writeWords a (o + w) w l)).symm rfl

/-! ## Statements -/

theorem correct_vset (k : Nat) (w : IntWidth) (x : Nat) (e : VExp k w) (hc : e.check = true) :
    Correct (.vset k w x e) := by
  intro G pm vm n l cur st s fn T r _ _ hs _ _ _ _
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, _⟩ := lowerV_ok e hc hs.vb hs.vr
  exact Goes.instrs r1 ((hs.regs f1 m1 le).setVar (.vec k w, x) (lowerV_static e hs.vb).2 e1) f1

theorem correct_lane (k : Nat) (w : IntWidth) (x : Nat) (e : VExp k w) (i : Nat)
    (hc : e.check = true) (hi : i < k) : Correct (.lane k w x e i) := by
  intro G pm vm n l cur st s fn T r _ _ hs _ _ _ _
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, _⟩ := lowerV_ok e hc hs.vb hs.vr
  have hs1 := hs.regs f1 m1 le
  let c := lowerV vm e n
  have hl : lowerS (.lane k w x e i) pm vm n l cur =
      ⟨(c.is ++ [lane w c.n k c.op i]).map .ins, vm.set (.int w, x) (reg c.n), c.n + 1, l, cur⟩ :=
    ite_eq_left hi
  rw [hl]
  have h1 : ∀ rc, stepInstrBy rc st1 (lane w c.n k c.op i) =
      .inr (bindReg st1 (rn c.n) (.bits w (e.eval s.vars)[i])) := fun rc =>
    step_lane rc c.n (by simp) (e.shape hc).2 (lowerV_static e hs.vb).2 e1 hi
  have f2 : Frame c.n st1 (bindReg st1 (rn c.n) (.bits w (e.eval s.vars)[i])) :=
    .bind _ _ (Nat.le_refl _)
  refine Goes.instrs (st' := bindReg st1 (rn c.n) (.bits w (e.eval s.vars)[i])) (fun rc => ?_)
    ((hs1.regs (n' := c.n + 1) f2 rfl (Nat.le_succ _)).setVar (.int w, x)
      (.reg _ _ (Nat.lt_succ_self _)) ((eval_reg_bind _ _ _).trans ?_)) (f1.trans f2 le)
  · rw [execInstrs_append rc _ _ _ _ (r1 rc)]
    simp only [execInstrsBy, h1]
  · simp [Ty.toVal, Array.getD_eq_getD_getElem?, hi]

theorem correct_vload (k : Nat) (w : IntWidth) (x : Nat) (src : Src) (off : Exp .i64)
    (hk : laneOk k w = true) : Correct (.vload k w x src off) := by
  intro G pm vm n l cur st s fn T r hG hq hs _ hok _ _
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, op⟩ := lowerE_ok off hs.vb hs.vr
  have hs1 := hs.regs f1 m1 le
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = off.eval s.vars := ⟨_, rfl⟩
  have hb : o.toNat + k * w.byteSize ≤ (src.get G.inp s).size := by
    subst ho
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).2).1
  have e1' : evalOperand st1 (lowerExp vm off n).op = .bits .i64 o := by rw [ho]; exact e1
  have hw : 0 < k * w.byteSize :=
    Nat.mul_pos (Nat.pos_of_ne_zero (laneOk_ok hk).2.1) (byteSize_pos w)
  obtain ⟨q, hqm, p, op', ep, h1, h2, h3, h4⟩ := hs1.src hG src hq (by omega)
  have wf := hs1.mi.wf hG
  let c := lowerExp vm off n
  let a := BitVec.ofNat 64 (p.toNat + o.toNat)
  have ha : a.toNat = p.toNat + o.toNat := add_toNat (wf.sane q hqm) (by omega)
  let st2 := bindReg st1 (rn c.n) (.ptr a)
  let v : Vector (BitVec w.bits) k := Vector.ofFn fun i =>
    BitVec.ofNat w.bits (readLE (src.get G.inp s) (o.toNat + i * w.byteSize) w.byteSize)
  let st3 := bindReg st2 (rn (c.n + 1)) (vv w v.toList)
  have f3 : Frame c.n st1 st3 := (Frame.bind _ _ (Nat.le_refl _)).trans
    (.bind _ _ (Nat.le_succ _)) (Nat.le_refl _)
  have hc : accessCheck st2.mem a (k * w.byteSize) 1 false = none :=
    access_ok (m := st1.mem) wf hqm hw (by rw [ha]; omega) (by rw [ha]; omega) _ (by simp)
  have hx : ∀ i, i < k → ByteMem.bytesToNat? (st2.mem.readBytesAt (a.toNat + i * w.byteSize)
      w.byteSize) = some (readLE (src.get G.inp s) (o.toNat + i * w.byteSize) w.byteSize) := by
    intro i hi
    have := lane_in (b := w.byteSize) hi
    rw [ha, Nat.add_assoc]; exact h4.read (by omega)
  refine Goes.instrs (st' := st3) (fun rc => ?_) ?_ (f1.trans f3 le)
  · have g1 := step_gep rc st1 c.n ep e1' (by omega)
    have g2 := step_vload (st := st2) rc (c.n + 1) hk (eval_reg_bind _ _ _) hc hx
    rw [execInstrs_append rc _ _ _ _ (r1 rc)]
    simp only [execInstrsBy, c] at g1 g2 ⊢
    rw [g1]
    simp only []
    rw [g2]
  · subst ho
    exact ((hs1.regs (n' := c.n + 2) f3 rfl (Nat.le_add_right _ _)).need _).setVar (.vec k w, x)
      (.reg _ _ (Nat.lt_succ_self _)) (eval_reg_bind _ _ _)

theorem correct_vstore (k : Nat) (w : IntWidth) (b : Nat) (off : Exp .i64) (e : VExp k w)
    (hk : laneOk k w = true) (hce : e.check = true) : Correct (.vstore k w b off e) := by
  intro G pm vm n l cur st s fn T r hG hq hs _ hok _ _
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = off.eval s.vars := ⟨_, rfl⟩
  have hb : o.toNat + k * w.byteSize ≤ (s.bufs.get b).size := by
    subst ho
    apply Decidable.byContradiction; intro hn
    have h : (Stmt.vstore k w b off e).exec G.inp s = s.need false :=
      ite_eq_right fun h => hn (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
    rw [h] at hok
    exact absurd (Bool.and_eq_true_iff.mp hok).2 Bool.false_ne_true
  let ws := (e.eval s.vars).toList.map BitVec.toNat
  have hwl : ws.length = k := by simp [ws]
  have hex : (Stmt.vstore k w b off e).exec G.inp s = { s with bufs := (s.bufs.modify b fun q =>
      writeWords q o.toNat w.byteSize ws) } := by
    subst ho; exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb, hk⟩)
  have hw : 0 < k * w.byteSize :=
    Nat.mul_pos (Nat.pos_of_ne_zero (laneOk_ok hk).2.1) (byteSize_pos w)
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le1, op1⟩ := lowerE_ok off hs.vb hs.vr
  have e1' : evalOperand st1 (lowerExp vm off n).op = .bits .i64 o := by rw [ho]; exact e1
  have hs1 := hs.regs f1 m1 le1
  obtain ⟨⟨st2, r2, e2, f2, m2⟩, le2, _⟩ := lowerV_ok e hce hs1.vb hs1.vr
  have op2 := (lowerV_static e hs1.vb).2
  have hs2 := hs1.regs f2 m2 le2
  cases hq' : G.lay b with
  | none => rw [hs.mi.none hq'] at hb; omega
  | some q =>
    obtain ⟨hm, hwr, hlo, hhi⟩ := hG.mem hq'
    have hsane := hG.wf.sane _ hm
    obtain ⟨h1, h2, _⟩ := hs2.mi.priv hq'
    have hbase := base_area hG.wf hm hlo hhi (by omega)
    let c := lowerExp vm off n
    let d := lowerV vm e c.n
    let a := BitVec.ofNat 64 ((BitVec.ofNat 64 q.base).toNat + o.toNat)
    have ha : a.toNat = q.base + o.toNat :=
      (add_toNat hsane (by rw [hbase]; omega)).trans (by rw [hbase])
    let st3 := bindReg st2 (rn d.n) (.ptr a)
    let st4 : ExecState := { st3 with mem := (st3.mem.writeBytesAt a.toNat
      (wordBytes w.byteSize ws)) }
    have f4 : Frame d.n st2 st4 := Frame.bind st2 (.ptr a) (Nat.le_refl d.n)
    have hc : accessCheck st3.mem a (k * w.byteSize) 1 true = none :=
      access_ok (m := st2.mem) (hs2.mi.wf hG) (hs2.mi.allocs ▸ hm) hw (by rw [ha]; omega)
        (by rw [ha]; omega) _ (fun _ => hwr)
    rw [hex]
    refine Goes.instrs (st' := st4) (fun rc => ?_) ?_ ((f1.trans f2 le1).trans f4
      (Nat.le_trans le1 le2))
    · have g1 := step_gep rc st2 d.n (hs2.pb hq').2 ((op1.eval f2).trans e1') (by omega)
      have g2 := step_vstore (st := st3) rc hk (eval_reg_bind _ _ _) op2 (Vector.length_toList)
        ((op2.eval (Frame.bind st2 (.ptr a) (Nat.le_refl d.n))).trans e2) hc
      rw [execInstrs_append rc _ _ _ _ (r1 rc), execInstrs_append rc _ _ _ _ (r2 rc)]
      simp only [execInstrsBy, c, d] at g1 g2 ⊢
      rw [g1]
      simp only []
      rw [g2]
    · have hle := Nat.le_succ d.n
      refine ⟨hs2.vb.mono hle, hs2.vr.frame hs2.vb f4, fun hb' => ?_, fun hj => ?_, ?_⟩
      · exact ⟨(hs2.pb hb').1.mono hle, ((hs2.pb hb').1.eval f4).trans (hs2.pb hb').2⟩
      · exact ⟨Nat.lt_of_lt_of_le (hs2.ib hj).1 hle,
          ((Op.reg _ (hs2.ib hj).1).eval f4).trans (hs2.ib hj).2⟩
      · show MInv G (st2.mem.writeBytesAt a.toNat _) _
        rw [ha]
        exact hs2.mi.writes hG hq' (byteSize_pos w) ws (by rw [hwl]; exact hb)

theorem step_prefetch (rc : RunCall) (st : ExecState) {p : Operand} {a : BitVec 64} (wr : Bool) (loc : Fin 4)
    (hp : evalOperand st p = .ptr a) (hc : accessCheck st.mem a 1 1 false = none) :
    stepInstrBy rc st (.prefetch p wr loc) = .inr st := by
  simp only [stepInstrBy, hp, hc]

theorem correct_prefetch (src : Src) (off : Exp .i64) (loc : Fin 4) : Correct (.prefetch src off loc) := by
  intro G pm vm n l cur st s fn T r hG hq hs _ hok _ _
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, op⟩ := lowerE_ok off hs.vb hs.vr
  have hs1 := hs.regs f1 m1 le
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = off.eval s.vars := ⟨_, rfl⟩
  have hb : o.toNat < (src.get G.inp s).size := by
    subst ho
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
  have e1' : evalOperand st1 (lowerExp vm off n).op = .bits .i64 o := by rw [ho]; exact e1
  obtain ⟨q, hqm, p, op', ep, h1, h2, h3, h4⟩ := hs1.src hG src hq (by omega)
  have wf := hs1.mi.wf hG
  let c := lowerExp vm off n
  let a := BitVec.ofNat 64 (p.toNat + o.toNat)
  have ha : a.toNat = p.toNat + o.toNat := add_toNat (wf.sane q hqm) (by omega)
  let st2 := bindReg st1 (rn c.n) (.ptr a)
  have f2 : Frame c.n st1 st2 := Frame.bind _ _ (Nat.le_refl _)
  have hc : accessCheck st2.mem a 1 1 false = none :=
    access_ok (m := st1.mem) wf hqm (by decide) (by rw [ha]; omega) (by rw [ha]; omega) _ (by simp)
  refine Goes.instrs (st' := st2) (fun rc => ?_) ?_ (f1.trans f2 le)
  · have g1 := step_gep rc st1 c.n ep e1' (by omega)
    have g2 := step_prefetch rc st2 false loc (eval_reg_bind _ _ _) hc
    rw [execInstrs_append rc _ _ _ _ (r1 rc)]
    simp only [execInstrsBy, c] at g1 g2 ⊢
    rw [g1]
    simp only []
    rw [g2]
  · subst ho
    exact (hs1.regs (n' := c.n + 1) f2 rfl (Nat.le_succ _)).need _

/-- The lowering of statements is correct. -/
theorem lowerS_ok : ∀ s : Stmt, s.check = true → Correct s
  | .skip, _ => correct_skip
  | .seq a b, h => have h := Bool.and_eq_true_iff.mp h
    correct_seq (lowerS_ok a h.1) (lowerS_ok b h.2)
  | .set w x e, _ => correct_set w x e
  | .load w x src off, _ => correct_load w x src off
  | .store w b off e, _ => correct_store w b off e
  | .ite c a b, h => have h := Bool.and_eq_true_iff.mp h
    correct_ite c (lowerS_ok a h.1) (lowerS_ok b h.2)
  | .for_ x lo hi step body, h => correct_for x lo hi step (lowerS_ok body h)
  | .alloc b size body, h => correct_alloc b size (lowerS_ok body h)
  | .while_ fuel c body, h => correct_while fuel c (lowerS_ok body h)
  | .vset k w x e, h => correct_vset k w x e h
  | .vload k w x src off, h => correct_vload k w x src off h
  | .vstore k w b off e, h => have h := Bool.and_eq_true_iff.mp h
    correct_vstore k w b off e h.1 h.2
  | .lane k w x e i, h => have h := Bool.and_eq_true_iff.mp h
    correct_lane k w x e i h.1 (of_decide_eq_true h.2)
  | .prefetch src off loc, _ => correct_prefetch src off loc

end LeanNative.Loop
