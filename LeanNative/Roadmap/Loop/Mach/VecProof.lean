import LeanNative.Roadmap.Loop.Mach.ExpProof

/-! # The code of a vector expression computes its value -/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

/-! ## Shapes -/

theorem shape_cases {n : Nat} {w : IntWidth} (h : shape n w = true) :
    n = 4 ∧ w = .i32 ∨ n = 2 ∧ w = .i64 ∨ n = 4 ∧ w = .i1 ∨ n = 2 ∧ w = .i1 := by
  simp only [shape, wide, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | ⟨h | h, h'⟩ <;> simp [*]

theorem wide_cases {n : Nat} {w : IntWidth} (h : wide n w = true) : n = 4 ∧ w = .i32 ∨ n = 2 ∧ w = .i64 := by
  simpa [wide] using h

/-- The number of lanes is 2 or 4. -/
theorem shape_lanes {n : Nat} {w : IntWidth} (h : shape n w = true) : n = 4 ∨ n = 2 := by
  rcases shape_cases h with h | h | h | h <;> simp [h]

theorem lanes_full {n : Nat} (h : n = 4 ∨ n = 2) : n * (128 / n) = 128 := by
  rcases h with rfl | rfl <;> rfl

theorem rep_lane {n : Nat} {w : IntWidth} (hn : n = 4 ∨ n = 2) (a : Vector (BitVec w.bits) n) {i : Nat}
    (hi : i < n) : laneAt (128 / n) (rep a) i = (a[i]).signExtend (128 / n) := by
  rw [rep, laneAt_vec]
  · simp [Array.getD_eq_getD_getElem?, hi]
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (by rw [lanes_full hn]; exact Nat.le_refl _)

/-- A vector register is known by its lanes. -/
theorem eq_rep {n : Nat} {w : IntWidth} (hn : n = 4 ∨ n = 2) {v : BitVec 128} {a : Vector (BitVec w.bits) n}
    (h : ∀ i (hi : i < n), laneAt (128 / n) v i = (a[i]).signExtend (128 / n)) : v = rep a :=
  lanes_ext (lanes_full hn) fun i hi => (h i hi).trans (rep_lane hn a hi).symm

theorem vec_rep {n : Nat} {w : IntWidth} (hn : n = 4 ∨ n = 2) {f : Nat → BitVec (128 / n)}
    {a : Vector (BitVec w.bits) n} (h : ∀ i (hi : i < n), f i = (a[i]).signExtend (128 / n)) :
    vec (128 / n) f = rep a :=
  eq_rep hn fun i hi => by
    rw [laneAt_vec, h i hi]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (by rw [lanes_full hn]; exact Nat.le_refl _)

/-! ## Lanes -/

theorem laneAt_and (k : Nat) (a b : BitVec 128) (i : Nat) :
    laneAt k (a &&& b) i = laneAt k a i &&& laneAt k b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [laneAt, hj]

theorem laneAt_or (k : Nat) (a b : BitVec 128) (i : Nat) :
    laneAt k (a ||| b) i = laneAt k a i ||| laneAt k b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [laneAt, hj]

theorem laneAt_not {k i : Nat} (a : BitVec 128) (h : (i + 1) * k ≤ 128) :
    laneAt k (~~~a) i = ~~~laneAt k a i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Nat.add_mul] at h
  simp [laneAt, hj, show i * k + j < 128 by omega]

theorem blend_lane {k i : Nat} (h : (i + 1) * k ≤ 128) (a b c : BitVec 128) {p : Bool}
    (hc : laneAt k c i = mask k p) :
    laneAt k ((a &&& c) ||| (b &&& ~~~c)) i = if p then laneAt k a i else laneAt k b i := by
  rw [laneAt_or, laneAt_and, laneAt_and, laneAt_not _ h, hc]
  cases p <;> simp [mask]

/-- Lanes of the window from lane `s` on. -/
theorem ext_lane {k n s i : Nat} (hn : n * k = 128) (hk : 8 ∣ k) (hi : i < n)
    (a b : BitVec 128) : laneAt k (((b ++ a) >>> (8 * (s * k / 8))).setWidth 128) i =
      if s + i < n then laneAt k a (s + i) else laneAt k b (s + i - n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : (i + 1) * k ≤ 128 := hn ▸ Nat.mul_le_mul_right k hi
  rw [Nat.add_mul] at h1
  have h2 : 8 * (s * k / 8) = s * k := Nat.mul_div_cancel' (Nat.dvd_trans hk (Nat.dvd_mul_left k s))
  rw [laneAt, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h2,
    BitVec.getLsbD_append]
  have h3 : s * k + (i * k + j) = (s + i) * k + j := by rw [Nat.add_mul]; omega
  rw [h3]
  by_cases h : s + i < n
  · have h4 := Nat.mul_le_mul_right k h
    rw [hn, Nat.succ_mul] at h4
    simp [laneAt, hj, h, show i * k + j < 128 by omega, show (s + i) * k + j < 128 by omega]
  · have h4 := Nat.mul_le_mul_right k (Nat.le_of_not_lt h)
    rw [hn] at h4
    have h5 : (s + i - n) * k = (s + i) * k - 128 := by rw [Nat.sub_mul, hn]
    simp [laneAt, hj, h, show i * k + j < 128 by omega, show ¬ (s + i) * k + j < 128 by omega, h5,
      show (s + i) * k + j - 128 = (s + i) * k - 128 + j by omega]

/-! ## Operations on extended lanes -/

theorem cmp_lane {n : Nat} {w : IntWidth} (h : shape n w = true) (op : CmpOp) (x y : BitVec w.bits) :
    op.eval (x.signExtend (128 / n)) (y.signExtend (128 / n)) = op.eval x y := by
  rcases shape_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congr (congrArg _ (BitVec.signExtend_eq x)) (BitVec.signExtend_eq y)
  · exact congr (congrArg _ (BitVec.signExtend_eq x)) (BitVec.signExtend_eq y)
  · revert x y; cases op <;> decide
  · revert x y; cases op <;> decide

theorem bin_lane {n : Nat} {w : IntWidth} (h : shape n w = true) {op : VBin}
    (ho : (op == .and_ || op == .or_ || op == .xor || (op == .add || op == .sub) && wide n w) = true)
    (x y : BitVec w.bits) :
    op.eval (x.signExtend (128 / n)) (y.signExtend (128 / n)) = (op.eval x y).signExtend (128 / n) := by
  rcases shape_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (congr (congrArg _ (BitVec.signExtend_eq x)) (BitVec.signExtend_eq y)).trans (BitVec.signExtend_eq _).symm
  · exact (congr (congrArg _ (BitVec.signExtend_eq x)) (BitVec.signExtend_eq y)).trans (BitVec.signExtend_eq _).symm
  · revert x y ho; cases op <;> decide
  · revert x y ho; cases op <;> decide

theorem mask_lane {n : Nat} (hn : n = 4 ∨ n = 2) (p : Bool) :
    mask (128 / n) p = (if p then 1#1 else 0#1).signExtend (128 / n) := by
  rcases hn with rfl | rfl <;> cases p <;> decide

theorem mask_zero {n : Nat} (hn : n = 4 ∨ n = 2) (c : BitVec 1) :
    c.signExtend (128 / n) = 0 ↔ ¬ (c == 1#1) = true := by
  rcases hn with rfl | rfl <;> revert c <;> decide

theorem splat_lane {n : Nat} {w : IntWidth} (h : shape n w = true) (x : BitVec w.bits) :
    (if w = .i1 then 0 - x.setWidth 64 else x.setWidth 64).setWidth (128 / n) = x.signExtend (128 / n) := by
  rcases shape_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (BitVec.setWidth_setWidth_of_le x (by decide)).trans ((BitVec.setWidth_eq x).trans (BitVec.signExtend_eq x).symm)
  · exact (BitVec.setWidth_eq _).trans ((BitVec.setWidth_eq x).trans (BitVec.signExtend_eq x).symm)
  · revert x; decide
  · revert x; decide

theorem kept_rep {n : Nat} {w : IntWidth} (hn : n = 4 ∨ n = 2) (c : Vector (BitVec 1) n)
    (a : Vector (BitVec w.bits) n) : kept (128 / n) (rep (w := .i1) c) (rep a) =
      (keptLanes c a).map (·.signExtend (128 / n)) := by
  have h1 : 128 / (128 / n) = n := by rcases hn with rfl | rfl <;> rfl
  have h2 : List.range n = (List.finRange n).map (·.val) := List.ext_getElem (by simp) (by simp)
  unfold keptLanes
  rw [kept, h1, h2, List.filterMap_map,
    List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun i => ?_)
  have hc : laneAt (128 / n) (rep (w := .i1) c) i = (c[i]).signExtend (128 / n) := rep_lane hn (w := .i1) c i.isLt
  simp only [Function.comp, rep_lane hn a i.isLt, hc]
  by_cases h : (c[i] == 1#1) = true
  · refine (ite_eq_right ((not_congr (mask_zero hn _)).2 fun h' => h' h)).trans ?_
    rw [ite_eq_left h]; rfl
  · refine (ite_eq_left ((mask_zero hn _).2 h)).trans ?_
    rw [ite_eq_right h]; rfl

/-! ## The effect of the code -/

/-- Code that sets any `tmp`, and `vtmp k` or later ones, and does not load. -/
inductive VPure (k : Nat) : VInstr → Prop
  | word {i : VInstr} (h : Pure 0 i) : VPure k i
  | vec {j : Nat} {r : VRhs VR} (h : k ≤ j) (hr : ∀ rd wr s, r.Ok rd wr s) : VPure k (.vset (.vtmp j) r)

theorem VPure.mono {n m : Nat} {i : VInstr} (h : VPure m i) (hn : n ≤ m) : VPure n i := by
  cases h with
  | word h => exact .word h
  | vec h hr => exact .vec (Nat.le_trans hn h) hr

structure VTmp (k : Nat) (s t : VSt) : Prop where
  x : ∀ r, (∀ j, r ≠ .tmp j) → t.x r = s.x r
  v : ∀ r, (∀ j, k ≤ j → r ≠ .vtmp j) → t.v r = s.v r
  m : t.m = s.m

theorem VTmp.refl (k : Nat) (s : VSt) : VTmp k s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem VTmp.trans {k : Nat} {s t u : VSt} (h : VTmp k s t) (h' : VTmp k t u) : VTmp k s u :=
  ⟨fun r hr => (h'.x r hr).trans (h.x r hr), fun r hr => (h'.v r hr).trans (h.v r hr), h'.m.trans h.m⟩

theorem vpure_tmp {k : Nat} : ∀ (is : List VInstr) (s : VSt), (∀ i ∈ is, VPure k i) →
    VTmp k s (execL s is)
  | [], s, _ => .refl k s
  | i :: is, s, h => by
    refine VTmp.trans ?_ (vpure_tmp is (i.exec s) fun j hj => h j (by simp [hj]))
    cases h i (by simp) with
    | word h =>
      obtain ⟨_, _⟩ := h
      exact ⟨fun r hr => upd_ne _ _ (hr _), fun _ _ => rfl, rfl⟩
    | vec h' _ => exact ⟨fun _ _ => rfl, fun r hr => upd_ne _ _ (hr _ h'), rfl⟩

theorem vpure_runs {k : Nat} {rd wr : BitVec 64 → Prop} : ∀ (is : List VInstr) (s : VSt),
    (∀ i ∈ is, VPure k i) → Runs rd wr (block is) s (execL s is)
  | [], _, _ => .skip
  | i :: is, s, h => by
    refine .seq (.ins ?_) (vpure_runs is (i.exec s) fun j hj => h j (by simp [hj]))
    cases h i (by simp) with
    | word h => obtain ⟨_, hr⟩ := h; exact hr _ _ _
    | vec _ hr => exact hr _ _ _

theorem Rel.vtmp {lv : Lv} {env : Env} {k : Nat} {s t : VSt} (h : Rel lv env s) (ht : VTmp k s t) :
    Rel lv env t :=
  ⟨fun w i hw => (ht.x _ (by intro j; simp [nm])).trans (h.x w i hw),
    fun n w i => (ht.v _ (by simp)).trans (h.v n w i)⟩

/-- What is known of the code `is` for the vector `v` in register `r`: a variable or `vtmp k`. -/
structure VGood (k : Nat) (s : VSt) (is : List VInstr) (r : VR) (v : BitVec 128) : Prop where
  pure : ∀ i ∈ is, VPure k i
  val : (execL s is).v r = v
  low : ∀ j, r = .vtmp j → j = k

theorem VGood.tmp {k : Nat} {s : VSt} {is : List VInstr} {r : VR} {v : BitVec 128} (h : VGood k s is r v) :
    VTmp k s (execL s is) := vpure_tmp is s h.pure

/-- Code for one operand, then for a second one with later temporaries. -/
theorem VGood.pair {k m : Nat} {s : VSt} {is js : List VInstr} {o p : VR} {x y : BitVec 128}
    (h : VGood k s is o x) (hm : k < m) (h' : VGood m (execL s is) js p y) :
    (∀ i ∈ is ++ js, VPure k i) ∧ (execL s (is ++ js)).v o = x ∧ (execL s (is ++ js)).v p = y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_append]
    rintro i (hi | hi)
    · exact h.pure i hi
    · exact (h'.pure i hi).mono (by omega)
  · rw [execL_append, h'.tmp.v o (fun j hj e => absurd (h.low j e) (by omega)), h.val]
  · rw [execL_append, h'.val]

/-- One more instruction, which sets `vtmp k`. -/
theorem VGood.last {k : Nat} {s : VSt} {is : List VInstr} {r : VRhs VR} {v : BitVec 128}
    (hp : ∀ i ∈ is, VPure k i) (hr : ∀ rd wr s, r.Ok rd wr s) (hv : r.eval (execL s is) = v) :
    VGood k s (is ++ [.vset (.vtmp k) r]) (.vtmp k) v := by
  refine ⟨?_, ?_, fun j h => by simpa using h.symm⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro i (hi | rfl)
    · exact hp i hi
    · exact .vec (Nat.le_refl k) hr
  · rw [execL_append]
    simp only [execL, Instr.exec, upd_same, hv]

theorem vexpSup_shape : {n : Nat} → {w : IntWidth} → (e : VExp n w) → vexpSup e = true → shape n w = true
  | _, _, .splat _, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact h.1
  | _, _, .var _, h => h
  | _, _, .bin _ a _, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact vexpSup_shape a h.1.1
  | _, _, .sel _ _ _ t _, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact vexpSup_shape t h.1.2
  | n, _, .shuffle (m := m) _ a _, h => by
    simp only [vexpSup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h⟩, _⟩, _⟩ := h
    exact vexpSup_shape a h
  | _, _, .compress _ v, h => by simp only [vexpSup, Bool.and_eq_true] at h; exact vexpSup_shape v h.2

theorem lane_fits {n i : Nat} (hn : n = 4 ∨ n = 2) (hi : i < n) : (i + 1) * (128 / n) ≤ 128 :=
  Nat.le_trans (Nat.mul_le_mul_right _ hi) (by rw [lanes_full hn]; exact Nat.le_refl _)

theorem rotation_spec {n s : Nat} {idx : List Nat} (h : rotation n idx = some s) (hn : 0 < n) :
    s < n ∧ ∀ i, i < n → maskAt idx n i = (s + i) % n := by
  unfold rotation at h
  split at h
  · next ha =>
    cases h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at ha
    refine ⟨?_, ha⟩
    rw [ha 0 hn]; exact Nat.mod_lt _ hn
  · cases h

theorem window_spec {n s : Nat} {idx : List Nat} (h : window n idx = some s) (hn : 0 < n) :
    ∀ i, i < n → maskAt idx n i = s + i ∧ s + i < 2 * n := by
  unfold window at h
  split at h
  · next ha =>
    cases h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at ha
    refine fun i hi => ⟨ha i hi, ?_⟩
    rw [← ha i hi]; exact Nat.mod_lt _ (by omega)
  · cases h

/-- Lane `j` of two vectors, one after the other. -/
theorem append_getD {α : Type} {n : Nat} (a b : Vector α n) (z : α) {j : Nat} (hj : j < 2 * n) :
    (a ++ b).toArray.getD j z = if h : j < n then a[j] else b[j - n]'(by omega) := by
  have : j < n + n := by omega
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem this,
    Option.getD_some, Vector.getElem_append]

theorem isMask_spec {n : Nat} {w : IntWidth} {t e : VExp n w} (h : isMask t e = true) (env : Env) :
    w = .i1 ∧ ∀ i (hi : i < n), ((t.eval env)[i]).toNat = 1 ∧ ((e.eval env)[i]).toNat = 0 := by
  unfold isMask at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, fun i hi => by simp [VExp.eval, Exp.eval, IntWidth.bits]⟩
  · cases h

theorem compVExp_spec (lv : Lv) (env : Env) : {n : Nat} → {w : IntWidth} → (e : VExp n w) →
    vexpSup e = true → ∀ (k : Nat) (s : VSt), Rel lv env s →
      VGood k s (compVExp lv e k).1 (compVExp lv e k).2 (rep (e.eval env))
  | n, w, .splat e, h, k, s, hr => by
    simp only [vexpSup, Bool.and_eq_true] at h
    have hn := shape_lanes h.1
    obtain ⟨g, _⟩ := compOpd_spec lv env e h.2 0 s hr
    have hp : ∀ i ∈ (compOpd lv e 0).1, VPure k i := fun i hi => .word (g.pure i hi)
    have hl := splat_lane h.1 (e.eval env)
    simp only [compVExp]
    split
    · next hw =>
      rw [ite_eq_left hw] at hl
      rw [show ∀ a b : VInstr, (compOpd lv e 0).1 ++ [a, b] = ((compOpd lv e 0).1 ++ [a]) ++ [b] by simp]
      refine VGood.last ?_ (fun _ _ _ => trivial) ?_
      · simp only [List.mem_append, List.mem_singleton]
        rintro i (hi | rfl)
        · exact hp i hi
        · exact .word ⟨Nat.le_refl 0, fun _ _ _ => trivial⟩
      · rw [execL_append]
        simp only [execL, Instr.exec, VRhs.eval, Opd.eval_reg, upd_same, Rhs.eval, BinOp.eval, g.val]
        exact vec_rep hn fun i hi => by simpa [VExp.eval, Opd.eval] using hl
    · next hw =>
      rw [ite_eq_right hw] at hl
      refine VGood.last hp (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, g.val]
      exact vec_rep hn fun i hi => by simpa [VExp.eval] using hl
  | n, w, .var i, h, k, s, hr => ⟨by simp [compVExp], hr.v n w i, by simp [compVExp]⟩
  | n, w, .bin op a b, h, k, s, hr => by
    have hs := vexpSup_shape _ h
    simp only [vexpSup, Bool.and_eq_true] at h
    have hn := shape_lanes hs
    have ga := compVExp_spec lv env a h.1.1 k s hr
    have gb := compVExp_spec lv env b h.1.2 (k + 1) _ (hr.vtmp ga.tmp)
    obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
    simp only [compVExp]
    rw [← List.append_assoc]
    refine VGood.last hp (fun _ _ _ => trivial) ?_
    simp only [VRhs.eval, ea, eb]
    refine vec_rep hn fun i hi => ?_
    rw [rep_lane hn _ hi, rep_lane hn _ hi, bin_lane hs h.2]
    simp [VExp.eval]
  | n, w, .sel (w' := w') op a b t e, h, k, s, hr => by
    have hs := vexpSup_shape _ h
    simp only [vexpSup, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hs' := vexpSup_shape a h1
    have hn := shape_lanes hs
    have ga := compVExp_spec lv env a h1 k s hr
    have gb := compVExp_spec lv env b h2 (k + 1) _ (hr.vtmp ga.tmp)
    obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
    have gc := VGood.last (s := s) (r := .cmp (128 / n) op (compVExp lv a k).2 (compVExp lv b (k + 1)).2) hp
      (fun _ _ _ => trivial) rfl
    simp only [VRhs.eval, ea, eb] at gc
    have lane : ∀ i (hi : i < n), laneAt (128 / n) (vec (128 / n) fun i => mask (128 / n)
        (op.eval (laneAt (128 / n) (rep (a.eval env)) i) (laneAt (128 / n) (rep (b.eval env)) i))) i =
        mask (128 / n) (op.eval (a.eval env)[i] (b.eval env)[i]) := by
      intro i hi
      rw [laneAt_vec _ (lane_fits hn hi), rep_lane hn _ hi, rep_lane hn _ hi, cmp_lane hs']
    simp only [compVExp]
    split
    · next hm =>
      obtain ⟨rfl, ho⟩ := isMask_spec hm env
      rw [← List.append_assoc]
      rw [show rep (VExp.eval env (.sel op a b t e)) = _ from (eq_rep hn fun i hi => ?_).symm]
      · exact gc
      · rw [lane i hi, mask_lane hn]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [VExp.eval, Vector.getElem_ofFn, Fin.getElem_fin]
        cases op.eval (a.eval env)[i] (b.eval env)[i]
        · exact (ho i hi).2.symm
        · exact (ho i hi).1.symm
    · have hrc := hr.vtmp gc.tmp
      have gt := compVExp_spec lv env t h3 (k + 1) _ hrc
      have ge := compVExp_spec lv env e h4 (k + 2) _ (hrc.vtmp gt.tmp)
      obtain ⟨hq, et, ee⟩ := gt.pair (Nat.lt_succ_self _) ge
      have ec : ∀ q, (execL q ((compVExp lv t (k + 1)).1 ++ (compVExp lv e (k + 2)).1)).v (.vtmp k) =
          q.v (.vtmp k) := fun q => (vpure_tmp _ q hq).v _ fun j hj => by
        simp only [ne_eq, VR.vtmp.injEq]; omega
      have hv := gc.val
      rw [show ∀ (c : VInstr) (z : List VInstr), (compVExp lv a k).1 ++ ((compVExp lv b (k + 1)).1 ++ c ::
          ((compVExp lv t (k + 1)).1 ++ ((compVExp lv e (k + 2)).1 ++ z))) =
          (((compVExp lv a k).1 ++ (compVExp lv b (k + 1)).1 ++ [c]) ++
            ((compVExp lv t (k + 1)).1 ++ (compVExp lv e (k + 2)).1)) ++ z by simp]
      refine VGood.last ?_ (fun _ _ _ => trivial) ?_
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · exact gc.pure i hi
        · exact (hq i hi).mono (by omega)
      · rw [execL_append]
        simp only [VRhs.eval, et, ee, ec, hv]
        refine eq_rep hn fun i hi => ?_
        rw [blend_lane (lane_fits hn hi) _ _ _ (lane i hi), rep_lane hn _ hi, rep_lane hn _ hi]
        simp only [VExp.eval, Vector.getElem_ofFn, Fin.getElem_fin]
        cases op.eval (a.eval env)[i] (b.eval env)[i] <;> rfl
  | n, w, .shuffle (m := m) idx a b, h, k, s, hr => by
    simp only [vexpSup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    have hn := shape_lanes (vexpSup_shape a h1)
    have hpos : 0 < m := by omega
    have h8 : 8 ∣ 128 / m := by rcases hn with rfl | rfl <;> decide
    have ga := compVExp_spec lv env a h1 k s hr
    simp only [compVExp]
    split
    · next s0 hrot =>
      obtain ⟨hlt, hi0⟩ := rotation_spec hrot hpos
      refine VGood.last ga.pure (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, ga.val]
      refine eq_rep hn fun i hi => ?_
      rw [ext_lane (lanes_full hn) h8 hi]
      simp only [VExp.eval, Vector.getElem_ofFn]
      have hy : (s0 + i) % m < m := Nat.mod_lt _ hpos
      rw [hi0 i hi, append_getD _ _ _ (by omega)]
      simp only [hy, dite_true]
      split
      · next hh => rw [rep_lane hn _ hh]; simp only [Nat.mod_eq_of_lt hh]
      · next hh =>
        rw [rep_lane hn _ (by omega)]
        simp only [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hh), Nat.mod_eq_of_lt (show s0 + i - m < m by omega)]
    · next hrot =>
      rw [hrot] at h3
      simp only [Option.isSome_none, Bool.false_or, Option.isSome_iff_exists] at h3
      obtain ⟨s0, hw⟩ := h3
      have hi0 := window_spec hw hpos
      have gb := compVExp_spec lv env b h2 (k + 1) _ (hr.vtmp ga.tmp)
      obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
      rw [← List.append_assoc]
      refine VGood.last hp (fun _ _ _ => trivial) ?_
      simp only [VRhs.eval, ea, eb, hw, Option.getD_some]
      refine eq_rep hn fun i hi => ?_
      obtain ⟨hx, hy⟩ := hi0 i hi
      rw [ext_lane (lanes_full hn) h8 hi]
      simp only [VExp.eval, Vector.getElem_ofFn]
      rw [hx, append_getD _ _ _ hy]
      split
      · next hh => rw [rep_lane hn _ hh]
      · next hh => rw [rep_lane hn _ (by omega)]
  | n, w, .compress c v, h, k, s, hr => by
    have hs := vexpSup_shape _ h
    simp only [vexpSup, Bool.and_eq_true] at h
    have hn := shape_lanes hs
    have ga := compVExp_spec lv env c h.1 k s hr
    have gb := compVExp_spec lv env v h.2 (k + 1) _ (hr.vtmp ga.tmp)
    obtain ⟨hp, ea, eb⟩ := ga.pair (Nat.lt_succ_self k) gb
    simp only [compVExp]
    rw [← List.append_assoc]
    refine VGood.last hp (fun _ _ _ => trivial) ?_
    simp only [VRhs.eval, ea, eb]
    have hk : kept (128 / n) (rep (c.eval env)) (rep (v.eval env)) = _ := kept_rep hn (c.eval env) (v.eval env)
    rw [hk]
    refine vec_rep hn fun i hi => ?_
    simp only [VExp.eval, pack, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (keptLanes (c.eval env) (v.eval env))[i]?
    · simp [BitVec.signExtend]
    · rfl

end LeanNative.Loop.Mach
