import LeanNative.Roadmap.Loop.MatmulPack

/-! # `matmulK`: one tile of 6 × 48 sums -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

/-- `f 0 + … + f (m - 1)`. -/
def sumTo (f : Nat → W32) : Nat → W32
  | 0 => 0
  | m + 1 => sumTo f m + f m

theorem sumTo_congr {f g : Nat → W32} {m : Nat} (h : ∀ k, k < m → f k = g k) : sumTo f m = sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, sumTo, ih fun k hk => h k (by omega), h m (by omega)]

theorem sumTo_add (f : Nat → W32) (a b : Nat) : sumTo f (a + b) = sumTo f a + sumTo (fun k => f (a + k)) b := by
  induction b with
  | zero => exact (BitVec.add_zero _).symm
  | succ b ih => rw [← Nat.add_assoc, sumTo, sumTo, ih, BitVec.add_assoc]

/-- Vector variable `x`. -/
def vg (s : St) (x : Nat) : Vector W32 16 := s.vars.get (.vec 16 .i32, x)

theorem vg_same (s : St) (x : Nat) (a : Vector W32 16) : vg (s.setVar (.vec 16 .i32, x) a) x = a := setVar_same _ _ _

theorem vg_ne (s : St) {x y : Nat} (a : Vector W32 16) (h : y ≠ x) : vg (s.setVar (.vec 16 .i32, x) a) y = vg s y :=
  setVar_ne (u := (.vec 16 .i32, y)) (v := (.vec 16 .i32, x)) s a fun e => h (Prod.mk.inj e).2

theorem Same.vec (s : St) (x : Nat) (a : Vector W32 16) : Same s (s.setVar (.vec 16 .i32, x) a) :=
  Same.set _ _ _ (by simp)

theorem Same.rfl {s : St} : Same s s := ⟨by rfl, by rfl, fun _ => by rfl⟩

theorem Same.sz {s t : St} (h : Same s t) (b : Nat) : (t.bufs.get b).size = (s.bufs.get b).size := by rw [h.bufs]

theorem fits {x y z z' : Nat} (e : z' = z) (h : y * 4 ≤ z) (h' : x ≤ y) : x * 4 ≤ z' := by omega

theorem acc_inj {i h i' h' : Nat} (a : h < 3) (b : h' < 3) (e : acc i h = acc i' h') : i = i' ∧ h = h' := by
  unfold acc at e; omega

/-- The sums of the tile are held in the vectors. -/
def Held (G : Nat → Nat → W32) (t : St) : Prop :=
  ∀ i h, i < 6 → h < 3 → vg t (acc i h) = L16 fun l => G i (16 * h + l)

/-! ## Load -/

theorem tileLoad_ok {inp : Nat → ByteArray} {s : St} {o : Nat → Nat}
    (ho : ∀ i h t, i < 6 → h < 3 → Same s t → EvN t.vars (cell i h) ((o i + 16 * h) * 4))
    (hz : ∀ i, i < 6 → (o i + 48) * 4 ≤ (s.bufs.get 3).size) :
    Same s ((block tileLoad).exec inp s) ∧
      Held (fun i j => rd .i32 (s.bufs.get 3) (o i + j)) ((block tileLoad).exec inp s) := by
  have key := range_rule (inp := inp) (s := s) (f := fun i => (List.range 3).flatMap fun h =>
      [.vload 16 .i32 (acc i h) (.priv 3) (cell i h)])
    (fun i t => Same s t ∧ ∀ i' h, i' < i → h < 3 → vg t (acc i' h) = L16 fun l => rd .i32 (s.bufs.get 3) (o i' + (16 * h + l))) 6
    ⟨Same.rfl, fun i' h hi => by omega⟩ ?_
  · rw [tileLoad]
    generalize (block _).exec inp s = t at key ⊢
    exact ⟨key.1, fun i h hi hh => key.2 i h hi hh⟩
  · intro i t hi ⟨T1, T2⟩
    have k := range_rule (inp := inp) (s := t) (f := fun h => [.vload 16 .i32 (acc i h) (.priv 3) (cell i h)])
      (fun m t => Same s t ∧ ∀ i' h, i' < i ∨ i' = i ∧ h < m → h < 3 →
        vg t (acc i' h) = L16 fun l => rd .i32 (s.bufs.get 3) (o i' + (16 * h + l))) 3
      ⟨T1, fun i' h hi hh => T2 i' h (by omega) hh⟩ ?_
    · generalize (block _).exec inp t = t' at k ⊢
      exact ⟨k.1, fun i' h hi hh => k.2 i' h (by omega) hh⟩
    · intro m t hm ⟨T1, T2⟩
      have z : (o i + 16 * m + 16) * 4 ≤ (t.bufs.get 3).size :=
        fits (T1.sz 3) (hz i hi) (by omega)
      have e := exec_vload (inp := inp) (s := t) (x := acc i m) (src := .priv 3) (ho i m t hi hm T1) z
      rw [exec_block_cons, e]
      refine ⟨T1.trans (Same.vec _ _ _), fun i' h hi' hh => ?_⟩
      by_cases x : i' = i ∧ h = m
      · obtain ⟨rfl, rfl⟩ := x
        refine (vg_same _ _ _).trans (L16_congr fun l _ => ?_)
        show rd .i32 (t.bufs.get 3) _ = _
        rw [T1.bufs, Nat.add_assoc]
      · refine (vg_ne t _ fun e => x (acc_inj hh hm e)).trans (T2 i' h (by omega) hh)

/-! ## One step of the sums -/

theorem eval_w {t : St} {x : Nat} {f : Nat → W32} (h : vg t x = L16 f) : (w x).eval t.vars = L16 f := h

theorem tileRow_ok {inp : Nat → ByteArray} {s : St} {i a : Nat} {G : Nat → Nat → W32} {B : Nat → W32} (hi : i < 6)
    (ha : EvN s.vars (q 32 + q 15 * c 4 + c i * q 35) (a * 4)) (hz : a * 4 + 4 ≤ (s.bufs.get 2).size)
    (hB : ∀ h, h < 3 → vg s (60 + h) = L16 fun l => B (16 * h + l)) (H : Held G s) :
    Same s ((block (tileRow i)).exec inp s) ∧
      (∀ h, h < 3 → vg ((block (tileRow i)).exec inp s) (60 + h) = L16 fun l => B (16 * h + l)) ∧
      Held (fun i' j => if i' = i then G i j + B j * rd .i32 (s.bufs.get 2) a else G i' j) ((block (tileRow i)).exec inp s) := by
  let x := rd .i32 (s.bufs.get 2) a
  let s1 := s.setVar (.int .i32, 40) x
  let s2 := s1.setVar (.vec 16 .i32, 59) (L16 fun _ => x)
  have e : (block (tileRow i)).exec inp s = (block ((List.range 3).flatMap fun h =>
      [.vset 16 .i32 (acc i h) (.bin .add (w (acc i h)) (.bin .mul (w (60 + h)) (w 59)))])).exec inp s2 := by
    rw [tileRow, exec_append]
    have l := exec_load (inp := inp) (s := s) (w := .i32) (x := 40) (src := .priv 2) ha hz
    rw [exec_block_cons, l]
    have v : (Exp.var (w := .i32) 40).eval s1.vars = x := setVar_same s (.int .i32, 40) x
    show (block _).exec inp (s1.setVar (.vec 16 .i32, 59) (Vector.replicate 16 ((Exp.var (w := .i32) 40).eval s1.vars))) = _
    rw [v]; rfl
  have S2 : Same s s2 := (Same.set s (.int .i32, 40) x (by simp)).trans (Same.vec _ _ _)
  have g : ∀ y, y ≠ 59 → vg s2 y = vg s y := fun y hy => (vg_ne _ _ hy).trans
    (setVar_ne (u := (.vec 16 .i32, y)) (v := (.int .i32, 40)) s x (by simp))
  rw [e]
  have key := range_rule (inp := inp) (s := s2) (f := fun h =>
      [.vset 16 .i32 (acc i h) (.bin .add (w (acc i h)) (.bin .mul (w (60 + h)) (w 59)))])
    (fun m t => (Same s t ∧ vg t 59 = L16 (fun _ => x) ∧ ∀ h, h < 3 → vg t (60 + h) = L16 fun l => B (16 * h + l)) ∧
      ∀ i' h, i' < 6 → h < 3 → vg t (acc i' h) = L16 fun l =>
        if i' = i ∧ h < m then G i (16 * h + l) + B (16 * h + l) * x else G i' (16 * h + l)) 3 ?_ ?_
  · refine ⟨key.1.1, key.1.2.2, fun i' h hi' hh => (key.2 i' h hi' hh).trans (L16_congr fun l _ => ?_)⟩
    by_cases d : i' = i
    · rw [ite_eq_left ⟨d, hh⟩]; exact (ite_eq_left d).symm
    · rw [ite_eq_right fun e => d e.1]; exact (ite_eq_right d).symm
  · refine ⟨⟨S2, vg_same _ _ _, fun h hh => (g _ (by omega)).trans (hB h hh)⟩, fun i' h hi' hh => ?_⟩
    refine ((g _ (by unfold acc; omega)).trans (H i' h hi' hh)).trans (L16_congr fun l _ => ?_)
    rw [ite_eq_right (by omega)]
  · intro m t hm ⟨⟨T1, T2, T3⟩, T4⟩
    have v : (VExp.bin .add (w (acc i m)) (.bin .mul (w (60 + m)) (w 59))).eval t.vars =
        L16 fun l => G i (16 * m + l) + B (16 * m + l) * x := by
      refine (eval_vbin (eval_w (T4 i m hi hm)) (eval_vbin (eval_w (T3 m hm)) (eval_w T2))).trans
        (L16_congr fun l _ => ?_)
      rw [ite_eq_right (by omega)]; rfl
    show (Same s (t.setVar (.vec 16 .i32, acc i m) (VExp.eval t.vars _)) ∧ _) ∧ _
    have E : (block [.vset 16 .i32 (acc i m) (.bin .add (w (acc i m)) (.bin .mul (w (60 + m)) (w 59)))]).exec inp t =
      t.setVar (.vec 16 .i32, acc i m) (L16 fun l => G i (16 * m + l) + B (16 * m + l) * x) :=
      congrArg (t.setVar (.vec 16 .i32, acc i m)) v
    rw [E, v]
    refine ⟨⟨T1.trans (Same.vec _ _ _), (vg_ne _ _ (by unfold acc; omega)).trans T2,
      fun h hh => (vg_ne _ _ (by unfold acc; omega)).trans (T3 h hh)⟩, fun i' h hi' hh => ?_⟩
    by_cases d : i' = i ∧ h = m
    · obtain ⟨rfl, rfl⟩ := d
      refine (vg_same _ _ _).trans (L16_congr fun l _ => ?_)
      rw [ite_eq_left (by omega)]
    · refine ((vg_ne _ _ fun e => d (acc_inj hh hm e)).trans (T4 i' h hi' hh)).trans (L16_congr fun l _ => ?_)
      by_cases d' : i' = i ∧ h < m
      · rw [ite_eq_left d', ite_eq_left (by omega)]
      · rw [ite_eq_right d', ite_eq_right (by omega)]

theorem tileStep_ok {inp : Nat → ByteArray} {s : St} {b : Nat} {a : Nat → Nat} {G : Nat → Nat → W32}
    (hb : ∀ h t, h < 3 → Same s t → EvN t.vars (q 33 + q 15 * c 192 + c (64 * h)) ((b + 16 * h) * 4))
    (ha : ∀ i t, i < 6 → Same s t → EvN t.vars (q 32 + q 15 * c 4 + c i * q 35) (a i * 4))
    (z1 : (b + 48) * 4 ≤ (s.bufs.get 1).size) (z2 : ∀ i, i < 6 → a i * 4 + 4 ≤ (s.bufs.get 2).size) (H : Held G s) :
    Same s ((block tileStep).exec inp s) ∧
      Held (fun i j => G i j + rd .i32 (s.bufs.get 1) (b + j) * rd .i32 (s.bufs.get 2) (a i)) ((block tileStep).exec inp s) := by
  have k1 := range_rule (inp := inp) (s := s) (f := fun h =>
      [.vload 16 .i32 (60 + h) (.priv 1) (q 33 + q 15 * c 192 + c (64 * h))])
    (fun m t => Same s t ∧ Held G t ∧ ∀ h, h < m → vg t (60 + h) = L16 fun l => rd .i32 (s.bufs.get 1) (b + (16 * h + l))) 3
    ⟨Same.rfl, H, fun h hh => by omega⟩ ?_
  · rw [tileStep, exec_append]
    generalize (block ((List.range 3).flatMap fun h =>
      [.vload 16 .i32 (60 + h) (.priv 1) (q 33 + q 15 * c 192 + c (64 * h))])).exec inp s = s1 at k1 ⊢
    obtain ⟨S1, H1, B1⟩ := k1
    have k2 := range_rule (inp := inp) (s := s1) (f := tileRow)
      (fun m t => Same s t ∧ (∀ h, h < 3 → vg t (60 + h) = L16 fun l => rd .i32 (s.bufs.get 1) (b + (16 * h + l))) ∧
        Held (fun i j => if i < m then G i j + rd .i32 (s.bufs.get 1) (b + j) * rd .i32 (s.bufs.get 2) (a i) else G i j) t) 6
      ⟨S1, B1, fun i h hi hh => (H1 i h hi hh).trans (L16_congr fun l _ => (ite_eq_right (Nat.not_lt_zero i)).symm)⟩ ?_
    · refine ⟨k2.1, fun i h hi hh => (k2.2.2 i h hi hh).trans (L16_congr fun l _ => ?_)⟩
      exact ite_eq_left hi
    · intro m t hm ⟨T1, T2, T3⟩
      obtain ⟨r1, r2, r3⟩ := tileRow_ok (inp := inp) (B := fun j => rd .i32 (s.bufs.get 1) (b + j)) hm (ha m t hm T1)
        (by have := T1.sz 2; have := z2 m hm; omega) T2 T3
      refine ⟨T1.trans r1, r2, fun i h hi hh => (r3 i h hi hh).trans (L16_congr fun l _ => ?_)⟩
      by_cases d : i = m
      · subst d
        show (if i = i then (if i < i then _ else _) + _ else _) = _
        rw [ite_eq_left (Eq.refl i), ite_eq_right (Nat.lt_irrefl i), T1.bufs]
        exact (ite_eq_left (Nat.lt_succ_self i)).symm
      · show (if i = m then _ else if i < m then _ else _) = _
        rw [ite_eq_right d]
        by_cases d' : i < m
        · rw [ite_eq_left d']; exact (ite_eq_left (Nat.lt_succ_of_lt d')).symm
        · rw [ite_eq_right d']; exact (ite_eq_right (by omega)).symm
  · intro m t hm ⟨T1, T2, T3⟩
    have e := exec_vload (inp := inp) (s := t) (x := 60 + m) (src := .priv 1) (hb m t hm T1)
      (fits (T1.sz 1) z1 (by omega))
    rw [exec_block_cons, e]
    refine ⟨T1.trans (Same.vec _ _ _), fun i h hi hh => (vg_ne _ _ (by unfold acc; omega)).trans (T2 i h hi hh), fun h hh => ?_⟩
    by_cases d : h = m
    · subst d
      refine (vg_same _ _ _).trans (L16_congr fun l _ => ?_)
      show rd .i32 (t.bufs.get 1) _ = _
      rw [T1.bufs, Nat.add_assoc]
    · exact (vg_ne _ _ (by omega)).trans (T3 h (by omega))

/-! ## Store -/

/-- `t` is `s` but for vectors, narrow words and buffer 3. -/
structure Same3 (s t : St) : Prop where
  ok : t.ok = s.ok
  rg : ∀ i, rg t i = rg s i
  vg : ∀ x, vg t x = vg s x
  size : (t.bufs.get 3).size = (s.bufs.get 3).size

theorem tileStore_ok {inp : Nat → ByteArray} {s : St} {o : Nat → Nat} {G : Nat → Nat → W32}
    (ho : ∀ i h t, i < 6 → h < 3 → (∀ r, rg t r = rg s r) → EvN t.vars (cell i h) ((o i + 16 * h) * 4))
    (hz : ∀ i, i < 6 → (o i + 48) * 4 ≤ (s.bufs.get 3).size)
    (hd : ∀ i i' j j', i < 6 → i' < 6 → j < 48 → j' < 48 → o i + j = o i' + j' → i = i' ∧ j = j') (H : Held G s) :
    ((block tileStore).exec inp s).ok = s.ok ∧
      (∀ i j, i < 6 → j < 48 → rd .i32 (((block tileStore).exec inp s).bufs.get 3) (o i + j) = G i j) ∧
      ∀ x, (∀ i j, i < 6 → j < 48 → x ≠ o i + j) →
        rd .i32 (((block tileStore).exec inp s).bufs.get 3) x = rd .i32 (s.bufs.get 3) x := by
  have key := range_rule (inp := inp) (s := s) (f := fun i => (List.range 3).flatMap fun h =>
      [.vstore 16 .i32 3 (cell i h) (w (acc i h))])
    (fun i t => Same3 s t ∧ (∀ i' j, i' < i → j < 48 → rd .i32 (t.bufs.get 3) (o i' + j) = G i' j) ∧
      ∀ x, (∀ i j, i < 6 → j < 48 → x ≠ o i + j) → rd .i32 (t.bufs.get 3) x = rd .i32 (s.bufs.get 3) x) 6
    ⟨⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩, fun i' h hi => by omega, fun _ _ => rfl⟩ ?_
  · exact ⟨key.1.ok, key.2⟩
  · intro i t hi ⟨T1, T2, T3⟩
    have k := range_rule (inp := inp) (s := t) (f := fun h => [.vstore 16 .i32 3 (cell i h) (w (acc i h))])
      (fun m t => Same3 s t ∧ (∀ i' j, i' < i ∨ i' = i ∧ j < 16 * m → i' < 6 → j < 48 → rd .i32 (t.bufs.get 3) (o i' + j) = G i' j) ∧
        ∀ x, (∀ i j, i < 6 → j < 48 → x ≠ o i + j) → rd .i32 (t.bufs.get 3) x = rd .i32 (s.bufs.get 3) x) 3
      ⟨T1, fun i' j hi _ hj => T2 i' j (by omega) hj, T3⟩ ?_
    · exact ⟨k.1, fun i' j hi' hj => k.2.1 i' j (by omega) (by omega) hj, k.2.2⟩
    · intro m t hm ⟨T1, T2, T3⟩
      have z : (o i + 16 * m + 16) * 4 ≤ (t.bufs.get 3).size := fits T1.size (hz i hi) (by omega)
      have e := exec_vstore (inp := inp) (s := t) (ho i m t hi hm T1.rg)
        (eval_w ((T1.vg _).trans (H i m hi hm))) z
      rw [exec_block_cons, e]
      refine ⟨⟨T1.ok, T1.rg, T1.vg, (size_putV z).trans T1.size⟩, fun i' j d hi' hj => (rd_putV z _).trans ?_,
        fun x hx => (rd_putV z _).trans ?_⟩
      · by_cases d' : i' = i ∧ 16 * m ≤ j ∧ j < 16 * m + 16
        · obtain ⟨rfl, d'⟩ := d'
          rw [ite_eq_left (by omega)]; exact congrArg (G i') (by omega)
        · rw [ite_eq_right fun h => ?_]
          · exact T2 i' j (by omega) hi' hj
          · have := hd i' i j (o i' + j - o i) hi' hi hj (by omega) (by omega)
            omega
      · rw [ite_eq_right fun h => ?_]
        · exact T3 x hx
        · exact hx i (x - o i) hi (by omega) (by omega)

end LeanNative.Loop.E3
