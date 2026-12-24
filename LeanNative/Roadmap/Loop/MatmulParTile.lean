import LeanNative.Roadmap.Loop.MatmulParPack

/-! # The matrix product on several threads: rounds that make blocks of 128 × 128 sums -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

theorem accP_inj {i h i' h' : Nat} (a : h < 2) (b : h' < 2) (e : accP i h = accP i' h') : i = i' ∧ h = h' := by
  unfold accP at e; omega

/-- The sums of the tile are held in the vectors. -/
def HeldP (G : Nat → Nat → W32) (t : St) : Prop :=
  ∀ i h, i < 8 → h < 2 → vg t (accP i h) = L16 fun l => G i (16 * h + l)

/-! ## Load -/

theorem loadP_ok {inp : Nat → ByteArray} {s : St} {o : Nat → Nat}
    (ho : ∀ i h t, i < 8 → h < 2 → Same s t → EvN t.vars (cellP i h) ((o i + 16 * h) * 4))
    (hz : ∀ i, i < 8 → (o i + 32) * 4 ≤ (s.bufs.get 0).size) :
    Same s ((block loadP).exec inp s) ∧
      HeldP (fun i j => rd .i32 (s.bufs.get 0) (o i + j)) ((block loadP).exec inp s) := by
  have key := range_rule (inp := inp) (s := s) (f := fun i => (List.range 2).flatMap fun h =>
      [.vload 16 .i32 (accP i h) (.priv 0) (cellP i h)])
    (fun i t => Same s t ∧ ∀ i' h, i' < i → h < 2 → vg t (accP i' h) = L16 fun l => rd .i32 (s.bufs.get 0) (o i' + (16 * h + l))) 8
    ⟨Same.rfl, fun i' h hi => by omega⟩ ?_
  · rw [loadP]
    generalize (block _).exec inp s = t at key ⊢
    exact ⟨key.1, fun i h hi hh => key.2 i h hi hh⟩
  · intro i t hi ⟨T1, T2⟩
    have k := range_rule (inp := inp) (s := t) (f := fun h => [.vload 16 .i32 (accP i h) (.priv 0) (cellP i h)])
      (fun m t => Same s t ∧ ∀ i' h, i' < i ∨ i' = i ∧ h < m → h < 2 →
        vg t (accP i' h) = L16 fun l => rd .i32 (s.bufs.get 0) (o i' + (16 * h + l))) 2
      ⟨T1, fun i' h hi hh => T2 i' h (by omega) hh⟩ ?_
    · generalize (block _).exec inp t = t' at k ⊢
      exact ⟨k.1, fun i' h hi hh => k.2 i' h (by omega) hh⟩
    · intro m t hm ⟨T1, T2⟩
      have z : (o i + 16 * m + 16) * 4 ≤ (t.bufs.get 0).size :=
        fits (T1.sz 0) (hz i hi) (by omega)
      have e := exec_vload (inp := inp) (s := t) (x := accP i m) (src := .priv 0) (ho i m t hi hm T1) z
      rw [exec_block_cons, e]
      refine ⟨T1.trans (Same.vec _ _ _), fun i' h hi' hh => ?_⟩
      by_cases x : i' = i ∧ h = m
      · obtain ⟨rfl, rfl⟩ := x
        refine (vg_same _ _ _).trans (L16_congr fun l _ => ?_)
        show rd .i32 (t.bufs.get 0) _ = _
        rw [T1.bufs, Nat.add_assoc]
      · refine (vg_ne t _ fun e => x (accP_inj hh hm e)).trans (T2 i' h (by omega) hh)

/-! ## One step of the sums -/

theorem rowP_ok {inp : Nat → ByteArray} {s : St} {i a : Nat} {G : Nat → Nat → W32} {B : Nat → W32} (hi : i < 8)
    (ha : EvN s.vars (q 32 + q 15 * c 32 + c (4 * i)) (a * 4)) (hz : a * 4 + 4 ≤ (inp 4).size)
    (hB : ∀ h, h < 2 → vg s (60 + h) = L16 fun l => B (16 * h + l)) (H : HeldP G s) :
    Same s ((block (rowP i)).exec inp s) ∧
      (∀ h, h < 2 → vg ((block (rowP i)).exec inp s) (60 + h) = L16 fun l => B (16 * h + l)) ∧
      HeldP (fun i' j => if i' = i then G i j + B j * rd .i32 (inp 4) a else G i' j) ((block (rowP i)).exec inp s) := by
  let x := rd .i32 (inp 4) a
  let s1 := s.setVar (.int .i32, 40) x
  let s2 := s1.setVar (.vec 16 .i32, 59) (L16 fun _ => x)
  have e : (block (rowP i)).exec inp s = (block ((List.range 2).flatMap fun h =>
      [.vset 16 .i32 (accP i h) (.bin .add (w (accP i h)) (.bin .mul (w (60 + h)) (w 59)))])).exec inp s2 := by
    rw [rowP, exec_append]
    have l := exec_load (inp := inp) (s := s) (w := .i32) (x := 40) (src := .inp 4) ha hz
    rw [exec_block_cons, l]
    have v : (Exp.var (w := .i32) 40).eval s1.vars = x := setVar_same s (.int .i32, 40) x
    show (block _).exec inp (s1.setVar (.vec 16 .i32, 59) (Vector.replicate 16 ((Exp.var (w := .i32) 40).eval s1.vars))) = _
    rw [v]; rfl
  have S2 : Same s s2 := (Same.set s (.int .i32, 40) x (by simp)).trans (Same.vec _ _ _)
  have g : ∀ y, y ≠ 59 → vg s2 y = vg s y := fun y hy => (vg_ne _ _ hy).trans
    (setVar_ne (u := (.vec 16 .i32, y)) (v := (.int .i32, 40)) s x (by simp))
  rw [e]
  have key := range_rule (inp := inp) (s := s2) (f := fun h =>
      [.vset 16 .i32 (accP i h) (.bin .add (w (accP i h)) (.bin .mul (w (60 + h)) (w 59)))])
    (fun m t => (Same s t ∧ vg t 59 = L16 (fun _ => x) ∧ ∀ h, h < 2 → vg t (60 + h) = L16 fun l => B (16 * h + l)) ∧
      ∀ i' h, i' < 8 → h < 2 → vg t (accP i' h) = L16 fun l =>
        if i' = i ∧ h < m then G i (16 * h + l) + B (16 * h + l) * x else G i' (16 * h + l)) 2 ?_ ?_
  · refine ⟨key.1.1, key.1.2.2, fun i' h hi' hh => (key.2 i' h hi' hh).trans (L16_congr fun l _ => ?_)⟩
    by_cases d : i' = i
    · rw [ite_eq_left ⟨d, hh⟩]; exact (ite_eq_left d).symm
    · rw [ite_eq_right fun e => d e.1]; exact (ite_eq_right d).symm
  · refine ⟨⟨S2, vg_same _ _ _, fun h hh => (g _ (by omega)).trans (hB h hh)⟩, fun i' h hi' hh => ?_⟩
    refine ((g _ (by unfold accP; omega)).trans (H i' h hi' hh)).trans (L16_congr fun l _ => ?_)
    rw [ite_eq_right (by omega)]
  · intro m t hm ⟨⟨T1, T2, T3⟩, T4⟩
    have v : (VExp.bin .add (w (accP i m)) (.bin .mul (w (60 + m)) (w 59))).eval t.vars =
        L16 fun l => G i (16 * m + l) + B (16 * m + l) * x := by
      refine (eval_vbin (eval_w (T4 i m hi hm)) (eval_vbin (eval_w (T3 m hm)) (eval_w T2))).trans
        (L16_congr fun l _ => ?_)
      rw [ite_eq_right (by omega)]; rfl
    show (Same s (t.setVar (.vec 16 .i32, accP i m) (VExp.eval t.vars _)) ∧ _) ∧ _
    have E : (block [.vset 16 .i32 (accP i m) (.bin .add (w (accP i m)) (.bin .mul (w (60 + m)) (w 59)))]).exec inp t =
      t.setVar (.vec 16 .i32, accP i m) (L16 fun l => G i (16 * m + l) + B (16 * m + l) * x) :=
      congrArg (t.setVar (.vec 16 .i32, accP i m)) v
    rw [E, v]
    refine ⟨⟨T1.trans (Same.vec _ _ _), (vg_ne _ _ (by unfold accP; omega)).trans T2,
      fun h hh => (vg_ne _ _ (by unfold accP; omega)).trans (T3 h hh)⟩, fun i' h hi' hh => ?_⟩
    by_cases d : i' = i ∧ h = m
    · obtain ⟨rfl, rfl⟩ := d
      refine (vg_same _ _ _).trans (L16_congr fun l _ => ?_)
      rw [ite_eq_left (by omega)]
    · refine ((vg_ne _ _ fun e => d (accP_inj hh hm e)).trans (T4 i' h hi' hh)).trans (L16_congr fun l _ => ?_)
      by_cases d' : i' = i ∧ h < m
      · rw [ite_eq_left d', ite_eq_left (by omega)]
      · rw [ite_eq_right d', ite_eq_right (by omega)]

theorem stepP_ok {inp : Nat → ByteArray} {s : St} {b : Nat} {a : Nat → Nat} {G : Nat → Nat → W32}
    (hb : ∀ h t, h < 2 → Same s t → EvN t.vars (q 33 + q 15 * c 128 + c (64 * h)) ((b + 16 * h) * 4))
    (ha : ∀ i t, i < 8 → Same s t → EvN t.vars (q 32 + q 15 * c 32 + c (4 * i)) (a i * 4))
    (z1 : (b + 32) * 4 ≤ (inp 3).size) (z2 : ∀ i, i < 8 → a i * 4 + 4 ≤ (inp 4).size) (H : HeldP G s) :
    Same s ((block stepP).exec inp s) ∧
      HeldP (fun i j => G i j + rd .i32 (inp 3) (b + j) * rd .i32 (inp 4) (a i)) ((block stepP).exec inp s) := by
  have k1 := range_rule (inp := inp) (s := s) (f := fun h =>
      [.vload 16 .i32 (60 + h) (.inp 3) (q 33 + q 15 * c 128 + c (64 * h))])
    (fun m t => Same s t ∧ HeldP G t ∧ ∀ h, h < m → vg t (60 + h) = L16 fun l => rd .i32 (inp 3) (b + (16 * h + l))) 2
    ⟨Same.rfl, H, fun h hh => by omega⟩ ?_
  · rw [stepP, exec_append]
    generalize (block ((List.range 2).flatMap fun h =>
      [.vload 16 .i32 (60 + h) (.inp 3) (q 33 + q 15 * c 128 + c (64 * h))])).exec inp s = s1 at k1 ⊢
    obtain ⟨S1, H1, B1⟩ := k1
    have k2 := range_rule (inp := inp) (s := s1) (f := rowP)
      (fun m t => Same s t ∧ (∀ h, h < 2 → vg t (60 + h) = L16 fun l => rd .i32 (inp 3) (b + (16 * h + l))) ∧
        HeldP (fun i j => if i < m then G i j + rd .i32 (inp 3) (b + j) * rd .i32 (inp 4) (a i) else G i j) t) 8
      ⟨S1, B1, fun i h hi hh => (H1 i h hi hh).trans (L16_congr fun l _ => (ite_eq_right (Nat.not_lt_zero i)).symm)⟩ ?_
    · refine ⟨k2.1, fun i h hi hh => (k2.2.2 i h hi hh).trans (L16_congr fun l _ => ?_)⟩
      exact ite_eq_left hi
    · intro m t hm ⟨T1, T2, T3⟩
      obtain ⟨r1, r2, r3⟩ := rowP_ok (inp := inp) (B := fun j => rd .i32 (inp 3) (b + j)) hm (ha m t hm T1)
        (z2 m hm) T2 T3
      refine ⟨T1.trans r1, r2, fun i h hi hh => (r3 i h hi hh).trans (L16_congr fun l _ => ?_)⟩
      by_cases d : i = m
      · subst d
        show (if i = i then (if i < i then _ else _) + _ else _) = _
        rw [ite_eq_left (Eq.refl i), ite_eq_right (Nat.lt_irrefl i)]
        exact (ite_eq_left (Nat.lt_succ_self i)).symm
      · show (if i = m then _ else if i < m then _ else _) = _
        rw [ite_eq_right d]
        by_cases d' : i < m
        · rw [ite_eq_left d']; exact (ite_eq_left (Nat.lt_succ_of_lt d')).symm
        · rw [ite_eq_right d']; exact (ite_eq_right (by omega)).symm
  · intro m t hm ⟨T1, T2, T3⟩
    have e := exec_vload (inp := inp) (s := t) (x := 60 + m) (src := .inp 3) (hb m t hm T1)
      (fits (z := (inp 3).size) rfl z1 (by omega))
    rw [exec_block_cons, e]
    refine ⟨T1.trans (Same.vec _ _ _), fun i h hi hh => (vg_ne _ _ (by unfold accP; omega)).trans (T2 i h hi hh), fun h hh => ?_⟩
    by_cases d : h = m
    · subst d
      refine (vg_same _ _ _).trans (L16_congr fun l _ => ?_)
      show rd .i32 (inp 3) _ = _
      rw [Nat.add_assoc]
    · exact (vg_ne _ _ (by omega)).trans (T3 h (by omega))

/-! ## Store -/

/-- `t` is `s` but for vectors, narrow words and buffer 0. -/
structure Same0 (s t : St) : Prop where
  ok : t.ok = s.ok
  rg : ∀ i, rg t i = rg s i
  vg : ∀ x, vg t x = vg s x
  size : (t.bufs.get 0).size = (s.bufs.get 0).size

theorem storeP_ok {inp : Nat → ByteArray} {s : St} {o : Nat → Nat} {G : Nat → Nat → W32}
    (ho : ∀ i h t, i < 8 → h < 2 → (∀ r, rg t r = rg s r) → EvN t.vars (cellP i h) ((o i + 16 * h) * 4))
    (hz : ∀ i, i < 8 → (o i + 32) * 4 ≤ (s.bufs.get 0).size)
    (hd : ∀ i i' j j', i < 8 → i' < 8 → j < 32 → j' < 32 → o i + j = o i' + j' → i = i' ∧ j = j') (H : HeldP G s) :
    ((block storeP).exec inp s).ok = s.ok ∧
      (∀ i j, i < 8 → j < 32 → rd .i32 (((block storeP).exec inp s).bufs.get 0) (o i + j) = G i j) ∧
      ∀ x, (∀ i j, i < 8 → j < 32 → x ≠ o i + j) →
        rd .i32 (((block storeP).exec inp s).bufs.get 0) x = rd .i32 (s.bufs.get 0) x := by
  have key := range_rule (inp := inp) (s := s) (f := fun i => (List.range 2).flatMap fun h =>
      [.vstore 16 .i32 0 (cellP i h) (w (accP i h))])
    (fun i t => Same0 s t ∧ (∀ i' j, i' < i → j < 32 → rd .i32 (t.bufs.get 0) (o i' + j) = G i' j) ∧
      ∀ x, (∀ i j, i < 8 → j < 32 → x ≠ o i + j) → rd .i32 (t.bufs.get 0) x = rd .i32 (s.bufs.get 0) x) 8
    ⟨⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩, fun i' h hi => by omega, fun _ _ => rfl⟩ ?_
  · exact ⟨key.1.ok, key.2⟩
  · intro i t hi ⟨T1, T2, T3⟩
    have k := range_rule (inp := inp) (s := t) (f := fun h => [.vstore 16 .i32 0 (cellP i h) (w (accP i h))])
      (fun m t => Same0 s t ∧ (∀ i' j, i' < i ∨ i' = i ∧ j < 16 * m → i' < 8 → j < 32 → rd .i32 (t.bufs.get 0) (o i' + j) = G i' j) ∧
        ∀ x, (∀ i j, i < 8 → j < 32 → x ≠ o i + j) → rd .i32 (t.bufs.get 0) x = rd .i32 (s.bufs.get 0) x) 2
      ⟨T1, fun i' j hi _ hj => T2 i' j (by omega) hj, T3⟩ ?_
    · exact ⟨k.1, fun i' j hi' hj => k.2.1 i' j (by omega) (by omega) hj, k.2.2⟩
    · intro m t hm ⟨T1, T2, T3⟩
      have z : (o i + 16 * m + 16) * 4 ≤ (t.bufs.get 0).size := fits T1.size (hz i hi) (by omega)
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


/-! ## A tile in its place -/

/-- Input `j` holds the words `F 0, …, F (M - 1)`. -/
structure Words (inp : Nat → ByteArray) (j M : Nat) (F : Nat → W32) : Prop where
  size : (inp j).size = M * 4
  word : ∀ x, x < M → rd .i32 (inp j) x = F x

theorem HeldP.setVar {G : Nat → Nat → W32} {t : St} (H : HeldP G t) (x : Nat) (a : BitVec 64) :
    HeldP G (t.setVar (.i64, x) a) := fun i h hi hh =>
  (setVar_ne (u := (.vec 16 .i32, accP i h)) (v := (.i64, x)) t a (by simp)).trans (H i h hi hh)

/-- Where row `y` of tile `(si, pj)` of round `g` starts. -/
def orgP (g si pj y : Nat) : Nat := g * 16384 + ((si * 8 + y) * 128 + pj * 32)

theorem cellP_ev {u : St} {g si pj y h : Nat} (hy : y < 8) (hh : h < 2) (hg : g < 2 ^ 26) (hs : si < 16) (hp : pj < 4)
    (r7 : rg u 7 = g) (r17 : rg u 17 = pj) (r18 : rg u 18 = si) :
    EvN u.vars (cellP y h) ((orgP g si pj y + 16 * h) * 4) := by
  have b7 : EvN u.vars (q 7) g := r7
  have b17 : EvN u.vars (q 17) pj := r17
  have b18 : EvN u.vars (q 18) si := r18
  exact ((b7.mul (.lit 65536 (by omega)) (by omega)).add (((b18.mul (.lit 4096 (by omega)) (by omega)).add
    (b17.mul (.lit 128 (by omega)) (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)) (by omega)).to (by
      unfold orgP; omega)

theorem orgP_eq (g si pj y j : Nat) : orgP g si pj y + j = g * 16384 + ((si * 8 + y) * 128 + (pj * 32 + j)) := by
  unfold orgP; omega

theorem orgP_inj {g si pj i i' j j' : Nat} (hj : j < 32) (hj' : j' < 32)
    (e : orgP g si pj i + j = orgP g si pj i' + j') : i = i' ∧ j = j' := by
  unfold orgP at e; omega

theorem tileP_ok {inp : Nat → ByteArray} {s : St} {n N g k0 kn pj si : Nat} {fa fb : Nat → W32} (hN : n = N * 128)
    (hn : n < 2 ^ 20) (hg : g < N * N) (hk : k0 + kn ≤ n) (hp : pj < 4) (hi : si < 16)
    (Ib : Words inp 3 (n / 32 * n * 32) (FB n fb)) (Ia : Words inp 4 (n / 8 * n * 8) (FA n fa))
    (z : (s.bufs.get 0).size = N * N * 16384 * 4)
    (R : Regs s [0, 7, 12, 13, 14, 16, 17, 18] [n, g, k0, kn, g / N, g % N, pj, si]) (ok : s.ok = true) :
    ((block tileP).exec inp s).ok = true ∧
      (∀ i j, i < 8 → j < 32 → rd .i32 (((block tileP).exec inp s).bufs.get 0) (orgP g si pj i + j) =
        rd .i32 (s.bufs.get 0) (orgP g si pj i + j) + part fa fb n k0 kn (g % N * 128 + (si * 8 + i)) (g / N * 128 + (pj * 32 + j))) ∧
      ∀ x, (∀ i j, i < 8 → j < 32 → x ≠ orgP g si pj i + j) →
        rd .i32 (((block tileP).exec inp s).bufs.get 0) x = rd .i32 (s.bufs.get 0) x := by
  obtain ⟨d1, d2⟩ := div_facts hg
  have hgg : N * N ≤ 2 ^ 13 * 2 ^ 13 := Nat.mul_le_mul (by omega) (by omega)
  have n32 : n / 32 = N * 4 := by omega
  have n8 : n / 8 = N * 16 := by omega
  rw [n32] at Ib
  rw [n8] at Ia
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r7, r12, r13, r14, r16, r17, r18⟩ := R0
  generalize g / N = gc at *
  generalize g % N = gr at *
  have p1 : gc * 4 + pj < N * 4 := by omega
  have p2 : gr * 16 + si < N * 16 := by omega
  have q1 : (gc * 4 + pj) * n ≤ 2 ^ 15 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have q2 : (gr * 16 + si) * n ≤ 2 ^ 17 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have b0 : EvN s.vars (q 0) n := r0
  have b12 : EvN s.vars (q 12) k0 := r12
  have b14 : EvN s.vars (q 14) gc := r14
  have b17 : EvN s.vars (q 17) pj := r17
  have R1 := R.set (inp := inp) (i := 33) (e := ((q 14 * c 4 + q 17) * q 0 + q 12) * c 128)
    (x := ((gc * 4 + pj) * n + k0) * 128)
    (((((b14.mul (.lit 4 (by omega)) (by omega)).add b17 (by omega)).mul b0 (by omega)).add b12 (by omega)).mul
      (.lit 128 (by omega)) (by omega)) (by decide)
  have R0 := R1
  rw [tileP, exec_append, exec_append, exec_block_cons, exec_block_cons]
  have o1 : ((Stmt.set .i64 33 (((q 14 * c 4 + q 17) * q 0 + q 12) * c 128)).exec inp s).ok = true := ok
  have f1 : ((Stmt.set .i64 33 (((q 14 * c 4 + q 17) * q 0 + q 12) * c 128)).exec inp s).bufs = s.bufs := rfl
  generalize (Stmt.set .i64 33 (((q 14 * c 4 + q 17) * q 0 + q 12) * c 128)).exec inp s = s0 at R1 R0 o1 f1 ⊢
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r33, r0, r7, r12, r13, r14, r16, r17, r18⟩ := R0
  have b0 : EvN s0.vars (q 0) n := r0
  have b12 : EvN s0.vars (q 12) k0 := r12
  have b16 : EvN s0.vars (q 16) gr := r16
  have b18 : EvN s0.vars (q 18) si := r18
  have R2 := R1.set (inp := inp) (i := 32) (e := ((q 16 * c 16 + q 18) * q 0 + q 12) * c 32)
    (x := ((gr * 16 + si) * n + k0) * 32)
    (((((b16.mul (.lit 16 (by omega)) (by omega)).add b18 (by omega)).mul b0 (by omega)).add b12 (by omega)).mul
      (.lit 32 (by omega)) (by omega)) (by decide)
  have o2 : ((block [.set .i64 32 (((q 16 * c 16 + q 18) * q 0 + q 12) * c 32)]).exec inp s0).ok = true := o1
  have f2 : ((block [.set .i64 32 (((q 16 * c 16 + q 18) * q 0 + q 12) * c 32)]).exec inp s0).bufs = s.bufs := f1
  change Regs ((block [.set .i64 32 (((q 16 * c 16 + q 18) * q 0 + q 12) * c 32)]).exec inp s0) _ _ at R2
  generalize (block [.set .i64 32 (((q 16 * c 16 + q 18) * q 0 + q 12) * c 32)]).exec inp s0 = s1 at R2 o2 f2 ⊢
  clear R1 r0 r7 r12 r13 r14 r16 r17 r18 r33 b0 b12 b16 b18 b14 b17 R o1 f1 s0
  have cells : ∀ u, Regs u [32, 33, 0, 7, 12, 13, 14, 16, 17, 18]
      [((gr * 16 + si) * n + k0) * 32, ((gc * 4 + pj) * n + k0) * 128, n, g, k0, kn, gc, gr, pj, si] →
      ∀ i h, i < 8 → h < 2 → EvN u.vars (cellP i h) ((orgP g si pj i + 16 * h) * 4) := by
    intro u R i h hi' hh
    simp only [Regs, List.map, List.cons.injEq, and_true] at R
    exact cellP_ev hi' hh (by omega) hi hp R.2.2.2.1 R.2.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.2.2
  have fit : ∀ i, i < 8 → (orgP g si pj i + 32) * 4 ≤ (s.bufs.get 0).size := by
    intro i hi'
    rw [z]; unfold orgP; omega
  obtain ⟨S2, H2⟩ := loadP_ok (inp := inp) (s := s1) (o := orgP g si pj)
    (fun i h t hi hh S => cells t (S.regs R2) i h hi hh) (by rw [f2]; exact fit)
  generalize (block loadP).exec inp s1 = s2 at S2 H2 ⊢
  have R3 := S2.regs R2
  have b2 : s2.bufs = s.bufs := S2.bufs.trans f2
  have r13 : rg s2 13 = kn := by
    simp only [Regs, List.map, List.cons.injEq, and_true] at R3; exact R3.2.2.2.2.2.1
  rw [f2] at H2
  let F := fun i j k => fb ((k0 + k) * n + (gc * 128 + (pj * 32 + j))) * fa ((gr * 128 + (si * 8 + i)) * n + (k0 + k))
  have key := for_rule (inp := inp) (x := 15) (lo := c 0) (hi := q 13) (step := c 1) (s := s2) (body := block stepP)
    (fun m t => t.bufs = s.bufs ∧
      HeldP (fun i j => rd .i32 (s.bufs.get 0) (orgP g si pj i + j) + sumTo (F i j) m) t)
    (.lit 0 (by omega)) (.var r13) (.lit 1 (by omega)) (by omega) (by omega) (S2.ok.trans o2)
    (fun m t a h => ⟨h.1, h.2.setVar _ _⟩)
    ⟨b2, fun i h hi hh => (H2 i h hi hh).trans (L16_congr fun l _ => (BitVec.add_zero _).symm)⟩ ?_
  · rw [trip_one] at key
    have R4 : Regs ((for' 15 (c 0) (q 13) 1 stepP).exec inp s2) _ _ := R3.exec (by decide +kernel)
    change ((for' 15 (c 0) (q 13) 1 stepP).exec inp s2).ok = true ∧ ((for' 15 (c 0) (q 13) 1 stepP).exec inp s2).bufs = _ ∧
      HeldP _ ((for' 15 (c 0) (q 13) 1 stepP).exec inp s2) at key
    generalize (for' 15 (c 0) (q 13) 1 stepP).exec inp s2 = s3 at key R4 ⊢
    obtain ⟨o3, b3, H3⟩ := key
    obtain ⟨a1, a2, a3⟩ := storeP_ok (inp := inp) (s := s3) (o := orgP g si pj)
      (fun i h t hi hh S => cells t (R4.to fun i _ => S i) i h hi hh) (by rw [b3]; exact fit)
      (fun i i' j j' _ _ hj hj' e => orgP_inj hj hj' e) H3
    exact ⟨a1.trans o3, a2, fun x hx => (a3 x hx).trans (by rw [b3])⟩
  · intro m t hm ⟨T1, T2⟩ ht A h15
    rw [Nat.zero_add, Nat.mul_one] at hm h15
    have R5 := R3.around A (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R5
    obtain ⟨r32, r33, _⟩ := R5
    have h1 := idx_lt (p := gc * 4 + pj) (P := N * 4) (k := k0 + m) (ld := n) p1 (by omega)
    have h2 := idx_lt (p := gr * 16 + si) (P := N * 16) (k := k0 + m) (ld := n) p2 (by omega)
    have n0 : 0 < n := by omega
    have dv : ∀ p, (p * n + (k0 + m)) % n = k0 + m ∧ (p * n + (k0 + m)) / n = p := fun p =>
      ⟨by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)],
       by rw [Nat.mul_comm, Nat.mul_add_div n0, Nat.div_eq_of_lt (by omega), Nat.add_zero]⟩
    have sb := Ib.size
    have sa := Ia.size
    obtain ⟨S, H⟩ := stepP_ok (inp := inp) (s := t) (b := ((gc * 4 + pj) * n + (k0 + m)) * 32)
      (a := fun i => ((gr * 16 + si) * n + (k0 + m)) * 8 + i)
      (fun h u hh S => by
        have b33 : EvN u.vars (q 33) _ := (S.rg 33).trans r33
        have b15 : EvN u.vars (q 15) m := (S.rg 15).trans h15
        exact ((b33.add (b15.mul (.lit 128 (by omega)) (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)).to (by omega))
      (fun i u hi S => by
        have b32 : EvN u.vars (q 32) _ := (S.rg 32).trans r32
        have b15 : EvN u.vars (q 15) m := (S.rg 15).trans h15
        exact ((b32.add (b15.mul (.lit 32 (by omega)) (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)).to (by omega))
      (by omega) (fun i hi => by omega) T2
    refine ⟨S.ok.trans ht, S.bufs.trans T1, fun i h hi' hh => (H i h hi' hh).trans (L16_congr fun l hl => ?_)⟩
    refine Eq.trans ?_ (BitVec.add_assoc _ _ _)
    refine congrArg (rd .i32 (s.bufs.get 0) (orgP g si pj i + (16 * h + l)) + sumTo (F i (16 * h + l)) m + ·) ?_
    rw [Ib.word _ (by omega), Ia.word _ (by omega), FB_at n fb (by omega), FA_at n fa hi', (dv _).1, (dv _).1, (dv _).2, (dv _).2]
    show _ = fb _ * fa _
    congr 2
    · omega
    · rw [show (gr * 16 + si) * 8 + i = gr * 128 + (si * 8 + i) by omega]

/-! ## A block of 128 × 128 sums -/

/-- The cells of round `g` in `D` hold `X`, all other words are those of `old`. -/
def Cells (g : Nat) (old : Nat → W32) (X : Nat → Nat → W32) (D : Nat → Nat → Prop) (t : St) : Prop :=
  (∀ i j, i < 128 → j < 128 → D i j → rd .i32 (t.bufs.get 0) (g * 16384 + (i * 128 + j)) = X i j) ∧
  ∀ x, (∀ i j, i < 128 → j < 128 → D i j → x ≠ g * 16384 + (i * 128 + j)) → rd .i32 (t.bufs.get 0) x = old x

theorem Cells.congr {g : Nat} {old : Nat → W32} {X : Nat → Nat → W32} {D D' : Nat → Nat → Prop} {t : St} (G : Cells g old X D t)
    (h : ∀ i j, i < 128 → j < 128 → (D i j ↔ D' i j)) : Cells g old X D' t :=
  ⟨fun i j hi hj d => G.1 i j hi hj ((h i j hi hj).2 d),
    fun x hx => G.2 x fun i j hi hj d => hx i j hi hj ((h i j hi hj).1 d)⟩

theorem Cells.none {g : Nat} {X : Nat → Nat → W32} {D : Nat → Nat → Prop} {t : St} (h : ∀ i j, i < 128 → j < 128 → ¬ D i j) :
    Cells g (rd .i32 (t.bufs.get 0)) X D t := ⟨fun i j hi hj d => absurd d (h i j hi hj), fun _ _ => rfl⟩

/-- What the loops over the tiles of round `g` keep. -/
structure RoundP (inp : Nat → ByteArray) (n N g : Nat) (fa fb : Nat → W32) : Prop where
  hN : n = N * 128
  hn : n < 2 ^ 20
  hg : g < N * N
  Ib : Words inp 3 (n / 32 * n * 32) (FB n fb)
  Ia : Words inp 4 (n / 8 * n * 8) (FA n fa)

theorem strips_ok {inp : Nat → ByteArray} {s : St} {n N g k0 kn pj : Nat} {fa fb old : Nat → W32} {X : Nat → Nat → W32}
    (I : RoundP inp n N g fa fb) (hk : k0 + kn ≤ n) (hp : pj < 4) (z : (s.bufs.get 0).size = N * N * 16384 * 4)
    (R : Regs s [0, 7, 12, 13, 14, 16, 17] [n, g, k0, kn, g / N, g % N, pj]) (ok : s.ok = true)
    (hX : ∀ i j, X i j = old (g * 16384 + (i * 128 + j)) + part fa fb n k0 kn (g % N * 128 + i) (g / N * 128 + j))
    (G : Cells g old X (fun _ j => j < pj * 32) s) :
    ((for' 18 (c 0) (c 16) 1 tileP).exec inp s).ok = true ∧
      Cells g old X (fun _ j => j < (pj + 1) * 32) ((for' 18 (c 0) (c 16) 1 tileP).exec inp s) := by
  have key := for_rule (inp := inp) (x := 18) (lo := c 0) (hi := c 16) (step := c 1) (s := s) (body := block tileP)
    (fun m t => Cells g old X (fun i j => j < pj * 32 ∨ j < pj * 32 + 32 ∧ i < m * 8) t)
    (.lit 0 (by omega)) (.lit 16 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (G.congr fun i j _ _ => by omega) ?_
  · rw [trip_one] at key
    exact ⟨key.1, key.2.congr fun i j _ _ => by omega⟩
  · intro m t hm T ht A h18
    rw [Nat.zero_add, Nat.mul_one] at hm h18
    have h18 : rg t 18 = m := h18
    have R1 := R.around A (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r7, r12, r13, r14, r16, r17⟩ := R1
    obtain ⟨a1, a2, a3⟩ := tileP_ok (inp := inp) (s := t) (si := m) I.hN I.hn I.hg hk hp hm I.Ib I.Ia ((A.size 0).trans z)
      (by simp only [Regs, List.map, r0, r7, r12, r13, r14, r16, r17, h18]) ht
    generalize (block tileP).exec inp t = u at a1 a2 a3 ⊢
    refine ⟨a1, fun i j hi hj d => ?_, fun x hx => ?_⟩
    · by_cases d' : j < pj * 32 ∨ j < pj * 32 + 32 ∧ i < m * 8
      · refine (a3 _ fun i' j' hi' hj' e => ?_).trans (T.1 i j hi hj d')
        unfold orgP at e; omega
      · obtain ⟨i', rfl⟩ : ∃ i', i = m * 8 + i' := ⟨i - m * 8, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = pj * 32 + j' := ⟨j - pj * 32, by omega⟩
        have e := a2 i' j' (by omega) (by omega)
        have o := T.2 (g * 16384 + ((m * 8 + i') * 128 + (pj * 32 + j'))) fun i2 j2 h1 h2 d2 e2 => by omega
        have x := orgP_eq g m pj i' j'
        rw [x, o] at e
        rw [e, hX]
    · refine (a3 x fun i' j' hi' hj' e => ?_).trans (T.2 x fun i j hi hj d => hx i j hi hj (by omega))
      exact hx (m * 8 + i') (pj * 32 + j') (by omega) (by omega) (by omega) (e.trans (orgP_eq ..))

theorem blockP_ok {inp : Nat → ByteArray} {s : St} {n N g k0 kn : Nat} {fa fb old : Nat → W32} {X : Nat → Nat → W32}
    (I : RoundP inp n N g fa fb) (hk : k0 + kn ≤ n) (z : (s.bufs.get 0).size = N * N * 16384 * 4)
    (R : Regs s [0, 7, 12, 13, 14, 16] [n, g, k0, kn, g / N, g % N]) (ok : s.ok = true)
    (hX : ∀ i j, X i j = old (g * 16384 + (i * 128 + j)) + part fa fb n k0 kn (g % N * 128 + i) (g / N * 128 + j))
    (G : Cells g old X (fun _ _ => False) s) :
    ((for' 17 (c 0) (c 4) 1 [for' 18 (c 0) (c 16) 1 tileP]).exec inp s).ok = true ∧
      Cells g old X (fun _ _ => True) ((for' 17 (c 0) (c 4) 1 [for' 18 (c 0) (c 16) 1 tileP]).exec inp s) := by
  have key := for_rule (inp := inp) (x := 17) (lo := c 0) (hi := c 4) (step := c 1) (s := s)
    (body := block [for' 18 (c 0) (c 16) 1 tileP])
    (fun m t => Cells g old X (fun _ j => j < m * 32) t)
    (.lit 0 (by omega)) (.lit 4 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (G.congr fun i j _ _ => ⟨False.elim, fun h => by omega⟩) ?_
  · rw [trip_one] at key
    exact ⟨key.1, key.2.congr fun i j _ _ => ⟨fun _ => trivial, fun _ => by omega⟩⟩
  · intro m t hm T ht A h17
    rw [Nat.zero_add, Nat.mul_one] at hm h17
    have h17 : rg t 17 = m := h17
    have R1 := R.around A (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r7, r12, r13, r14, r16⟩ := R1
    exact strips_ok I hk hm ((A.size 0).trans z) (by simp only [Regs, List.map, r0, r7, r12, r13, r14, r16, h17]) ht hX T

/-- The words of the third phase. -/
def FC (n N : Nat) (fa fb : Nat → W32) (x : Nat) : W32 :=
  dot fa fb n (x / 16384 % N * 128 + x % 16384 / 128) (x / 16384 / N * 128 + x % 128) n

theorem FC_at (n N : Nat) (fa fb : Nat → W32) {g i j : Nat} (hi : i < 128) (hj : j < 128) :
    FC n N fa fb (g * 16384 + (i * 128 + j)) = dot fa fb n (g % N * 128 + i) (g / N * 128 + j) n := by
  unfold FC
  rw [show (g * 16384 + (i * 128 + j)) / 16384 = g by omega, show (g * 16384 + (i * 128 + j)) % 16384 / 128 = i by omega,
    show (g * 16384 + (i * 128 + j)) % 128 = j by omega]

theorem tiles_round {inp : Nat → ByteArray} {s : St} {n N g : Nat} {fa fb : Nat → W32} (I : RoundP inp n N g fa fb)
    (ok : s.ok = true) (z : (s.bufs.get 0).size = N * N * 16384 * 4) (r0 : rg s 0 = n) (r7 : rg s 7 = g)
    (h0 : ∀ x, g * 16384 ≤ x → rd .i32 (s.bufs.get 0) x = 0) :
    (tilesS.exec inp s).ok = true ∧ Wrote (FC n N fa fb) (g * 16384) 16384 s (tilesS.exec inp s) := by
  have hN := I.hN
  have hn := I.hn
  have n128 : n / 128 = N := by omega
  have ed : ∀ u, rg u 0 = n → EvN u.vars (dv (q 0) (c 128)) N := fun u r =>
    (udiv_ok (a := q 0) (b := c 128) r (.lit 128 (by omega))).to n128
  have R0 : Regs s [0, 7] [n, g] := by simp only [Regs, List.map, r0, r7]
  have R1 := R0.set (inp := inp) (i := 14) (udiv_ok (a := q 7) r7 (ed s r0)) (by decide)
  rw [tilesS, exec_block_cons, exec_block_cons, exec_block_cons]
  have o1 : ((Stmt.set .i64 14 (dv (q 7) (dv (q 0) (c 128)))).exec inp s).ok = true := ok
  have f1 : ((Stmt.set .i64 14 (dv (q 7) (dv (q 0) (c 128)))).exec inp s).bufs = s.bufs := rfl
  generalize (Stmt.set .i64 14 (dv (q 7) (dv (q 0) (c 128)))).exec inp s = s1 at R1 o1 f1 ⊢
  have R2 := R1
  simp only [Regs, List.map, List.cons.injEq, and_true] at R2
  have R3 := R1.set (inp := inp) (i := 16) (urem_ok (a := q 7) R2.2.2 (ed s1 R2.2.1)) (by decide)
  have o2 : ((Stmt.set .i64 16 (md (q 7) (dv (q 0) (c 128)))).exec inp s1).ok = true := o1
  have f2 : ((Stmt.set .i64 16 (md (q 7) (dv (q 0) (c 128)))).exec inp s1).bufs = s.bufs := f1
  generalize (Stmt.set .i64 16 (md (q 7) (dv (q 0) (c 128)))).exec inp s1 = s2 at R3 o2 f2 ⊢
  clear R1 R2 R0 o1 f1 r0 r7 s1
  have R0 := R3
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r16, r14, r0, r7⟩ := R0
  have key := for_rule (inp := inp) (x := 12) (lo := c 0) (hi := q 0) (step := c 256) (s := s2)
    (body := block [.set .i64 13 (minQ (c 256) (q 0 - q 12)), for' 17 (c 0) (c 4) 1 [for' 18 (c 0) (c 16) 1 tileP]])
    (fun m t => Cells g (rd .i32 (s.bufs.get 0)) (fun i j => dot fa fb n (g % N * 128 + i) (g / N * 128 + j) (min (m * 256) n))
      (fun _ _ => True) t)
    (.lit 0 (by omega)) (.var r0) (.lit 256 (by omega)) (by omega) (by omega) o2 (fun _ _ _ h => h) ?_ ?_
  · have tr := trip_le (l := 0) (h := n) (d := 256) (by omega) (by omega)
    rw [show min (trip 0 n 256 * 256) n = n by omega] at key
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨k1, fun x => ?_⟩
    by_cases d : g * 16384 ≤ x ∧ x < g * 16384 + 16384
    · rw [ite_eq_left d]
      obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 128 ∧ j < 128 ∧ x = g * 16384 + (i * 128 + j) :=
        ⟨(x - g * 16384) / 128, (x - g * 16384) % 128, by omega, by omega, by omega⟩
      exact (k2 i j hi hj trivial).trans (FC_at n N fa fb hi hj).symm
    · rw [ite_eq_right d]
      exact k3 x fun i j hi hj _ e => d (by omega)
  · refine ⟨fun i j hi hj _ => ?_, fun x _ => by rw [f2]⟩
    rw [f2, h0 _ (by omega), show min (0 * 256) n = 0 by omega]; rfl
  · intro m t hm T ht A h12
    rw [Nat.zero_add] at hm h12
    have h12 : rg t 12 = m * 256 := h12
    have R1 := R3.around A (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r16, r14, r0, r7⟩ := R1
    have R2 : Regs t [12, 16, 14, 0, 7] [m * 256, g % N, g / N, n, g] := by simp only [Regs, List.map, r0, r7, r14, r16, h12]
    have R4 := R2.set (inp := inp) (i := 13) (e := minQ (c 256) (q 0 - q 12)) (x := min 256 (n - m * 256))
      (by ev [nat_minQ, vb_minQ, r0, h12]) (by decide)
    rw [exec_block_cons]
    have z1 : (((Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t).bufs.get 0).size = N * N * 16384 * 4 :=
      (A.size 0).trans ((congrArg (fun b => (Bufs.get b 0).size) f2).trans z)
    have T1 : Cells g (rd .i32 (s.bufs.get 0)) _ (fun _ _ => True) ((Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t) := T
    have ok1 : ((Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t).ok = true := ht
    generalize (Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t = t1 at R4 z1 T1 ok1 ⊢
    simp only [Regs, List.map, List.cons.injEq, and_true] at R4
    obtain ⟨r13, r12, r16, r14, r0, r7⟩ := R4
    rw [show min (m * 256) n = m * 256 by omega] at T1
    have hkn : m * 256 + min 256 (n - m * 256) = min ((m + 1) * 256) n := by omega
    have hk : m * 256 + min 256 (n - m * 256) ≤ n := by omega
    generalize min 256 (n - m * 256) = kn at r13 hkn hk
    obtain ⟨b1, b2, b3⟩ := blockP_ok (inp := inp) (s := t1) (k0 := m * 256) (kn := kn) (old := rd .i32 (t1.bufs.get 0))
      (X := fun i j => rd .i32 (t1.bufs.get 0) (g * 16384 + (i * 128 + j)) +
        part fa fb n (m * 256) kn (g % N * 128 + i) (g / N * 128 + j))
      I hk z1 (by simp only [Regs, List.map, r0, r7, r12, r13, r14, r16]) ok1 (fun _ _ => rfl) (.none fun _ _ _ _ => id)
    refine ⟨b1, fun i j hi hj d => (b2 i j hi hj d).trans ?_, fun x hx => (b3 x hx).trans (T1.2 x hx)⟩
    show rd .i32 (t1.bufs.get 0) (g * 16384 + (i * 128 + j)) + _ = _
    rw [T1.1 i j hi hj trivial, ← dot_add, hkn]

end LeanNative.Loop.E3
