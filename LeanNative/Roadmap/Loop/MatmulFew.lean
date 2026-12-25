import LeanNative.Roadmap.Loop.MatmulBox

/-! # `matmulK`: up to `few` rows

`b` is packed whole, and the result is made in strips of 6 rows. The packing, the sums of a tile and the
slots of a row are those of the other half; here the first row of a tile is always row 0 of buffer 3. -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

/-- The sizes: `np` columns after rounding. -/
structure FewDim (n np P : Nat) : Prop where
  hn : n ≤ few
  hP : np = P * 48
  nnp : n ≤ np
  npn : np < n + 48

/-- The sizes of the private buffers. -/
structure FewRoom (n np : Nat) (s : St) : Prop where
  z1 : (s.bufs.get 1).size = np * n * 4
  z2 : (s.bufs.get 2).size = 6 * n * 4
  z3 : (s.bufs.get 3).size = 6 * np * 4

theorem FewRoom.around {n np x : Nat} {s t : St} {b : Stmt} (h : FewRoom n np s) (A : Around b x s t) : FewRoom n np t :=
  ⟨(A.size 1).trans h.z1, (A.size 2).trans h.z2, (A.size 3).trans h.z3⟩

theorem FewRoom.exec {n np : Nat} {s : St} (h : FewRoom n np s) (inp : Nat → ByteArray) (b : Stmt) :
    FewRoom n np (b.exec inp s) :=
  ⟨(exec_size _ _ _ _).trans h.z1, (exec_size _ _ _ _).trans h.z2, (exec_size _ _ _ _).trans h.z3⟩

/-! ## A tile -/

theorem tileZero_ok {inp : Nat → ByteArray} {s : St} :
    Same s ((block tileZero).exec inp s) ∧ Held (fun _ _ => 0) ((block tileZero).exec inp s) := by
  have key := range_rule (inp := inp) (s := s) (f := fun i => (List.range 3).flatMap fun h => [.vset 16 .i32 (acc i h) (wc 0)])
    (fun i t => Same s t ∧ ∀ i' h, i' < i → h < 3 → vg t (acc i' h) = L16 fun _ => 0) 6
    ⟨Same.rfl, fun i' h hi => by omega⟩ ?_
  · rw [tileZero]
    generalize (block _).exec inp s = t at key ⊢
    exact key
  · intro i t hi ⟨T1, T2⟩
    have k := range_rule (inp := inp) (s := t) (f := fun h => [.vset 16 .i32 (acc i h) (wc 0)])
      (fun m t => Same s t ∧ ∀ i' h, i' < i ∨ i' = i ∧ h < m → h < 3 → vg t (acc i' h) = L16 fun _ => 0) 3
      ⟨T1, fun i' h hi hh => T2 i' h (by omega) hh⟩ ?_
    · generalize (block _).exec inp t = t' at k ⊢
      exact ⟨k.1, fun i' h hi hh => k.2 i' h (by omega) hh⟩
    · intro m t hm ⟨T1, T2⟩
      have e : (block [.vset 16 .i32 (acc i m) (wc 0)]).exec inp t = t.setVar (.vec 16 .i32, acc i m) (L16 fun _ => 0) := rfl
      rw [e]
      refine ⟨T1.trans (Same.vec _ _ _), fun i' h hi' hh => ?_⟩
      by_cases x : i' = i ∧ h = m
      · obtain ⟨rfl, rfl⟩ := x
        exact vg_same _ _ _
      · exact (vg_ne t _ fun e => x (acc_inj hh hm e)).trans (T2 i' h (by omega) hh)

theorem stripSet_ok {inp : Nat → ByteArray} {s : St} {n np P p : Nat} (D : FewDim n np P) (hp : p < P)
    (R : Regs s [10, 13, 14, 22] [np, n, p * 48, n]) :
    ((block stripSet).exec inp s).ok = s.ok ∧ ((block stripSet).exec inp s).bufs = s.bufs ∧
      Regs ((block stripSet).exec inp s) [33, 35, 32, 31, 30, 10, 13, 14, 22]
        [p * 48 * n * 4, n * 4, 0 * n * 4, np * 4, (0 * np + p * 48) * 4, np, n, p * 48, n] := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨hn, hP, nnp, npn⟩ := D
  unfold few at hn
  have m3 : p * 48 * n ≤ (2 ^ 20 + 48) * 1024 := Nat.mul_le_mul (by omega) (by omega)
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r10, r13, r14, r22⟩ := R0
  have R1 := R.set (inp := inp) (i := 30) (e := q 14 * c 4) (x := (0 * np + p * 48) * 4) (by ev [r14]) (by decide)
  have R0 := R1
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r30, r10, r13, r14, r22⟩ := R0
  have R2 := R1.set (inp := inp) (i := 31) (e := q 10 * c 4) (x := np * 4) (by ev [r10]) (by decide)
  have R3 := R2.set (inp := inp) (i := 32) (e := c 0) (x := 0 * n * 4) (by rw [Nat.zero_mul]; exact .lit 0 (by omega)) (by decide)
  have R0 := R3
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r32, r31, r30, r10, r13, r14, r22⟩ := R0
  have R4 := R3.set (inp := inp) (i := 35) (e := q 22 * c 4) (x := n * 4) (by ev [r22]) (by decide)
  have R0 := R4
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r35, r32, r31, r30, r10, r13, r14, r22⟩ := R0
  exact R4.set (inp := inp) (i := 33) (e := q 14 * q 22 * c 4) (x := p * 48 * n * 4) (by ev [r14, r22]) (by decide)

theorem stripTile_ok {inp : Nat → ByteArray} {s : St} {n np P p : Nat} (D : FewDim n np P) (hp : p < P)
    (Z : FewRoom n np s) (R : Regs s [10, 13, 14, 22] [np, n, p * 48, n]) (ok : s.ok = true) :
    ((block stripTile).exec inp s).ok = true ∧
      (∀ i j, i < 6 → j < 48 → rd .i32 (((block stripTile).exec inp s).bufs.get 3) (org np p 0 i + j) =
        sumTo (fun k => rd .i32 (s.bufs.get 1) (48 * (p * n + k) + j) * rd .i32 (s.bufs.get 2) ((0 + i) * n + k)) n) ∧
      ∀ x, (∀ i j, i < 6 → j < 48 → x ≠ org np p 0 i + j) →
        rd .i32 (((block stripTile).exec inp s).bufs.get 3) x = rd .i32 (s.bufs.get 3) x := by
  obtain ⟨o1, b1, R1⟩ := stripSet_ok (inp := inp) D hp R
  rw [stripTile, exec_append, exec_append]
  generalize (block stripSet).exec inp s = s1 at o1 b1 R1 ⊢
  obtain ⟨hn, hP, nnp, npn⟩ := D
  unfold few at hn
  have m3 : p * 48 * n ≤ (2 ^ 20 + 48) * 1024 := Nat.mul_le_mul (by omega) (by omega)
  have fit : ∀ i, i < 6 → (org np p 0 i + 48) * 4 ≤ (s.bufs.get 3).size := by
    intro i hi'
    have := word_le (sz := np) (show 0 + i < 6 by omega)
    have := Z.z3
    unfold org; omega
  obtain ⟨S2, H2⟩ := tileZero_ok (inp := inp) (s := s1)
  generalize (block tileZero).exec inp s1 = s2 at S2 H2 ⊢
  have R2 := S2.regs R1
  simp only [Regs, List.map, List.cons.injEq, and_true] at R2
  obtain ⟨r33, r35, r32, r31, r30, _, r13, _⟩ := R2
  have b2 : s2.bufs = s.bufs := S2.bufs.trans b1
  have key := tileSum_ok (inp := inp) (s := s2) (C := 6) (x := 0) (r := 0) hP (by omega) (by omega) (Nat.le_refl n) hp (by omega)
    (by omega) (by omega) m3 (by rw [b2]; exact Z.z1) (by rw [b2]; exact Z.z2) (by rw [b2]; exact fit)
    (by simp only [Regs, List.map, r33, r35, r32, r31, r30, r13]) (S2.ok.trans (o1.trans ok)) H2
  rw [b2] at key
  exact ⟨key.1, fun i j hi hj => (key.2.1 i j hi hj).trans (BitVec.zero_add _), key.2.2⟩

/-! ## A strip -/

/-- The sums of the rows `i0, …, i0 + m - 1`. -/
theorem stripSums_ok {inp : Nat → ByteArray} {s : St} {n np P i0 m : Nat} {fa fb : Nat → W32} (D : FewDim n np P)
    (hm : m ≤ 6) (Z : FewRoom n np s) (R : Regs s [10, 13, 22] [np, n, n]) (ok : s.ok = true)
    (B : Packed fb n n 0 n P s) (A : PackedA fa n n 0 n i0 m s) :
    ((for' 14 (c 0) (q 10) 48 stripTile).exec inp s).ok = true ∧ ∀ i j, i < m → j < n →
      rd .i32 (((for' 14 (c 0) (q 10) 48 stripTile).exec inp s).bufs.get 3) (i * np + j) = dot fa fb n (i0 + i) j n := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r10, r13, r22⟩ := R0
  obtain ⟨hn, hP, nnp, npn⟩ := id D
  unfold few at hn
  have key := for_rule (inp := inp) (x := 14) (lo := c 0) (hi := q 10) (step := c 48) (s := s) (body := block stripTile)
    (fun p t => ∀ i j, i < m → j < n → j < p * 48 → rd .i32 (t.bufs.get 3) (i * np + j) = dot fa fb n (i0 + i) j n)
    (.lit 0 (by omega)) (.var r10) (.lit 48 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun i j _ _ h => by omega) ?_
  · rw [hP, trip_mul (by omega), ← hP] at key
    exact ⟨key.1, fun i j hi hj => key.2 i j hi hj (by omega)⟩
  · intro p t hp T ht Ar h14
    rw [Nat.zero_add] at hp h14
    have h14 : rg t 14 = p * 48 := h14
    have R1 := R.around Ar (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r10, r13, r22⟩ := R1
    have hp' : p < P := by omega
    obtain ⟨a1, a2, a3⟩ := stripTile_ok (inp := inp) (s := t) D hp' (Z.around Ar)
      (by simp only [Regs, List.map, r10, r13, r22, h14]) ht
    generalize (block stripTile).exec inp t = u at a1 a2 a3 ⊢
    refine ⟨a1, fun i j hi hj hj' => ?_⟩
    have B' := B.to (Ar.bufs 1 (by decide +kernel))
    have A' := A.to (Ar.bufs 2 (by decide +kernel))
    by_cases d : p * 48 ≤ j
    · obtain ⟨j', rfl⟩ : ∃ j', j = p * 48 + j' := ⟨j - p * 48, by omega⟩
      have e := a2 i j' (by omega) (by omega)
      unfold org at e
      rw [Nat.zero_add, Nat.add_assoc] at e
      rw [e]
      refine sumTo_congr fun k hk => ?_
      rw [B' p k j' hp' hk (by omega) hj, A' i k hi hk]
    · rw [a3 (i * np + j) fun i' j' hi' hj' e => d ?_]
      · exact T i j hi hj (by omega)
      · unfold org at e
        have := idx_lt (p := p) (P := P) (k := j') (ld := 48) hp' hj'
        have := two_idx (ld := np) (p := i) (k := j) (p' := 0 + i') (k' := p * 48 + j') (by omega) (by omega) (by omega)
        omega

/-- The slots of the rows `i0, …, i1 - 1`. -/
theorem stripBox_ok {inp : Nat → ByteArray} {s : St} {n np P i0 i1 : Nat} {v : Nat → W32} (D : FewDim n np P)
    (h01 : i0 ≤ i1) (h1 : i1 ≤ n) (h6 : i1 ≤ i0 + 6) (Z : FewRoom n np s) (z0 : (s.bufs.get 0).size = n * n * 8)
    (R : Regs s [0, 10, 16, 20, 34] [n, np, i0, i1, n - n % 16]) (ok : s.ok = true)
    (hv : ∀ i j, i < i1 - i0 → j < n → rd .i32 (s.bufs.get 3) (i * np + j) = v ((i0 + i) * n + j))
    (B : Boxed v (i0 * n) s) :
    (stripBox.exec inp s).ok = true ∧ Boxed v (i1 * n) (stripBox.exec inp s) := by
  obtain ⟨hn, hP, nnp, npn⟩ := D
  unfold few at hn
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r10, r16, r20, r34⟩ := R0
  have key := for_rule (inp := inp) (x := 17) (lo := q 16) (hi := q 20) (step := c 1) (s := s)
    (body := block (boxRow (((q 17 - q 16) * q 10 + q 14) * c 4)))
    (fun m t => Boxed v ((i0 + m) * n) t)
    (.var r16) (.var r20) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h) B ?_
  · rw [trip_from h01] at key; exact key
  · intro m t hm T ht A h17
    rw [Nat.mul_one] at hm h17
    have h17 : rg t 17 = i0 + m := h17
    have R1 := R.around A (by decide)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r10, r16, r20, r34⟩ := R1
    have b1 : m * np ≤ 6 * np := Nat.mul_le_mul_right _ (by omega)
    have w3 := word_le (sz := np) (show m < 6 by omega)
    have z3 := Z.z3
    have b3 := A.bufs 3 (by decide)
    refine boxRow_ok (i := i0 + m) (p := m * np) (by omega) (show i0 + m < n by omega) ((A.size 0).trans z0) (fun u j g h14 hj => ?_)
      (by rw [b3]; omega) (by rw [b3]; exact fun j hj => hv m j (by omega) hj) (by simp only [Regs, List.map, h17, r0, r34]) ht T
    have r10 := (g 10 (by decide)).trans r10
    have r16 := (g 16 (by decide)).trans r16
    have r17 := (g 17 (by decide)).trans h17
    have : i0 + m - i0 = m := by omega
    ev [r10, r16, h14, r17, this]

/-! ## All strips -/

/-- One strip, after its last row is set. -/
theorem strip_ok {inp : Nat → ByteArray} {s : St} {n np P g : Nat} {fa fb v : Nat → W32} (D : FewDim n np P)
    (I : In inp 1 (n * n) fa) (hg : g * 6 < n) (Z : FewRoom n np s) (z0 : (s.bufs.get 0).size = n * n * 8)
    (R : Regs s [20, 16, 0, 10, 12, 13, 22, 34] [min (g * 6 + 6) n, g * 6, n, np, 0, n, n, n - n % 16]) (ok : s.ok = true)
    (B : Packed fb n n 0 n P s) (hv : ∀ i j, i < n → j < n → dot fa fb n i j n = v (i * n + j))
    (T : Boxed v (g * 6 * n) s) :
    ((block [packa, for' 14 (c 0) (q 10) 48 stripTile, stripBox]).exec inp s).ok = true ∧
      Boxed v (min (g * 6 + 6) n * n) ((block [packa, for' 14 (c 0) (q 10) 48 stripTile, stripBox]).exec inp s) := by
  obtain ⟨hn, hP, nnp, npn⟩ := id D
  unfold few at hn
  rw [exec_block_cons, exec_block_cons, exec_block_cons]
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r20, r16, r0, r10, r12, r13, r22, r34⟩ := R0
  obtain ⟨a1, a2⟩ := packa_ok (s := s) (k0 := 0) (kn := n) (i0 := g * 6) (i1 := min (g * 6 + 6) n) (C := 6) I (by omega) hn (Nat.le_refl n)
    (by omega) (by omega) (by omega) (by omega) (by omega) Z.z2 (by simp only [Regs, List.map, r0, r12, r13, r16, r20, r22]) ok
  have R4 : Regs (packa.exec inp s) _ _ := R.exec (by decide +kernel)
  have B2 := B.to (exec_bufs inp packa (b := 1) (by decide +kernel) s)
  have T2 : Boxed v (g * 6 * n) (packa.exec inp s) := by
    unfold Boxed; rw [exec_bufs inp packa (b := 0) (by decide +kernel) s]; exact T
  have y2 : ((packa.exec inp s).bufs.get 0).size = n * n * 8 := (exec_size _ _ _ _).trans z0
  have Z2 := Z.exec inp packa
  generalize packa.exec inp s = t2 at a1 a2 R4 B2 T2 y2 Z2 ⊢
  have R0 := R4
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r20, r16, r0, r10, r12, r13, r22, r34⟩ := R0
  obtain ⟨b1, b2⟩ := stripSums_ok (inp := inp) D (show min (g * 6 + 6) n - g * 6 ≤ 6 by omega) Z2
    (by simp only [Regs, List.map, r10, r13, r22]) a1 B2 a2
  have R5 : Regs ((for' 14 (c 0) (q 10) 48 stripTile).exec inp t2) _ _ := R4.exec (by decide +kernel)
  have T3 : Boxed v (g * 6 * n) ((for' 14 (c 0) (q 10) 48 stripTile).exec inp t2) := by
    unfold Boxed; rw [exec_bufs inp _ (b := 0) (by decide +kernel) t2]; exact T2
  have y3 : (((for' 14 (c 0) (q 10) 48 stripTile).exec inp t2).bufs.get 0).size = n * n * 8 := (exec_size _ _ _ _).trans y2
  have Z3 := Z2.exec inp (for' 14 (c 0) (q 10) 48 stripTile)
  generalize (for' 14 (c 0) (q 10) 48 stripTile).exec inp t2 = t3 at b1 b2 R5 T3 y3 Z3 ⊢
  simp only [Regs, List.map, List.cons.injEq, and_true] at R5
  obtain ⟨r20, r16, r0, r10, r12, r13, r22, r34⟩ := R5
  exact stripBox_ok (inp := inp) D (by omega) (by omega) (by omega) Z3 y3
    (by simp only [Regs, List.map, r0, r10, r16, r20, r34]) b1
    (fun i j hi hj => (b2 i j hi hj).trans (hv _ _ (by omega) hj)) T3

theorem fewStrips_ok {inp : Nat → ByteArray} {s : St} {n np P : Nat} {fa fb v : Nat → W32} (D : FewDim n np P)
    (I : In inp 1 (n * n) fa) (Z : FewRoom n np s) (z0 : (s.bufs.get 0).size = n * n * 8)
    (R : Regs s [0, 10, 12, 13, 22, 34] [n, np, 0, n, n, n - n % 16]) (ok : s.ok = true) (B : Packed fb n n 0 n P s)
    (hv : ∀ i j, i < n → j < n → dot fa fb n i j n = v (i * n + j)) :
    (strips.exec inp s).ok = true ∧ Boxed v (n * n) (strips.exec inp s) := by
  obtain ⟨hn, hP, nnp, npn⟩ := id D
  unfold few at hn
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r10, r12, r13, r22, r34⟩ := R0
  have key := for_rule (inp := inp) (x := 16) (lo := c 0) (hi := q 0) (step := c 6) (s := s)
    (body := block [.set .i64 20 (minQ (q 16 + c 6) (q 0)), packa, for' 14 (c 0) (q 10) 48 stripTile, stripBox])
    (fun g t => Boxed v (min (g * 6) n * n) t)
    (.lit 0 (by omega)) (.var r0) (.lit 6 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (by rw [Nat.zero_mul, Nat.zero_min, Nat.zero_mul]; exact fun x hx => by omega) ?_
  · have tr := trip_le (l := 0) (h := n) (d := 6) (by omega) (by omega)
    rw [show min (trip 0 n 6 * 6) n = n by omega] at key
    exact key
  · intro g t hg T ht A h16
    rw [Nat.zero_add] at hg h16
    have h16 : rg t 16 = g * 6 := h16
    have R1 := R.around A (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r10, r12, r13, r22, r34⟩ := R1
    have R2 : Regs t [16, 0, 10, 12, 13, 22, 34] [g * 6, n, np, 0, n, n, n - n % 16] := by
      simp only [Regs, List.map, r0, r10, r12, r13, r22, r34, h16]
    have R3 := R2.set (inp := inp) (i := 20) (e := minQ (q 16 + c 6) (q 0)) (x := min (g * 6 + 6) n)
      (by ev [nat_minQ, vb_minQ, r0, h16]) (by decide)
    rw [show min (g * 6) n = g * 6 by omega] at T
    rw [show min ((g + 1) * 6) n = min (g * 6 + 6) n by omega]
    rw [exec_block_cons]
    have Z1 : FewRoom n np ((Stmt.set .i64 20 (minQ (q 16 + c 6) (q 0))).exec inp t) := (Z.around A).exec inp _
    have B1 : Packed fb n n 0 n P ((Stmt.set .i64 20 (minQ (q 16 + c 6) (q 0))).exec inp t) := B.to (A.bufs 1 (by decide +kernel))
    have T1 : Boxed v (g * 6 * n) ((Stmt.set .i64 20 (minQ (q 16 + c 6) (q 0))).exec inp t) := T
    have y1 : (((Stmt.set .i64 20 (minQ (q 16 + c 6) (q 0))).exec inp t).bufs.get 0).size = n * n * 8 := (A.size 0).trans z0
    have ok1 : ((Stmt.set .i64 20 (minQ (q 16 + c 6) (q 0))).exec inp t).ok = true := ht
    generalize (Stmt.set .i64 20 (minQ (q 16 + c 6) (q 0))).exec inp t = t1 at R3 Z1 B1 T1 y1 ok1 ⊢
    exact strip_ok D I hg Z1 y1 R3 ok1 B1 hv T1

theorem fewInner_ok {inp : Nat → ByteArray} {s : St} {n np P : Nat} {fa fb v : Nat → W32} (D : FewDim n np P)
    (Ia : In inp 1 (n * n) fa) (Ib : In inp 2 (n * n) fb) (Z : FewRoom n np s) (z0 : (s.bufs.get 0).size = n * n * 8)
    (R : Regs s [34, 22, 13, 12, 10, 0] [n - n % 16, n, n, 0, np, n]) (ok : s.ok = true)
    (hv : ∀ i j, i < n → j < n → dot fa fb n i j n = v (i * n + j)) :
    ((block [packb, strips]).exec inp s).ok = true ∧ Boxed v (n * n) ((block [packb, strips]).exec inp s) := by
  obtain ⟨hn, hP, nnp, npn⟩ := id D
  unfold few at hn
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r34, r22, r13, r12, r10, r0⟩ := R0
  obtain ⟨a1, a2⟩ := packb_ok (s := s) (k0 := 0) (kn := n) (P := P) (ld := n) Ib (by omega) hn (Nat.le_refl n) (by omega)
    (by omega) (by rw [Z.z1, hP]) (by simp only [Regs, List.map, r0, r10, r12, r13, r22, hP]) ok
  have R1 : Regs (packb.exec inp s) [0, 10, 12, 13, 22, 34] [n, np, 0, n, n, n - n % 16] :=
    Regs.exec (by simp only [Regs, List.map, r0, r10, r12, r13, r22, r34]) (by decide +kernel)
  exact fewStrips_ok D Ia (Z.exec inp packb) ((exec_size _ _ _ _).trans z0) R1 a1 a2 hv

end LeanNative.Loop.E3
