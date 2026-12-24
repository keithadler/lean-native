import LeanNative.Roadmap.Loop.MatmulBlock

/-! # `matmulK`: the loops over blocks -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

theorem nat_minQ (env : Env) (a b : Q) : nat env (minQ a b) = min (nat env a) (nat env b) := nat_min env a b
theorem vb_minQ (env : Env) (a b : Q) : vb env (minQ a b) = (vb env a ∧ vb env b) := vb_min env a b

/-- Cells of the result: `X` where `D` holds, `A0` elsewhere. -/
def Grid (n np : Nat) (A0 X : Nat → Nat → W32) (D : Nat → Nat → Prop) (t : St) : Prop :=
  ∀ i j, i < n → j < n → (D i j → rd .i32 (t.bufs.get 3) (i * np + j) = X i j) ∧
    (¬ D i j → rd .i32 (t.bufs.get 3) (i * np + j) = A0 i j)

theorem Grid.congr {n np : Nat} {A0 X : Nat → Nat → W32} {D D' : Nat → Nat → Prop} {t : St} (G : Grid n np A0 X D t)
    (h : ∀ i j, i < n → j < n → (D i j ↔ D' i j)) : Grid n np A0 X D' t := fun i j hi hj =>
  ⟨fun d => (G i j hi hj).1 ((h i j hi hj).2 d), fun d => (G i j hi hj).2 fun e => d ((h i j hi hj).1 e)⟩

theorem Grid.to {n np : Nat} {A0 X : Nat → Nat → W32} {D : Nat → Nat → Prop} {s t : St} (G : Grid n np A0 X D s)
    (h : t.bufs.get 3 = s.bufs.get 3) : Grid n np A0 X D t := by unfold Grid; rw [h]; exact G

theorem Packed.to {f : Nat → W32} {n ld k0 kn p : Nat} {s t : St} (G : Packed f n ld k0 kn p s)
    (h : t.bufs.get 1 = s.bufs.get 1) : Packed f n ld k0 kn p t := by unfold Packed; rw [h]; exact G

theorem PackedA.to {f : Nat → W32} {n ld k0 kn i0 m : Nat} {s t : St} (G : PackedA f n ld k0 kn i0 m s)
    (h : t.bufs.get 2 = s.bufs.get 2) : PackedA f n ld k0 kn i0 m t := by unfold PackedA; rw [h]; exact G

/-- The part of cell `(i, j)` from the `k` of one block. -/
def part (fa fb : Nat → W32) (n k0 kn i j : Nat) : W32 :=
  sumTo (fun k => fb ((k0 + k) * n + j) * fa (i * n + (k0 + k))) kn

theorem panelRows_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M k0 kn p i0 i1 g : Nat} {fa fb : Nat → W32}
    {A0 X : Nat → Nat → W32} (D : Dim n np mp ld C P M) (hk : kn ≤ ld) (hp : p < P) (h0 : i0 = g * 96)
    (h1 : i1 = min (i0 + 96) n) (hi : i0 < n) (Z : Room np mp ld C s)
    (R : Regs s [10, 13, 14, 16, 20, 22] [np, kn, p * 48, i0, i1, ld]) (ok : s.ok = true)
    (B : Packed fb n ld k0 kn P s) (A : PackedA fa n ld k0 kn i0 (i1 - i0) s)
    (hX : ∀ i j, X i j = A0 i j + part fa fb n k0 kn i j)
    (G : Grid n np A0 X (fun i j => i < i0 ∨ i < i0 + 96 ∧ j < p * 48) s) :
    ((for' 17 (q 16) (q 20) 6 tile).exec inp s).ok = true ∧
      Grid n np A0 X (fun i j => i < i0 ∨ i < i0 + 96 ∧ j < (p + 1) * 48) ((for' 17 (q 16) (q 20) 6 tile).exec inp s) := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r10, r13, r14, r16, r20, r22⟩ := R0
  have D0 := D
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D0
  have key := for_rule (inp := inp) (x := 17) (lo := q 16) (hi := q 20) (step := c 6) (s := s) (body := block tile)
    (fun m t => Grid n np A0 X (fun i j => i < i0 ∨ i < i0 + 96 ∧ (j < p * 48 ∨ j < p * 48 + 48 ∧ i < i0 + m * 6)) t)
    (.var r16) (.var r20) (.lit 6 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (G.congr fun i j _ _ => by omega) ?_
  · have tr := trip_le (l := i0) (h := i1) (d := 6) (by omega) (by omega)
    exact ⟨key.1, key.2.congr fun i j _ _ => by omega⟩
  · intro m t hm T ht Ar h17
    have R1 := R.around Ar (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r10, r13, r14, r16, r20, r22⟩ := R1
    have h17 : rg t 17 = i0 + m * 6 := h17
    obtain ⟨a1, a2, a3⟩ := tile_ok (inp := inp) (s := t) (r := m * 6) (i0 := i0) D hk hp (by omega) (by omega) (Z.around Ar)
      (by simp only [Regs, List.map, r10, r13, r14, r16, r22, h17]) ht
    generalize (block tile).exec inp t = u at a1 a2 a3 ⊢
    refine ⟨a1, fun i j hi hj => ?_⟩
    have B' := B.to (Ar.bufs 1 (by decide +kernel))
    have A' := A.to (Ar.bufs 2 (by decide +kernel))
    by_cases d : i0 + m * 6 ≤ i ∧ i < i0 + m * 6 + 6 ∧ p * 48 ≤ j ∧ j < p * 48 + 48
    · obtain ⟨i', rfl⟩ : ∃ i', i = i0 + m * 6 + i' := ⟨i - (i0 + m * 6), by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = p * 48 + j' := ⟨j - p * 48, by omega⟩
      refine ⟨fun _ => ?_, fun h => absurd (show _ ∨ _ by omega) h⟩
      have e := a2 i' j' (by omega) (by omega)
      have o := (T _ _ hi hj).2 (by omega)
      unfold org at e
      rw [Nat.add_assoc] at e
      rw [e, o, hX]
      refine congrArg _ (sumTo_congr fun k hk' => ?_)
      rw [B' p k j' hp hk' (by omega) hj, A' (m * 6 + i') k (by omega) hk']
      rw [show i0 + (m * 6 + i') = i0 + m * 6 + i' by omega]
    · have e := a3 (i * np + j) (fun i' j' hi' hj' e => d (by
        unfold org at e
        have := idx_lt (p := p) (P := P) (k := j') (ld := 48) hp hj'
        have := two_idx (ld := np) (p := i) (k := j) (p' := i0 + m * 6 + i') (k' := p * 48 + j') (by omega) (by omega) (by omega)
        omega))
      rw [e]
      exact ⟨fun h => (T i j hi hj).1 (by omega), fun h => (T i j hi hj).2 (by omega)⟩

theorem panels_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M k0 kn i0 i1 g : Nat} {fa fb : Nat → W32}
    {A0 X : Nat → Nat → W32} (D : Dim n np mp ld C P M) (hk : kn ≤ ld) (h0 : i0 = g * 96)
    (h1 : i1 = min (i0 + 96) n) (hi : i0 < n) (Z : Room np mp ld C s)
    (R : Regs s [10, 13, 16, 20, 22] [np, kn, i0, i1, ld]) (ok : s.ok = true)
    (B : Packed fb n ld k0 kn P s) (A : PackedA fa n ld k0 kn i0 (i1 - i0) s)
    (hX : ∀ i j, X i j = A0 i j + part fa fb n k0 kn i j)
    (G : Grid n np A0 X (fun i _ => i < i0) s) :
    ((for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]).exec inp s).ok = true ∧
      Grid n np A0 X (fun i _ => i < i0 + 96) ((for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]).exec inp s) := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r10, r13, r16, r20, r22⟩ := R0
  have D0 := D
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D0
  have key := for_rule (inp := inp) (x := 14) (lo := c 0) (hi := q 10) (step := c 48) (s := s)
    (body := block [for' 17 (q 16) (q 20) 6 tile])
    (fun p t => Grid n np A0 X (fun i j => i < i0 ∨ i < i0 + 96 ∧ j < p * 48) t)
    (.lit 0 (by omega)) (.var r10) (.lit 48 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (G.congr fun i j _ _ => by omega) ?_
  · rw [hP, trip_mul (by omega), ← hP] at key
    exact ⟨key.1, key.2.congr fun i j _ _ => by omega⟩
  · intro p t hp T ht Ar h14
    rw [Nat.zero_add] at hp h14
    have h14 : rg t 14 = p * 48 := h14
    have R1 := R.around Ar (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r10, r13, r16, r20, r22⟩ := R1
    exact panelRows_ok D hk (by omega) h0 h1 hi (Z.around Ar)
      (by simp only [Regs, List.map, r10, r13, r16, r20, r22, h14]) ht (B.to (Ar.bufs 1 (by decide +kernel)))
      (A.to (Ar.bufs 2 (by decide +kernel))) hX T

/-- One block of `k`. -/
theorem rows_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M k0 kn : Nat} {fa fb : Nat → W32}
    {A0 X : Nat → Nat → W32} (D : Dim n np mp ld C P M) (I : In inp 1 (n * n) fa) (hk : kn ≤ ld) (hkn : k0 + kn ≤ n)
    (Z : Room np mp ld C s) (R : Regs s [0, 10, 12, 13, 22] [n, np, k0, kn, ld]) (ok : s.ok = true)
    (B : Packed fb n ld k0 kn P s) (hX : ∀ i j, X i j = A0 i j + part fa fb n k0 kn i j)
    (hA : ∀ i j, i < n → j < n → rd .i32 (s.bufs.get 3) (i * np + j) = A0 i j) :
    ((for' 16 (c 0) (q 0) 96 [.set .i64 20 (minQ (q 16 + c 96) (q 0)), packa,
        for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]]).exec inp s).ok = true ∧
      ∀ i j, i < n → j < n → rd .i32 (((for' 16 (c 0) (q 0) 96 [.set .i64 20 (minQ (q 16 + c 96) (q 0)), packa,
        for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]]).exec inp s).bufs.get 3) (i * np + j) = X i j := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r10, r12, r13, r22⟩ := R0
  have D0 := D
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D0
  have key := for_rule (inp := inp) (x := 16) (lo := c 0) (hi := q 0) (step := c 96) (s := s)
    (body := block [.set .i64 20 (minQ (q 16 + c 96) (q 0)), packa,
        for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]])
    (fun m t => Grid n np A0 X (fun i _ => i < m * 96) t)
    (.lit 0 (by omega)) (.var r0) (.lit 96 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun i j hi hj => ⟨fun h => absurd h (by omega), fun _ => hA i j hi hj⟩) ?_
  · have tr := trip_le (l := 0) (h := n) (d := 96) (by omega) (by omega)
    exact ⟨key.1, fun i j hi hj => (key.2 i j hi hj).1 (by omega)⟩
  · intro g t hg T ht Ar h16
    rw [Nat.zero_add] at hg h16
    have h16 : rg t 16 = g * 96 := h16
    have R1 := R.around Ar (by decide +kernel)
    have R0 := R1
    simp only [Regs, List.map, List.cons.injEq, and_true] at R0
    obtain ⟨r0, r10, r12, r13, r22⟩ := R0
    have R2 : Regs t [16, 0, 10, 12, 13, 22] [g * 96, n, np, k0, kn, ld] := by
      simp only [Regs, List.map, r0, r10, r12, r13, r22, h16]
    have R3 := R2.set (inp := inp) (i := 20) (e := minQ (q 16 + c 96) (q 0)) (x := min (g * 96 + 96) n)
      (by ev [nat_minQ, vb_minQ, r0, h16]) (by decide)
    rw [exec_block_cons, exec_block_cons, exec_block_cons]
    have Z1 : Room np mp ld C ((Stmt.set .i64 20 (minQ (q 16 + c 96) (q 0))).exec inp t) := (Z.around Ar).exec inp _
    have B1 : Packed fb n ld k0 kn P ((Stmt.set .i64 20 (minQ (q 16 + c 96) (q 0))).exec inp t) :=
      B.to (Ar.bufs 1 (by decide +kernel))
    have T1 : Grid n np A0 X (fun i _ => i < g * 96) ((Stmt.set .i64 20 (minQ (q 16 + c 96) (q 0))).exec inp t) := T
    have ok1 : ((Stmt.set .i64 20 (minQ (q 16 + c 96) (q 0))).exec inp t).ok = true := ht
    generalize (Stmt.set .i64 20 (minQ (q 16 + c 96) (q 0))).exec inp t = t1 at R3 Z1 B1 T1 ok1 ⊢
    simp only [Regs, List.map, List.cons.injEq, and_true] at R3
    obtain ⟨r20, r16, r0, r10, r12, r13, r22⟩ := R3
    obtain ⟨a1, a2⟩ := packa_ok (s := t1) (i0 := g * 96) (i1 := min (g * 96 + 96) n) (C := C) I hn (by omega) hk hkn
      (by omega) (by omega) (by omega) (by omega) Z1.z2 (by simp only [Regs, List.map, r0, r12, r13, r16, r20, r22]) ok1
    have R4 : Regs (packa.exec inp t1) [10, 13, 16, 20, 22] [np, kn, g * 96, min (g * 96 + 96) n, ld] :=
      Regs.exec (by simp only [Regs, List.map, r10, r13, r16, r20, r22]) (by decide +kernel)
    have B2 := B1.to (exec_bufs inp packa (b := 1) (by decide +kernel) t1)
    have T2 := T1.to (exec_bufs inp packa (b := 3) (by decide +kernel) t1)
    have Z2 := Z1.exec inp packa
    generalize packa.exec inp t1 = t2 at a1 a2 R4 B2 T2 Z2 ⊢
    obtain ⟨b1, b2⟩ := panels_ok (inp := inp) D hk rfl rfl hg Z2 R4 a1 B2 a2 hX T2
    exact ⟨b1, b2.congr fun i j _ _ => by omega⟩

/-- A cell of the product. -/
def dot (fa fb : Nat → W32) (n i j : Nat) (m : Nat) : W32 := part fa fb n 0 m i j

theorem dot_add (fa fb : Nat → W32) (n i j k0 kn : Nat) :
    dot fa fb n i j (k0 + kn) = dot fa fb n i j k0 + part fa fb n k0 kn i j := by
  refine (sumTo_add _ _ _).trans (congrArg _ (sumTo_congr fun k _ => ?_))
  rw [Nat.zero_add]

theorem mulK_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M : Nat} {fa fb : Nat → W32}
    (D : Dim n np mp ld C P M) (Ia : In inp 1 (n * n) fa) (Ib : In inp 2 (n * n) fb)
    (Z : Room np mp ld C s) (R : Regs s [0, 10, 22] [n, np, ld]) (ok : s.ok = true)
    (hA : ∀ i j, i < n → j < n → rd .i32 (s.bufs.get 3) (i * np + j) = 0) :
    (mulK.exec inp s).ok = true ∧
      ∀ i j, i < n → j < n → rd .i32 ((mulK.exec inp s).bufs.get 3) (i * np + j) = dot fa fb n i j n := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r10, r22⟩ := R0
  have D0 := D
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D0
  have key := for_rule (inp := inp) (x := 12) (lo := c 0) (hi := q 0) (step := c 256) (s := s)
    (body := block [.set .i64 13 (minQ (c 256) (q 0 - q 12)), packb,
      for' 16 (c 0) (q 0) 96 [.set .i64 20 (minQ (q 16 + c 96) (q 0)), packa,
        for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]]])
    (fun m t => ∀ i j, i < n → j < n → rd .i32 (t.bufs.get 3) (i * np + j) = dot fa fb n i j (min (m * 256) n))
    (.lit 0 (by omega)) (.var r0) (.lit 256 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun i j hi hj => (hA i j hi hj).trans (by rw [show min (0 * 256) n = 0 by omega]; rfl)) ?_
  · have tr := trip_le (l := 0) (h := n) (d := 256) (by omega) (by omega)
    refine ⟨key.1, fun i j hi hj => (key.2 i j hi hj).trans ?_⟩
    rw [show min (trip 0 n 256 * 256) n = n by omega]
  · intro g t hg T ht Ar h12
    rw [Nat.zero_add] at hg h12
    have h12 : rg t 12 = g * 256 := h12
    have R1 := R.around Ar (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r10, r22⟩ := R1
    have R2 : Regs t [12, 0, 10, 22] [g * 256, n, np, ld] := by simp only [Regs, List.map, r0, r10, r22, h12]
    have R3 := R2.set (inp := inp) (i := 13) (e := minQ (c 256) (q 0 - q 12)) (x := min 256 (n - g * 256))
      (by ev [nat_minQ, vb_minQ, r0, h12]) (by decide)
    rw [exec_block_cons, exec_block_cons]
    have Z1 : Room np mp ld C ((Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t) := (Z.around Ar).exec inp _
    have T1 : ∀ i j, i < n → j < n → rd .i32 (((Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t).bufs.get 3)
      (i * np + j) = dot fa fb n i j (g * 256) := by
      have := T
      rw [show min (g * 256) n = g * 256 by omega] at this
      exact this
    have ok1 : ((Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t).ok = true := ht
    generalize (Stmt.set .i64 13 (minQ (c 256) (q 0 - q 12))).exec inp t = t1 at R3 Z1 T1 ok1 ⊢
    simp only [Regs, List.map, List.cons.injEq, and_true] at R3
    obtain ⟨r13, r12, r0, r10, r22⟩ := R3
    have hkn : g * 256 + min 256 (n - g * 256) = min ((g + 1) * 256) n := by omega
    have hk : min 256 (n - g * 256) ≤ ld := by omega
    generalize min 256 (n - g * 256) = kn at r13 hkn hk
    obtain ⟨a1, a2⟩ := packb_ok (s := t1) (k0 := g * 256) (kn := kn) (P := P) (ld := ld) Ib hn (by omega) hk (by omega)
      (by omega) (by rw [Z1.z1, hP]) (by simp only [Regs, List.map, r0, r10, r12, r13, r22, hP]) ok1
    have R4 : Regs (packb.exec inp t1) [0, 10, 12, 13, 22] [n, np, g * 256, kn, ld] :=
      Regs.exec (by simp only [Regs, List.map, r0, r10, r12, r13, r22]) (by decide +kernel)
    have T2 := T1
    rw [← exec_bufs inp packb (b := 3) (by decide +kernel) t1] at T2
    have Z2 := Z1.exec inp packb
    generalize packb.exec inp t1 = t2 at a1 a2 R4 T2 Z2 ⊢
    obtain ⟨b1, b2⟩ := rows_ok (inp := inp) (X := fun i j => dot fa fb n i j (min ((g + 1) * 256) n)) D Ia hk (by omega) Z2 R4 a1 a2
      (fun i j => by rw [← hkn]; exact dot_add _ _ _ _ _ _ _) T2
    exact ⟨b1, b2⟩

end LeanNative.Loop.E3
