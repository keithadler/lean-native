import LeanNative.Roadmap.Loop.MatmulTile

/-! # `matmulK`: the tile in place, and the loops over blocks -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

/-- The sizes: `np` columns and `mp` rows after rounding, stride `ld`, `C` rows in a block of `a`. -/
structure Dim (n np mp ld C P M : Nat) : Prop where
  hn : n < 2 ^ 20
  hP : np = P * 48
  nnp : n ≤ np
  npn : np < n + 48
  hM : mp = M * 6
  nmp : n ≤ mp
  mpn : mp < n + 6
  hld : ld = min 256 np
  hC : C = min mp 96

/-- The sizes of the private buffers. -/
structure Room (np mp ld C : Nat) (s : St) : Prop where
  z1 : (s.bufs.get 1).size = np * ld * 4
  z2 : (s.bufs.get 2).size = C * ld * 4
  z3 : (s.bufs.get 3).size = mp * np * 4

theorem Room.around {np mp ld C x : Nat} {s t : St} {b : Stmt} (h : Room np mp ld C s) (A : Around b x s t) :
    Room np mp ld C t := ⟨(A.size 1).trans h.z1, (A.size 2).trans h.z2, (A.size 3).trans h.z3⟩

theorem Room.exec {np mp ld C : Nat} {s : St} (h : Room np mp ld C s) (inp : Nat → ByteArray) (b : Stmt) :
    Room np mp ld C (b.exec inp s) :=
  ⟨(exec_size _ _ _ _).trans h.z1, (exec_size _ _ _ _).trans h.z2, (exec_size _ _ _ _).trans h.z3⟩

theorem Regs.set {inp : Nat → ByteArray} {s : St} {ks vs : List Nat} (R : Regs s ks vs) {i x : Nat} {e : Q}
    (h : EvN s.vars e x) (hi : i ∉ ks) : Regs ((Stmt.set .i64 i e).exec inp s) (i :: ks) (x :: vs) := by
  obtain ⟨a, b⟩ := set_ok (inp := inp) (i := i) h
  show rg _ i :: ks.map (rg _) = x :: vs
  rw [a]
  exact congrArg _ (R.to fun j hj => b j fun e => hi (by rw [← e]; exact hj))

/-! ## A tile -/

/-- Row `i` of the tile starts here. -/
def org (np p x i : Nat) : Nat := (x + i) * np + p * 48

theorem tileSet_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M kn p i0 r : Nat} (D : Dim n np mp ld C P M)
    (hp : p < P) (hr : r + 6 ≤ C) (hi : i0 + r + 6 ≤ mp)
    (R : Regs s [10, 13, 14, 16, 17, 22] [np, kn, p * 48, i0, i0 + r, ld]) :
    ((block tileSet).exec inp s).ok = s.ok ∧ ((block tileSet).exec inp s).bufs = s.bufs ∧
      Regs ((block tileSet).exec inp s) [33, 35, 32, 31, 30, 10, 13, 14, 16, 17, 22]
        [p * 48 * ld * 4, ld * 4, r * ld * 4, np * 4, ((i0 + r) * np + p * 48) * 4, np, kn, p * 48, i0, i0 + r, ld] := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D
  have m1 : (i0 + r) * np ≤ (2 ^ 20 + 6) * (2 ^ 20 + 48) := Nat.mul_le_mul (by omega) (by omega)
  have m2 : r * ld ≤ 96 * 256 := Nat.mul_le_mul (by omega) (by omega)
  have m3 : p * 48 * ld ≤ (2 ^ 20 + 48) * 256 := Nat.mul_le_mul (by omega) (by omega)
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r10, r13, r14, r16, r17, r22⟩ := R0
  have R1 := R.set (inp := inp) (i := 30) (e := (q 17 * q 10 + q 14) * c 4) (x := ((i0 + r) * np + p * 48) * 4)
    (by ev [r10, r14, r17]) (by decide)
  have R0 := R1
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r30, r10, r13, r14, r16, r17, r22⟩ := R0
  have R2 := R1.set (inp := inp) (i := 31) (e := q 10 * c 4) (x := np * 4) (by ev [r10]) (by decide)
  have R0 := R2
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r31, r30, r10, r13, r14, r16, r17, r22⟩ := R0
  have R3 := R2.set (inp := inp) (i := 32) (e := (q 17 - q 16) * q 22 * c 4) (x := r * ld * 4)
    (by have : i0 + r - i0 = r := by omega
        ev [r16, r17, r22, this]) (by decide)
  have R0 := R3
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r32, r31, r30, r10, r13, r14, r16, r17, r22⟩ := R0
  have R4 := R3.set (inp := inp) (i := 35) (e := q 22 * c 4) (x := ld * 4) (by ev [r22]) (by decide)
  have R0 := R4
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r35, r32, r31, r30, r10, r13, r14, r16, r17, r22⟩ := R0
  exact R4.set (inp := inp) (i := 33) (e := q 14 * q 22 * c 4) (x := p * 48 * ld * 4) (by ev [r14, r22]) (by decide)

theorem cell_ev {u : St} {np p x i h : Nat} (hi : i < 6) (hh : h < 3) (b1 : (x * np + p * 48) * 4 ≤ 2 ^ 50) (b2 : np ≤ 2 ^ 21)
    (r30 : rg u 30 = (x * np + p * 48) * 4) (r31 : rg u 31 = np * 4) :
    EvN u.vars (cell i h) ((org np p x i + 16 * h) * 4) := by
  have e : org np p x i = x * np + i * np + p * 48 := by rw [org, Nat.add_mul]
  rw [e]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases ‹i = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases ‹h = 0 ∨ _› with rfl | rfl | rfl <;>
    (unfold cell; ev [r30, r31])

theorem stepA_ev {u : St} {ld r i k : Nat} (hi : i < 6) (b1 : r * ld ≤ 96 * 1024) (b2 : ld ≤ 1024) (hk : k < 1024)
    (r32 : rg u 32 = r * ld * 4) (r35 : rg u 35 = ld * 4) (r15 : rg u 15 = k) :
    EvN u.vars (q 32 + q 15 * c 4 + c i * q 35) (((r + i) * ld + k) * 4) := by
  rw [Nat.add_mul r i ld]
  generalize r * ld = y at b1 r32 ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> ev [r32, r35, r15]

theorem stepB_ev {u : St} {ld p h k : Nat} (hh : h < 3) (b1 : p * 48 * ld ≤ (2 ^ 20 + 48) * 1024) (hk : k < 1024)
    (r33 : rg u 33 = p * 48 * ld * 4) (r15 : rg u 15 = k) :
    EvN u.vars (q 33 + q 15 * c 192 + c (64 * h)) ((48 * (p * ld + k) + 16 * h) * 4) := by
  have m := Nat.mul_right_comm p 48 ld
  have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases this with rfl | rfl | rfl <;> ev [r33, r15]

theorem Held.setVar {G : Nat → Nat → W32} {t : St} (H : Held G t) (x : Nat) (a : BitVec 64) :
    Held G (t.setVar (.i64, x) a) := fun i h hi hh =>
  (setVar_ne (u := (.vec 16 .i32, acc i h)) (v := (.i64, x)) t a (by simp)).trans (H i h hi hh)

theorem org_inj {np p P x i i' j j' : Nat} (hP : np = P * 48) (hp : p < P) (hj : j < 48) (hj' : j' < 48)
    (e : org np p x i + j = org np p x i' + j') : i = i' ∧ j = j' := by
  unfold org at e
  have := two_idx (ld := np) (p := x + i) (p' := x + i') (k := p * 48 + j) (k' := p * 48 + j') (by omega) (by omega) (by omega)
  omega

/-- The sums on top of what the vectors hold, stored at the tile whose first row is row `x` of buffer 3. -/
theorem tileSum_ok {inp : Nat → ByteArray} {s : St} {np ld C P kn p x r : Nat} {G : Nat → Nat → W32} (hP : np = P * 48)
    (hnp : np ≤ 2 ^ 21) (hld : ld ≤ 1024) (hk : kn ≤ ld) (hp : p < P) (hr : r + 6 ≤ C) (hC : C ≤ 96)
    (hx : (x * np + p * 48) * 4 ≤ 2 ^ 50) (m3 : p * 48 * ld ≤ (2 ^ 20 + 48) * 1024)
    (z1 : (s.bufs.get 1).size = np * ld * 4) (z2 : (s.bufs.get 2).size = C * ld * 4)
    (fit : ∀ i, i < 6 → (org np p x i + 48) * 4 ≤ (s.bufs.get 3).size)
    (R : Regs s [33, 35, 32, 31, 30, 13] [p * 48 * ld * 4, ld * 4, r * ld * 4, np * 4, (x * np + p * 48) * 4, kn])
    (ok : s.ok = true) (H : Held G s) :
    ((block tileSum).exec inp s).ok = true ∧
      (∀ i j, i < 6 → j < 48 → rd .i32 (((block tileSum).exec inp s).bufs.get 3) (org np p x i + j) =
        G i j + sumTo (fun k => rd .i32 (s.bufs.get 1) (48 * (p * ld + k) + j) * rd .i32 (s.bufs.get 2) ((r + i) * ld + k)) kn) ∧
      ∀ y, (∀ i j, i < 6 → j < 48 → y ≠ org np p x i + j) →
        rd .i32 (((block tileSum).exec inp s).bufs.get 3) y = rd .i32 (s.bufs.get 3) y := by
  rw [tileSum, exec_block_cons]
  have m2 : r * ld ≤ 96 * 1024 := Nat.mul_le_mul (by omega) hld
  have cells : ∀ u, Regs u [33, 35, 32, 31, 30, 13] [p * 48 * ld * 4, ld * 4, r * ld * 4, np * 4, (x * np + p * 48) * 4, kn] →
      ∀ i h, i < 6 → h < 3 → EvN u.vars (cell i h) ((org np p x i + 16 * h) * 4) := by
    intro u R i h hi hh
    simp only [Regs, List.map, List.cons.injEq, and_true] at R
    exact cell_ev hi hh hx hnp R.2.2.2.2.1 R.2.2.2.1
  have r13 : rg s 13 = kn := by
    simp only [Regs, List.map, List.cons.injEq, and_true] at R; exact R.2.2.2.2.2
  let F := fun i j k => rd .i32 (s.bufs.get 1) (48 * (p * ld + k) + j) * rd .i32 (s.bufs.get 2) ((r + i) * ld + k)
  have key := for_rule (inp := inp) (x := 15) (lo := c 0) (hi := q 13) (step := c 1) (s := s) (body := block tileStep)
    (fun m t => t.bufs = s.bufs ∧ Held (fun i j => G i j + sumTo (F i j) m) t)
    (.lit 0 (by omega)) (.var r13) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun m t a h => ⟨h.1, h.2.setVar _ _⟩)
    ⟨rfl, fun i h hi hh => (H i h hi hh).trans (L16_congr fun l _ => (BitVec.add_zero _).symm)⟩ ?_
  · rw [trip_one] at key
    have R3 : Regs ((for' 15 (c 0) (q 13) 1 tileStep).exec inp s) _ _ := R.exec (by decide +kernel)
    change ((for' 15 (c 0) (q 13) 1 tileStep).exec inp s).ok = true ∧ ((for' 15 (c 0) (q 13) 1 tileStep).exec inp s).bufs = _ ∧
      Held _ ((for' 15 (c 0) (q 13) 1 tileStep).exec inp s) at key
    generalize (for' 15 (c 0) (q 13) 1 tileStep).exec inp s = s3 at key R3 ⊢
    obtain ⟨o3, b3, H3⟩ := key
    obtain ⟨a1, a2, a3⟩ := tileStore_ok (inp := inp) (s := s3) (o := org np p x)
      (fun i h t hi hh S => cells t (R3.to fun i _ => S i) i h hi hh) (by rw [b3]; exact fit)
      (fun i i' j j' _ _ hj hj' e => org_inj hP hp hj hj' e) H3
    exact ⟨a1.trans o3, a2, fun x hx => (a3 x hx).trans (by rw [b3])⟩
  · intro m t hm ⟨T1, T2⟩ ht A h15
    rw [Nat.zero_add, Nat.mul_one] at hm h15
    have R3 := R.around A (by decide +kernel)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R3
    obtain ⟨r33, r35, r32, _⟩ := R3
    have hb := idx_lt (k := m) (ld := ld) hp (by omega)
    have hsz : P * 48 * ld = 48 * (P * ld) := by rw [Nat.mul_comm P, Nat.mul_assoc]
    rw [hP] at z1
    obtain ⟨S, H⟩ := tileStep_ok (inp := inp) (s := t) (b := 48 * (p * ld + m)) (a := fun i => (r + i) * ld + m)
      (fun h u hh S => stepB_ev hh m3 (by omega) ((S.rg 33).trans r33) ((S.rg 15).trans h15))
      (fun i u hi S => stepA_ev hi m2 (by omega) (by omega) ((S.rg 32).trans r32) ((S.rg 35).trans r35) ((S.rg 15).trans h15))
      (by rw [T1]; omega)
      (fun i hi => by
        have := idx_lt (p := r + i) (P := C) (k := m) (ld := ld) (by omega) (by omega)
        rw [T1]; omega) T2
    refine ⟨S.ok.trans ht, S.bufs.trans T1, fun i h hi hh => (H i h hi hh).trans (L16_congr fun l _ => ?_)⟩
    rw [T1]
    exact BitVec.add_assoc _ _ _

theorem tile_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M kn p i0 r : Nat} (D : Dim n np mp ld C P M)
    (hk : kn ≤ ld) (hp : p < P) (hr : r + 6 ≤ C) (hi : i0 + r + 6 ≤ mp) (Z : Room np mp ld C s)
    (R : Regs s [10, 13, 14, 16, 17, 22] [np, kn, p * 48, i0, i0 + r, ld]) (ok : s.ok = true) :
    ((block tile).exec inp s).ok = true ∧
      (∀ i j, i < 6 → j < 48 → rd .i32 (((block tile).exec inp s).bufs.get 3) (org np p (i0 + r) i + j) =
        rd .i32 (s.bufs.get 3) (org np p (i0 + r) i + j) + sumTo (fun k =>
          rd .i32 (s.bufs.get 1) (48 * (p * ld + k) + j) * rd .i32 (s.bufs.get 2) ((r + i) * ld + k)) kn) ∧
      ∀ x, (∀ i j, i < 6 → j < 48 → x ≠ org np p (i0 + r) i + j) →
        rd .i32 (((block tile).exec inp s).bufs.get 3) x = rd .i32 (s.bufs.get 3) x := by
  obtain ⟨o1, b1, R1⟩ := tileSet_ok (inp := inp) D hp hr hi R
  rw [tile, exec_append, exec_append]
  generalize (block tileSet).exec inp s = s1 at o1 b1 R1 ⊢
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D
  have m1 : (i0 + r) * np ≤ (2 ^ 20 + 6) * (2 ^ 20 + 48) := Nat.mul_le_mul (by omega) (by omega)
  have m3 : p * 48 * ld ≤ (2 ^ 20 + 48) * 1024 := Nat.mul_le_mul (by omega) (by omega)
  have fit : ∀ i, i < 6 → (org np p (i0 + r) i + 48) * 4 ≤ (s.bufs.get 3).size := by
    intro i hi'
    have := word_le (sz := np) (show i0 + r + i < mp by omega)
    have := Z.z3
    unfold org; omega
  obtain ⟨S2, H2⟩ := tileLoad_ok (inp := inp) (s := s1) (o := org np p (i0 + r))
    (fun i h t hi hh S => by
      have R := S.regs R1
      simp only [Regs, List.map, List.cons.injEq, and_true] at R
      exact cell_ev hi hh (by omega) (by omega) R.2.2.2.2.1 R.2.2.2.1) (by rw [b1]; exact fit)
  generalize (block tileLoad).exec inp s1 = s2 at S2 H2 ⊢
  have R2 := S2.regs R1
  simp only [Regs, List.map, List.cons.injEq, and_true] at R2
  obtain ⟨r33, r35, r32, r31, r30, _, r13, _⟩ := R2
  have b2 : s2.bufs = s.bufs := S2.bufs.trans b1
  rw [b1] at H2
  have key := tileSum_ok (inp := inp) (s := s2) (C := C) (x := i0 + r) hP (by omega) (by omega) hk hp hr (by omega) (by omega) m3
    (by rw [b2]; exact Z.z1) (by rw [b2]; exact Z.z2) (by rw [b2]; exact fit)
    (by simp only [Regs, List.map, r33, r35, r32, r31, r30, r13]) (S2.ok.trans (o1.trans ok)) H2
  rw [b2] at key
  exact key

end LeanNative.Loop.E3
