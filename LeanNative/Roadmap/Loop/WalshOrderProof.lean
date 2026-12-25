import LeanNative.Roadmap.Loop.WalshOrderEight

/-!
# The two passes compute the Walsh transform

`twoPass_ok` is the theorem on the program. The arithmetic is `WalshP.row_two`, used twice: for the vectors, and for
the 16 lanes.
-/

namespace LeanNative.Loop.WalshO
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open _root_.Walsh (row val)
open LeanNative.Loop.Walsh (slots size_slots rd_slots)
open LeanNative.Loop.WalshP (addv subv laneStep Ix vget add_ev sub_ev vset_ev rg_exec rg_around row_congr row_two
  bv laneSteps_ok ite_iff ite_three two_stores)

/-! ## A vector for each row and column -/

/-- `u` is `s` but for the variables 18 and 19 and the words of buffer `b`. -/
structure Near (b : Nat) (s u : St) : Prop where
  ok : u.ok = true
  rg : ∀ n, n ≠ 18 → n ≠ 19 → rg u n = rg s n
  bufs : ∀ b', b' ≠ b → u.bufs.get b' = s.bufs.get b'
  size : (u.bufs.get b).size = (s.bufs.get b).size

/-- Two loops that store one vector in each round, at different places. -/
theorem each_ok {inp : Nat → ByteArray} {s : St} {b r g : Nat} {body : List Stmt} (at' : Nat → Nat → Nat)
    (f : Nat → Nat → Nat → W32) (ok : s.ok = true) (h1 : rg s 1 = r) (hr : r < 2 ^ 62) (hg : g < 2 ^ 62)
    (na : ∀ n, (Ty.i64, n) ∉ (block body).assigned) (nw : ∀ b', b' ≠ b → b' ∉ (block body).writes)
    (inj : ∀ {j i j' i'}, j < r → i < g → j' < r → i' < g → at' j i = at' j' i' → j = j' ∧ i = i')
    (hz : ∀ {j i}, j < r → i < g → (16 * at' j i + 16) * 4 ≤ (s.bufs.get b).size)
    (hb : ∀ u j i, Near b s u → rg u 18 = j → rg u 19 = i → j < r → i < g →
      ∃ v, (block body).exec inp u = putV v b (16 * at' j i) (f j i) ∧ v.ok = true ∧ v.bufs = u.bufs) :
    let w := (each g body).exec inp s
    w.ok = true ∧ (∀ y, (∀ j i, j < r → i < g → ¬(16 * at' j i ≤ y ∧ y < 16 * at' j i + 16)) →
        rd .i32 (w.bufs.get b) y = rd .i32 (s.bufs.get b) y) ∧
      ∀ j i l, j < r → i < g → l < 16 → rd .i32 (w.bufs.get b) (16 * at' j i + l) = f j i l := by
  let Same' := fun t : St => ∀ y, (∀ j i, j < r → i < g → ¬(16 * at' j i ≤ y ∧ y < 16 * at' j i + 16)) →
        rd .i32 (t.bufs.get b) y = rd .i32 (s.bufs.get b) y
  have key := for_rule (inp := inp) (x := 18) (lo := c 0) (hi := q 1) (step := c 1)
    (body := .for_ 19 (c 0) (c g) (c 1) (block body)) (s := s)
    (fun J t => Same' t ∧ ∀ j i l, j < r → i < g → l < 16 → j < J → rd .i32 (t.bufs.get b) (16 * at' j i + l) = f j i l)
    (.lit 0 (by omega)) (.var h1) (.lit 1 (by omega)) (by omega)
    (by omega) ok (fun _ _ _ h => h) ⟨fun _ _ => rfl, fun _ _ _ _ _ _ h => absurd h (by omega)⟩ ?_
  · rw [trip_one] at key
    exact ⟨key.1, key.2.1, fun j i l hj hi hl => key.2.2 j i l hj hi hl hj⟩
  · intro J t hJ ⟨O, T⟩ ht A h18
    rw [Nat.zero_add, Nat.mul_one] at hJ h18
    have key := for_rule (inp := inp) (x := 19) (lo := c 0) (hi := c g) (step := c 1) (body := block body) (s := t)
      (fun I t => Same' t ∧ ∀ j i l, j < r → i < g → l < 16 → (j < J ∨ j = J ∧ i < I) →
        rd .i32 (t.bufs.get b) (16 * at' j i + l) = f j i l)
      (.lit 0 (by omega)) (.lit g (by omega)) (.lit 1 (by omega)) (by omega)
      (by omega) ht (fun _ _ _ h => h) ⟨O, fun j i l hj hi hl h => T j i l hj hi hl (by omega)⟩ ?_
    · rw [trip_one] at key
      exact ⟨key.1, key.2.1, fun j i l hj hi hl h => key.2.2 j i l hj hi hl (by omega)⟩
    · intro I u hI ⟨O, T⟩ hu B h19
      rw [Nat.zero_add, Nat.mul_one] at hI h19
      obtain ⟨v, e, v1, v2⟩ := hb u J I
        ⟨hu, fun n h h' => (rg_around B h' (na _)).trans (rg_around A h (by simp [Stmt.assigned, na, h'])),
          fun b' h => (B.bufs b' (nw b' h)).trans (A.bufs b' (nw b' h)), (B.size b).trans (A.size b)⟩
        ((rg_around B (by decide) (na _)).trans h18) h19 hJ hI
      have z : (16 * at' J I + 16) * 4 ≤ (v.bufs.get b).size := by
        rw [v2, B.size b, A.size b]; exact hz hJ hI
      rw [e]
      refine ⟨v1, fun y hy => ?_, fun j i l hj hi hl h => ?_⟩
      · rw [rd_putV z, ite_eq_right (hy J I hJ hI), v2]; exact O y hy
      · rw [rd_putV z, v2]
        by_cases h' : at' j i = at' J I
        · obtain ⟨rfl, rfl⟩ := inj hj hi hJ hI h'
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
        · rw [ite_eq_right (by omega)]
          refine T j i l hj hi hl ?_
          rcases h with h | ⟨rfl, h⟩
          · exact Or.inl h
          · refine Or.inr ⟨rfl, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
            · exact h
            · exact absurd rfl h'

/-! ## The first pass -/

/-- All groups are done: each column is transformed. -/
theorem LevC.done {f A : Nat → UInt32} {g ρ : Nat} (L : LevC f g (2 ^ ρ) ρ A) {j v : Nat} (hj : j < 2 ^ ρ) (hv : v < g) :
    A (g * j + v) = row (2 ^ ρ) j fun j' => f (g * j' + v) := by
  have := L v hv 0 j (by omega) hj
  simpa only [Nat.zero_mul, Nat.zero_add, Walsh.T] using this

/-- What the first pass leaves in the lower half of the output. -/
def Mid (f : Nat → UInt32) (B r : Nat) (V : Nat) (t : St) : Prop :=
  ∀ j v l, j < r → v < V → l < 16 → rd .i32 (t.bufs.get 0) (16 * (v + j * B) + l) =
    (row r j fun j' => f (16 * (v + j' * B) + l)).toBitVec

theorem gather_as {B g n : Nat} : (Ty.i64, n) ∉ (block (slots16 0 (far B * c 128) 50 ++
    [.vstore 16 .i32 1 (near g * c 64) (unbox16 50)])).assigned := by
  simp [slots16, block, Stmt.assigned]
theorem scatter_as {B g n : Nat} : (Ty.i64, n) ∉ (block [.vload 16 .i32 50 (.priv 1) (near g * c 64),
    .vstore 16 .i32 0 (far B * c 64) (w 50)]).assigned := by
  simp [block, Stmt.assigned]

section
variable {inp : Nat → ByteArray} {f : Nat → UInt32} {B g r ρ C : Nat}

theorem passA_round {s : St} {k : Nat} (hB : B = C * g) (hr : r = 2 ^ ρ) (hρ : ρ ≤ 33) (hg : 0 < g)
    (I : E3.In inp 0 (16 * (r * B)) fun i => (f i).toBitVec) (hz : r * B * 128 < 2 ^ 62) (hk : k < C)
    (ok : s.ok = true) (z0 : (s.bufs.get 0).size = r * B * 128) (z1 : (s.bufs.get 1).size = r * g * 64)
    (r1 : rg s 1 = r) (r14 : rg s 14 = r * g) (r17 : rg s 17 = k * g) (r21 : rg s 21 = 0) (M : Mid f B r (k * g) s) :
    let t := (Stmt.seq (gather B g) (.seq (block (groups 1 g)) (scatter B g))).exec inp s
    t.ok = true ∧ Mid f B r ((k + 1) * g) t := by
  have kg : k * g + g ≤ B := by rw [hB]; exact word_le hk
  have hr0 : 0 < r := hr ▸ Nat.two_pow_pos ρ
  have rB : B ≤ r * B := Nat.le_mul_of_pos_left _ hr0
  have rr : r ≤ r * B := Nat.le_mul_of_pos_right _ (by omega)
  have rg' : r * g ≤ r * B := Nat.mul_le_mul_left r (by omega)
  have hfar : ∀ {j i}, j < r → i < g → k * g + i + j * B < r * B := fun {j i} hj hi => by
    have := word_le (sz := B) hj; omega
  have hnear : ∀ {j i}, j < r → i < g → j * g + i < r * g := fun {j i} hj hi => idx_lt hj hi
  have ef : ∀ {v : St} {j i}, rg v 17 = k * g → rg v 18 = j → rg v 19 = i → j < r → i < g →
      EvN v.vars (far B) (k * g + i + j * B) := fun {v j i} a b d hj hi => by
    have := hfar hj hi
    exact (EvN.add (a := q 17) (b := q 19) a d (by omega)).add (EvN.mul (a := q 18) b (.lit B (by omega)) (by omega)) (by omega)
  have en : ∀ {v : St} {j i}, rg v 18 = j → rg v 19 = i → j < r → i < g →
      EvN v.vars (near g * c 64) (16 * (j * g + i) * 4) := fun {v j i} b d hj hi => by
    have := hnear hj hi
    exact (((EvN.mul (a := q 18) b (.lit g (by omega)) (by omega)).add (b := q 19) d (by omega)).mul (.lit 64 (by omega))
      (by omega)).to (by omega)
  -- gather
  obtain ⟨a1, _, a3⟩ := each_ok (inp := inp) (s := s) (b := 1) (g := g)
    (body := slots16 0 (far B * c 128) 50 ++ [.vstore 16 .i32 1 (near g * c 64) (unbox16 50)])
    (fun j i => j * g + i) (fun j i l => (f (16 * (k * g + i + j * B) + l)).toBitVec) ok r1 (by omega) (by omega)
    (fun _ => gather_as) (fun b' h => by simp [slots16, block, Stmt.writes, h])
    (fun _ hi _ hi' e => two_idx hi hi' e) (fun hj hi => by have := hnear hj hi; rw [z1]; omega)
    (fun u j i N h18 h19 hj hi => by
      have u17 := (N.rg 17 (by decide) (by decide)).trans r17
      have hf := hfar hj hi
      have es : ∀ v : St, (∀ n, rg v n = rg u n) → EvN v.vars (far B * c 128) (16 * (k * g + i + j * B) * 8) := fun v hv =>
        ((ef ((hv 17).trans u17) ((hv 18).trans h18) ((hv 19).trans h19) hj hi).mul (.lit 128 (by omega)) (by omega)).to (by omega)
      obtain ⟨m1, m2⟩ := slots16_ok (s := u) (t := 50) I (es u fun _ => rfl)
        (fun v hv => ((es v hv.rg).add (.lit 64 (by omega)) (by omega)).to (by omega)) (by omega)
      refine ⟨_, ?_, m1.ok.trans N.ok, m1.bufs⟩
      rw [exec_append, exec_block_cons]
      exact exec_vstore (inp := inp) (en ((m1.rg 18).trans h18) ((m1.rg 19).trans h19) hj hi) m2
        (by have := hnear hj hi; rw [m1.bufs, N.size, z1]; omega))
  have ga : ∀ n, n ≠ 18 → n ≠ 19 → (Ty.i64, n) ∉ (gather B g).assigned := fun n h h' => by
    simp [gather, each, Stmt.assigned, gather_as, h, h']
  have b0 : ((gather B g).exec inp s).bufs.get 0 = s.bufs.get 0 :=
    exec_bufs inp _ (by simp [gather, each, slots16, block, Stmt.writes]) s
  have zz : (((gather B g).exec inp s).bufs.get 1).size = r * g * 64 := (exec_size ..).trans z1
  have g1 := fun n h h' => rg_exec (inp := inp) (s := s) (ga n h h')
  change ((gather B g).exec inp s).ok = true at a1
  change ∀ j i l, j < r → i < g → l < 16 → rd .i32 (((gather B g).exec inp s).bufs.get 1) (16 * (j * g + i) + l) = _ at a3
  show ((scatter B g).exec inp ((block (groups 1 g)).exec inp ((gather B g).exec inp s))).ok = true ∧
    Mid f B r ((k + 1) * g) ((scatter B g).exec inp ((block (groups 1 g)).exec inp ((gather B g).exec inp s)))
  generalize (gather B g).exec inp s = s1 at a1 a3 b0 zz g1 ⊢
  -- transform
  have gr : g * 2 ^ ρ = r * g := by rw [hr, Nat.mul_comm]
  have S : Ar 0 (g * 2 ^ ρ) (r * g * 64) := ⟨by rw [gr]; omega, by omega⟩
  obtain ⟨c1, _, c3⟩ := groups_ok (inp := inp) (b := 1) S ⟨a1, (g1 21 (by decide) (by decide)).trans r21, zz⟩ hg hρ
    (((g1 14 (by decide) (by decide)).trans r14).trans gr.symm)
  have e0 : ((block (groups 1 g)).exec inp s1).bufs.get 0 = s.bufs.get 0 :=
    (exec_bufs inp _ (groups_writes (by decide)) s1).trans b0
  have zz : (((block (groups 1 g)).exec inp s1).bufs.get 1).size = r * g * 64 := (exec_size ..).trans zz
  have g17 : rg ((block (groups 1 g)).exec inp s1) 17 = k * g :=
    ((rg_exec (groups_as (by decide))).trans (g1 17 (by decide) (by decide))).trans r17
  have g01 : rg ((block (groups 1 g)).exec inp s1) 1 = r :=
    ((rg_exec (groups_as (by decide))).trans (g1 1 (by decide) (by decide))).trans r1
  have hc : ∀ j i l, j < r → i < g → l < 16 → rd .i32 (((block (groups 1 g)).exec inp s1).bufs.get 1) (16 * (j * g + i) + l) =
      (row r j fun j' => f (16 * (k * g + i + j' * B) + l)).toBitVec := fun j i l hj hi hl => by
    have h := (c3 l hl).done (j := j) (v := i) (by omega) hi
    have h := congrArg UInt32.toBitVec h
    rw [← hr] at h
    refine Eq.trans ?_ (h.trans (congrArg _ (row_congr fun j' hj' => ?_)))
    · show _ = rd .i32 _ _
      rw [Nat.zero_add, Nat.mul_comm g]
    · show UInt32.ofBitVec (rd .i32 _ _) = _
      rw [Nat.zero_add, Nat.mul_comm g, a3 j' i l hj' hi hl]
  generalize (block (groups 1 g)).exec inp s1 = s2 at c1 e0 zz g17 g01 hc ⊢
  -- scatter
  obtain ⟨d1, d2, d3⟩ := each_ok (inp := inp) (s := s2) (b := 0) (g := g)
    (body := [.vload 16 .i32 50 (.priv 1) (near g * c 64), .vstore 16 .i32 0 (far B * c 64) (w 50)])
    (fun j i => k * g + i + j * B) (fun j i l => (row r j fun j' => f (16 * (k * g + i + j' * B) + l)).toBitVec)
    c1 g01 (by omega) (by omega)
    (fun _ => scatter_as) (fun b' h => by simp [block, Stmt.writes, h])
    (fun {j i j' i'} _ hi _ hi' e => by
      have := two_idx (ld := B) (k := k * g + i) (k' := k * g + i') (p := j) (p' := j') (by omega) (by omega) (by omega)
      omega)
    (fun hj hi => by have := hfar hj hi; rw [e0, z0]; omega)
    (fun u j i N h18 h19 hj hi => by
      have u17 := (N.rg 17 (by decide) (by decide)).trans g17
      have hf := hfar hj hi
      have hn := hnear hj hi
      have u1 := N.bufs 1 (by decide)
      have e1 := exec_vload (inp := inp) (s := u) (x := 50) (src := .priv 1) (en h18 h19 hj hi)
        (by show _ ≤ (u.bufs.get 1).size; rw [u1, zz]; omega)
      refine ⟨u.setVar (.vec 16 .i32, 50) (L16 fun l => rd .i32 (Src.get inp u (.priv 1)) (16 * (j * g + i) + l)), ?_, N.ok, rfl⟩
      rw [exec_block_cons, e1, exec_block_cons]
      have h := (Same.vec u 50 (L16 fun l => rd .i32 (Src.get inp u (.priv 1)) (16 * (j * g + i) + l))).rg
      have hw : (w 50).eval (u.setVar (.vec 16 .i32, 50) (L16 fun l => rd .i32 (Src.get inp u (.priv 1)) (16 * (j * g + i) + l))).vars =
          L16 fun l => (row r j fun j' => f (16 * (k * g + i + j' * B) + l)).toBitVec :=
        (setVar_same _ _ _).trans (L16_congr fun l hl => by
          show rd .i32 (u.bufs.get 1) _ = _
          rw [u1]; exact hc j i l hj hi hl)
      exact exec_vstore (inp := inp) (p := 16 * (k * g + i + j * B)) (((ef ((h 17).trans u17) ((h 18).trans h18) ((h 19).trans h19) hj hi).mul (.lit 64 (by omega))
        (by omega)).to (by omega)) hw (by show _ ≤ (u.bufs.get 0).size; rw [N.size, e0, z0]; omega))
  refine ⟨d1, fun j v l hj hv hl => ?_⟩
  rw [Nat.succ_mul] at hv
  by_cases h : v < k * g
  · refine (d2 _ fun j' i' hj' hi' h' => ?_).trans ((congrArg (fun b => rd .i32 b _) e0).trans (M j v l hj h hl))
    have := two_idx (ld := B) (k := v) (k' := k * g + i') (p := j) (p' := j') (by omega) (by omega) (by omega)
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, v = k * g + i := ⟨v - k * g, by omega⟩
    exact d3 j i l hj (by omega) hl

theorem passA_ok {s : St} (hB : B = C * g) (hr : r = 2 ^ ρ) (hρ : ρ ≤ 33) (hg : 0 < g)
    (I : E3.In inp 0 (16 * (r * B)) fun i => (f i).toBitVec) (hz : r * B * 128 < 2 ^ 62)
    (ok : s.ok = true) (z0 : (s.bufs.get 0).size = r * B * 128) (z1 : (s.bufs.get 1).size = r * g * 64)
    (r1 : rg s 1 = r) (r14 : rg s 14 = r * g) (r21 : rg s 21 = 0) (hC : 0 < C) :
    ((passA B g).exec inp s).ok = true ∧ Mid f B r B ((passA B g).exec inp s) := by
  have rB : B ≤ r * B := Nat.le_mul_of_pos_left _ (hr ▸ Nat.two_pow_pos ρ)
  have gB : g ≤ B := hB ▸ Nat.le_mul_of_pos_left _ hC
  have as : ∀ n, n ∉ [10, 11, 12, 13, 18, 19] →
      (Ty.i64, n) ∉ (Stmt.seq (gather B g) (.seq (block (groups 1 g)) (scatter B g))).assigned := fun n h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [gather, scatter, each, Stmt.assigned, slots16, h, groups, block, pass8, pass4, pass2, but8, ops8, outs8, List.range_succ, but4, but2, round8, round4, ldv, stv]
  have key := for_rule (inp := inp) (x := 17) (lo := c 0) (hi := c B) (step := c g)
    (body := .seq (gather B g) (.seq (block (groups 1 g)) (scatter B g))) (s := s)
    (fun k t => Mid f B r (k * g) t)
    (.lit 0 (by omega)) ((EvN.lit B (by omega)).to hB) (.lit g (by omega)) hg (by omega) ok (fun _ _ _ h => h)
    (fun j v l _ h => absurd h (by omega)) ?_
  · rw [trip_mul hg, ← hB] at key
    exact key
  · intro k t hk M ht A h17
    rw [Nat.zero_add] at hk h17
    exact passA_round hB hr hρ hg I hz (Nat.lt_of_mul_lt_mul_right hk) ht ((A.size 0).trans z0) ((A.size 1).trans z1)
      ((rg_around A (by decide) (as 1 (by decide))).trans r1) ((rg_around A (by decide) (as 14 (by decide))).trans r14)
      h17 ((rg_around A (by decide) (as 21 (by decide))).trans r21) M

/-! ## The lanes, and the slots -/

theorem half_shift (v : Nat → W32) (x l : Nat) : half (fun l => v (x + l)) l = half v (2 * x + l) := by
  unfold half
  rw [show (2 * x + l) % 2 = l % 2 by omega, show (2 * x + l) / 2 = x + l / 2 by omega]

/-- The vectors `B - 1, …, 0` become slots, each in the place of two vectors. -/
theorem finish_ok {s : St} {O Z : Nat} {R : Nat → UInt32} (hB : 0 < B) (hz : (O + B) * 128 ≤ Z) (hz' : Z < 2 ^ 62) (C : Cx 0 O Z s)
    (hR : ∀ p l, p < B → l < 16 → row 16 l (fun l' => ln 0 O s l' p) = R (16 * (O + p) + l)) :
    ((finish B).exec inp s).ok = true ∧ ∀ y, rd .i32 (((finish B).exec inp s).bufs.get 0) y =
      if 32 * O ≤ y ∧ y < 32 * (O + B) then half (fun i => (R i).toBitVec) y else rd .i32 (s.bufs.get 0) y := by
  have S : Ar O B Z := ⟨by omega, hz'⟩
  have key := for_rule (inp := inp) (x := 19) (lo := c 0) (hi := c B) (step := c 1)
    (body := block ([ldv 0 0 (c (B - 1) - q 19)] ++ ([1, 2, 4, 8].flatMap laneStep ++
      [.vstore 16 .i32 0 ((q 21 + (c (B - 1) - q 19)) * c 128) (box8 0 0),
       .vstore 16 .i32 0 ((q 21 + (c (B - 1) - q 19)) * c 128 + c 64) (box8 0 8)]))) (s := s)
    (fun i t => ∀ y, rd .i32 (t.bufs.get 0) y = if 32 * (O + B) ≤ y + 32 * i ∧ y < 32 * (O + B) then
      half (fun i => (R i).toBitVec) y else rd .i32 (s.bufs.get 0) y)
    (.lit 0 (by omega)) (.lit B (by omega)) (.lit 1 (by omega)) (by omega) (by omega) C.ok (fun _ _ _ h => h)
    (fun y => by rw [ite_eq_right (by omega)]) ?_
  · rw [trip_one] at key
    refine ⟨key.1, fun y => (key.2 y).trans ?_⟩
    exact ite_iff (by omega)
  · intro i t hi T ht A h19
    rw [Nat.zero_add, Nat.mul_one] at hi h19
    have Ct : Cx 0 O Z t := C.around A ht (by decide)
      (by simp [block, Stmt.assigned, ldv, laneStep])
    obtain ⟨p, hp⟩ : ∃ p, p = B - 1 - i := ⟨_, rfl⟩
    have ei : ∀ v : St, (∀ n, rg v n = rg t n) → EvN v.vars (c (B - 1) - q 19) p := fun v hv =>
      (EvN.sub (a := c (B - 1)) (b := q 19) (.lit (B - 1) (by omega)) ((hv 19).trans h19) (by omega)).to hp.symm
    have eo : ∀ v : St, (∀ n, rg v n = rg t n) →
        EvN v.vars ((q 21 + (c (B - 1) - q 19)) * c 128) (32 * (O + p) * 4) ∧
        EvN v.vars ((q 21 + (c (B - 1) - q 19)) * c 128 + c 64) ((32 * (O + p) + 16) * 4) := fun v hv => by
      have a := (EvN.add (a := q 21) ((hv 21).trans Ct.o) (ei v hv) (by omega)).mul (.lit 128 (by omega)) (by omega)
      exact ⟨a.to (by omega), (a.add (.lit 64 (by omega)) (by omega)).to (by omega)⟩
    have hl0 : ∀ l, l < 16 → ln 0 O t l p = ln 0 O s l p := fun l hl =>
      congrArg UInt32.ofBitVec ((T _).trans (ite_eq_right (by omega)))
    rw [exec_append, exec_block_cons, show (ldv 0 0 (c (B - 1) - q 19)).exec inp t =
      t.setVar (.vec 16 .i32, 0) (L16 (bv fun l => ln 0 O t l p)) from ldv_ok S Ct (ei t fun _ => rfl) (by omega), exec_append]
    obtain ⟨u1, u2⟩ := laneSteps_ok (inp := inp) (X := fun l => ln 0 O t l p)
      (s := t.setVar (.vec 16 .i32, 0) (L16 (bv fun l => ln 0 O t l p))) (setVar_same _ _ _)
    have u1 := (Same.vec _ _ _).trans u1
    rw [show ∀ z : St, (block []).exec inp z = z from fun _ => rfl]
    generalize (block ([1, 2, 4, 8].flatMap laneStep)).exec inp (t.setVar (.vec 16 .i32, 0) (L16 (bv fun l => ln 0 O t l p))) = u at u1 u2 ⊢
    let v := fun l => (R (16 * (O + p) + l)).toBitVec
    have u2 : (w 0).eval u.vars = L16 v := u2.trans (L16_congr fun l hl => congrArg _
      ((row_congr fun j hj => hl0 j hj).trans (hR p l (by omega) hl)))
    have ev := eo u u1.rg
    obtain ⟨o, ho⟩ : ∃ o, o = 32 * (O + p) := ⟨_, rfl⟩
    obtain ⟨t1, t2⟩ := two_stores (inp := inp) (o := o) (ev.1.to (by omega)) (ev.2.to (by omega)) u2 (by rw [u1.bufs, Ct.z]; omega)
    rw [t1]
    refine ⟨u1.ok.trans ht, ?_⟩
    intro y
    rw [t2 y, u1.bufs, T y]
    have hv : ∀ l, half v l = half (fun i => (R i).toBitVec) (32 * (O + p) + l) := fun l =>
      (half_shift (fun i => (R i).toBitVec) (16 * (O + p)) l).trans (congrArg _ (by omega))
    refine ite_three (fun a => ?_) (fun a => ?_) (by omega)
    · rw [hv]; exact congrArg _ (by omega)
    · rw [hv]; exact congrArg _ (by omega)

/-! ## The second pass -/

theorem finish_as {n : Nat} : (Ty.i64, n) ∉ (finish B).assigned := by
  simp [finish, block, Stmt.assigned, ldv, laneStep]

theorem passB_ok {s : St} {lb : Nat} {R : Nat → UInt32} (hB : B = 2 ^ lb) (hlb : lb ≤ 33) (hr0 : 0 < r)
    (hz : r * B * 128 < 2 ^ 62) (ok : s.ok = true) (z0 : (s.bufs.get 0).size = r * B * 128) (r1 : rg s 1 = r) (r14 : rg s 14 = B)
    (hR : ∀ u p l, u < r → p < B → l < 16 → row 16 l (fun l' => row B p fun p' =>
      ⟨rd .i32 (s.bufs.get 0) (16 * (p' + u * B) + l')⟩) = R (16 * (p + u * B) + l)) :
    ((passB B).exec inp s).ok = true ∧ ∀ y, y < 32 * (r * B) →
      rd .i32 (((passB B).exec inp s).bufs.get 0) y = half (fun i => (R i).toBitVec) y := by
  have hB0 : 0 < B := hB ▸ Nat.two_pow_pos lb
  have rB : B ≤ r * B := Nat.le_mul_of_pos_left _ hr0
  have rr : r ≤ r * B := Nat.le_mul_of_pos_right _ hB0
  have as : ∀ n, n ∉ [10, 11, 12, 13, 19, 21] →
      (Ty.i64, n) ∉ (Stmt.seq (.set .i64 21 ((q 1 - c 1 - q 20) * c B)) (.seq (block (groups 0 1)) (finish B))).assigned := fun n h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [finish_as, Stmt.assigned, h, groups, block, pass8, pass4, pass2, but8, ops8, outs8, List.range_succ, but4, but2, round8, round4, ldv, stv]
  have key := for_rule (inp := inp) (x := 20) (lo := c 0) (hi := q 1) (step := c 1)
    (body := .seq (.set .i64 21 ((q 1 - c 1 - q 20) * c B)) (.seq (block (groups 0 1)) (finish B))) (s := s)
    (fun i t => ∀ y, (y < 16 * ((r - i) * B) → rd .i32 (t.bufs.get 0) y = rd .i32 (s.bufs.get 0) y) ∧
      (32 * ((r - i) * B) ≤ y → y < 32 * (r * B) → rd .i32 (t.bufs.get 0) y = half (fun i => (R i).toBitVec) y))
    (.lit 0 (by omega)) (.var r1) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun y => ⟨fun _ => rfl, fun h h' => absurd h' (by rw [Nat.sub_zero] at h; omega)⟩) ?_
  · rw [trip_one] at key
    exact ⟨key.1, fun y hy => (key.2 y).2 (by rw [Nat.sub_self, Nat.zero_mul]; omega) hy⟩
  · intro i t hi T ht A h20
    rw [Nat.zero_add, Nat.mul_one] at hi h20
    obtain ⟨u, hu⟩ : ∃ u, r = u + 1 + i := ⟨r - 1 - i, by omega⟩
    have hur : u < r := by omega
    have uB : u * B + B ≤ r * B := word_le hur
    rw [show r - i = u + 1 by omega, Nat.succ_mul u] at T
    rw [show r - (i + 1) = u by omega]
    have t1 : rg t 1 = r := (rg_around A (by decide) (as 1 (by decide))).trans r1
    have t14 : rg t 14 = B := (rg_around A (by decide) (as 14 (by decide))).trans r14
    have e21 : EvN t.vars ((q 1 - c 1 - q 20) * c B) (u * B) :=
      (show EvN t.vars (q 1 - c 1 - q 20) u from
        ((EvN.sub (a := q 1) t1 (.lit 1 (by omega)) (by omega)).sub (b := q 20) h20 (by omega)).to (by omega)).mul
        (.lit B (by omega)) (by omega)
    obtain ⟨g21, g'⟩ := set_ok (inp := inp) (s := t) (i := 21) e21
    show ((finish B).exec inp ((block (groups 0 1)).exec inp ((Stmt.set .i64 21 ((q 1 - c 1 - q 20) * c B)).exec inp t))).ok = true ∧
      ∀ y, (_ → rd .i32 (((finish B).exec inp ((block (groups 0 1)).exec inp
        ((Stmt.set .i64 21 ((q 1 - c 1 - q 20) * c B)).exec inp t))).bufs.get 0) y = _) ∧ (_ → _ →
        rd .i32 (((finish B).exec inp ((block (groups 0 1)).exec inp
        ((Stmt.set .i64 21 ((q 1 - c 1 - q 20) * c B)).exec inp t))).bufs.get 0) y = _)
    have k1 : ((Stmt.set .i64 21 ((q 1 - c 1 - q 20) * c B)).exec inp t).ok = true := ht
    have k2 : ((Stmt.set .i64 21 ((q 1 - c 1 - q 20) * c B)).exec inp t).bufs = t.bufs := rfl
    have k14 := (g' 14 (by decide)).trans t14
    generalize (Stmt.set .i64 21 ((q 1 - c 1 - q 20) * c B)).exec inp t = t' at g21 k1 k2 k14 ⊢
    have z : (t.bufs.get 0).size = r * B * 128 := (A.size 0).trans z0
    have C : Cx 0 (u * B) (r * B * 128) t' := ⟨k1, g21, by rw [k2]; exact z⟩
    have e1 : 1 * 2 ^ lb = B := by rw [Nat.one_mul, hB]
    have S : Ar (u * B) (1 * 2 ^ lb) (r * B * 128) := ⟨by rw [e1]; omega, hz⟩
    obtain ⟨c1, c2, c3⟩ := groups_ok (inp := inp) (b := 0) S C (by omega) hlb (k14.trans e1.symm)
    have C2 : Cx 0 (u * B) (r * B * 128) ((block (groups 0 1)).exec inp t') := C.exec c1 (groups_as (by decide))
    rw [e1] at c2
    generalize (block (groups 0 1)).exec inp t' = t2 at c1 c2 c3 C2 ⊢
    obtain ⟨d1, d2⟩ := finish_ok (inp := inp) (R := R) hB0 (by omega) hz C2 (fun p l hp hl => by
      rw [Nat.add_comm (u * B) p, ← hR u p l hur hp hl]
      refine row_congr fun l' hl' => ?_
      have h := (c3 l' hl').done (j := p) (v := 0) (by omega) (by omega)
      rw [Nat.one_mul, Nat.add_zero, ← hB] at h
      refine h.trans (row_congr fun p' hp' => ?_)
      show UInt32.ofBitVec (rd .i32 (t'.bufs.get 0) _) = _
      rw [k2, (T _).1 (show 16 * (u * B + (1 * p' + 0)) + l' < _ by omega)]
      exact congrArg (fun x => UInt32.ofBitVec (rd .i32 (s.bufs.get 0) x)) (by omega))
    refine ⟨d1, fun y => ⟨fun hy => ?_, fun hy hy' => ?_⟩⟩
    · rw [d2 y, ite_eq_right (by omega), c2 y (by omega), k2, (T y).1 (by omega)]
    · by_cases h : y < 32 * (u * B + B)
      · rw [d2 y, ite_eq_left ⟨hy, h⟩]
      · rw [d2 y, ite_eq_right (by omega), c2 y (by omega), k2, (T y).2 (by omega) hy']
end

/-! ## The program -/

/-- **The two passes**: from a state with the size in variable 0 and a zeroed output, the output is the transform. -/
theorem twoPass_ok {inp : Nat → ByteArray} {s : St} {a : Array UInt32} {ρ lb lg : Nat} (hlg : lg ≤ lb) (hlb : lb ≤ 28)
    (hin : inp 0 = slots a) (ha : a.size = 2 ^ (4 + (lb + ρ))) (hN : a.size < 2 ^ 32)
    (v0 : rg s 0 = a.size * 8) (b0 : (s.bufs.get 0).size = a.size * 8) (ok : s.ok = true) :
    ((twoPass lb lg).exec inp s).ok = true ∧
      ((twoPass lb lg).exec inp s).bufs.get 0 = slots (Walsh.naiveG id 0 a) ∧
      ((twoPass lb lg).exec inp s).used ≤ s.used + (4 * a.size + 32) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ lb := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ lg := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ ρ := ⟨_, rfl⟩
  have hBg : B = 2 ^ (lb - lg) * g := by rw [hB, hg, ← Nat.pow_add, Nat.sub_add_cancel hlg]
  have hs : a.size = 16 * (r * B) := by
    rw [ha, Nat.pow_add, Nat.pow_add, hB, hr, Nat.mul_comm (2 ^ lb)]
  have hρ : ρ ≤ 28 := by
    have : 4 + (lb + ρ) < 32 := (Nat.pow_lt_pow_iff_right (by omega)).1 (ha ▸ hN)
    omega
  have hg0 : 0 < g := hg ▸ Nat.two_pow_pos lg
  have hr0 : 0 < r := hr ▸ Nat.two_pow_pos ρ
  have gB : g ≤ B := hBg ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have rB : B ≤ r * B := Nat.le_mul_of_pos_left _ hr0
  have rgB : r * g ≤ r * B := Nat.mul_le_mul_left r gB
  have rr : r ≤ r * g := Nat.le_mul_of_pos_right _ hg0
  -- variable 1, and the small buffer
  have e1 : EvN s.vars (q 0 >>> c (7 + lb)) r :=
    (EvN.lshr (a := q 0) (k := 7 + lb) v0 (by omega)).to (by
      rw [hs, Nat.pow_add, ← hB, show 16 * (r * B) * 8 = r * (2 ^ 7 * B) by
        rw [Nat.mul_left_comm r]; omega]
      exact Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (by omega)))
  obtain ⟨x1, x2⟩ := set_ok (inp := inp) (s := s) (i := 1) e1
  let body := block [.set .i64 21 (c 0), .set .i64 14 (q 1 * c g), passA B g, .set .i64 14 (c B), passB B]
  have he : (twoPass lb lg).exec inp s = (Stmt.alloc 1 (q 1 * c (g * 64)) body).exec inp
      ((Stmt.set .i64 1 (q 0 >>> c (7 + lb))).exec inp s) := by unfold twoPass; rw [← hB, ← hg]; rfl
  rw [he]
  have k1 : ((Stmt.set .i64 1 (q 0 >>> c (7 + lb))).exec inp s).ok = true := ok
  have k2 : ((Stmt.set .i64 1 (q 0 >>> c (7 + lb))).exec inp s).bufs = s.bufs := rfl
  have k3 : ((Stmt.set .i64 1 (q 0 >>> c (7 + lb))).exec inp s).used = s.used := rfl
  generalize (Stmt.set .i64 1 (q 0 >>> c (7 + lb))).exec inp s = s1 at x1 k1 k2 k3 ⊢
  have ez : EvN s1.vars (q 1 * c (g * 64)) (r * g * 64) :=
    (EvN.mul (a := q 1) x1 (.lit (g * 64) (by omega)) (by rw [← Nat.mul_assoc]; omega)).to (Nat.mul_assoc ..).symm
  obtain ⟨a1, a2, a3⟩ := Walsh.alloc_exec (inp := inp) (s := s1) (b := body) ez rfl
  rw [a1, a2, a3, k3]
  have o2 : (s1.push 1 (r * g * 64)).ok = true := by
    show (s1.ok && decide (r * g * 64 < 2 ^ 63)) = true
    rw [k1, Bool.true_and, decide_eq_true_eq]; omega
  have z1 : ((s1.push 1 (r * g * 64)).bufs.get 1).size = r * g * 64 :=
    (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans (size_zeros _)
  have z0 : ((s1.push 1 (r * g * 64)).bufs.get 0).size = r * B * 128 :=
    (congrArg ByteArray.size (Bufs.get_put_ne _ _ (by decide))).trans (by rw [k2, b0]; omega)
  have y1 : rg (s1.push 1 (r * g * 64)) 1 = r := x1
  generalize s1.push 1 (r * g * 64) = s2 at o2 z1 z0 y1 ⊢
  -- the first pass
  have eb : body.exec inp s2 = (passB B).exec inp ((Stmt.set .i64 14 (c B)).exec inp ((passA B g).exec inp
      ((Stmt.set .i64 14 (q 1 * c g)).exec inp ((Stmt.set .i64 21 (c 0)).exec inp s2)))) := rfl
  rw [eb]
  obtain ⟨p1, p2⟩ := set_ok (inp := inp) (s := s2) (i := 21) (.lit 0 (by omega))
  have p3 := (p2 1 (by decide)).trans y1
  obtain ⟨q1, q2⟩ := set_ok (inp := inp) (s := (Stmt.set .i64 21 (c 0)).exec inp s2) (i := 14) (e := q 1 * c g)
    (EvN.mul (a := q 1) p3 (.lit g (by omega)) (by omega))
  have q3 := (q2 1 (by decide)).trans p3
  have q4 := (q2 21 (by decide)).trans p1
  have o3 : ((Stmt.set .i64 14 (q 1 * c g)).exec inp ((Stmt.set .i64 21 (c 0)).exec inp s2)).ok = true := o2
  have f3 : ((Stmt.set .i64 14 (q 1 * c g)).exec inp ((Stmt.set .i64 21 (c 0)).exec inp s2)).bufs = s2.bufs := rfl
  generalize (Stmt.set .i64 14 (q 1 * c g)).exec inp ((Stmt.set .i64 21 (c 0)).exec inp s2) = s3 at q1 q3 q4 o3 f3 ⊢
  obtain ⟨m1, m2⟩ := passA_ok (inp := inp) (f := val a) hBg hr (by omega) hg0 (slots_in hin hs) (by omega) o3
    (by rw [f3]; exact z0) (by rw [f3]; exact z1) q3 q1 q4 (Nat.two_pow_pos _)
  have n1 : rg ((passA B g).exec inp s3) 1 = r := (rg_exec (by
    simp [passA, gather, scatter, each, Stmt.assigned, slots16, groups, block, pass8, pass4, pass2, but8, ops8, outs8, List.range_succ, but4, but2, round8, round4, ldv, stv])).trans q3
  have zA : (((passA B g).exec inp s3).bufs.get 0).size = r * B * 128 := (exec_size ..).trans (by rw [f3]; exact z0)
  generalize (passA B g).exec inp s3 = s4 at m1 m2 n1 zA ⊢
  -- the second pass
  obtain ⟨w1, w2⟩ := set_ok (inp := inp) (s := s4) (i := 14) (.lit B (by omega))
  obtain ⟨l1, l2⟩ := passB_ok (inp := inp) (s := (Stmt.set .i64 14 (c B)).exec inp s4) (r := r)
    (R := fun i => row (2 ^ (4 + (lb + ρ))) i (val a)) hB (by omega) hr0 (by omega) m1 zA ((w2 1 (by decide)).trans n1) w1
    (fun u p l hu hp hl => by
      have hup : 2 ^ lb * u + p < 2 ^ (lb + ρ) := by
        have := word_le (sz := B) hu
        rw [Nat.pow_add, ← hB, ← hr, Nat.mul_comm B, Nat.mul_comm B]; omega
      show _ = row (2 ^ (4 + (lb + ρ))) (16 * (p + u * B) + l) (val a)
      rw [show 16 * (p + u * B) + l = 2 ^ 4 * (2 ^ lb * u + p) + l by rw [← hB, Nat.mul_comm B]; omega,
        row_two 4 (lb + ρ) _ hl hup (by omega)]
      refine row_congr fun l' hl' => ?_
      rw [row_two lb ρ _ (hB ▸ hp) (hr ▸ hu) (by omega), ← hB, ← hr]
      refine row_congr fun p' hp' => ?_
      refine (congrArg UInt32.ofBitVec (m2 u p' l' hu hp' hl')).trans ?_
      exact row_congr fun j _ => congrArg (val a) (by rw [Nat.mul_comm B]; omega))
  refine ⟨l1, ?_, by omega⟩
  have zB : (((passB B).exec inp ((Stmt.set .i64 14 (c B)).exec inp s4)).bufs.get 0).size = r * B * 128 := by
    rw [exec_size]; exact zA
  have w : (Walsh.naiveG id 0 a).size = a.size := by rw [Walsh.naiveG_build, _root_.Walsh.build_size]
  refine eq_packW (by decide) (by rw [w, zB]; show _ = a.size * 8; omega) fun x hx => ?_
  have e : (row (2 ^ (4 + (lb + ρ))) x (val a)) = val (Walsh.naiveG id 0 a) x := by
    rw [Walsh.naiveG_build, _root_.Walsh.build_val _ _ _ (by omega), ha, UInt32.add_zero]; rfl
  refine Eq.trans ?_ (congrArg (fun v : UInt32 => box32 v.toBitVec) e)
  exact rd_whole ((l2 _ (by omega)).trans (half_even _ x)) ((l2 _ (by omega)).trans (half_odd _ x))

/-! ## The kernel -/

theorem orderK_check : orderK.check = true := by decide +kernel

theorem orderK_correct (a : Array UInt32) (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32) :
    orderK.inBounds [.bytes (slots a)] = true ∧
      orderK.denote [.bytes (slots a)] = .buf (slots (Walsh.naiveG id 0 a)) ∧
      orderK.used [.bytes (slots a)] ≤ 4 * a.size + 32 := by
  obtain ⟨o1, o2, o3⟩ := Walsh.callerK_correct (elt := .var 0) (bias := .lit 0) (e := id) (c := 0)
    (fun _ => rfl) (fun _ => rfl) a hp hN
  have v0 : (BitVec.ofNat 64 (slots a).size).toNat = a.size * 8 := by
    rw [BitVec.toNat_ofNat, size_slots]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s, hs, r0, b0, ok, hu⟩ : ∃ s, orderK.start [.bytes (slots a)] = s ∧
      rg s 0 = a.size * 8 ∧ (s.bufs.get 0).size = a.size * 8 ∧ s.ok = true ∧ s.used = 0 := by
    refine ⟨_, rfl, v0, (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans ((size_zeros _).trans v0), ?_, rfl⟩
    show (true && decide ((BitVec.ofNat 64 (slots a).size).toNat < 2 ^ 63)) = true
    rw [v0, Bool.true_and, decide_eq_true_eq]; omega
  have run : orderK.run [.bytes (slots a)] = if switchBytes ≤ a.size * 8 then
      (if bigBytes ≤ a.size * 8 then (twoPass 10 4).exec (inputBuf [.bytes (slots a)]) s
        else (twoPass 8 4).exec (inputBuf [.bytes (slots a)]) s) else (Walsh.callerK (.var 0) (.lit 0)).run [.bytes (slots a)] := by
    subst hs
    refine (exec_ite ((EvN.lit switchBytes (by decide)).ule (b := q 0) r0)).trans ?_
    exact congrArg (fun x => if switchBytes ≤ a.size * 8 then x else _)
      (exec_ite ((EvN.lit bigBytes (by decide)).ule (b := q 0) r0))
  by_cases h : switchBytes ≤ a.size * 8
  · rw [ite_eq_left h] at run
    obtain ⟨m, hm⟩ := hp
    have two : ∀ lb, 4 ≤ lb → lb ≤ 28 → 2 ^ (lb + 4) ≤ a.size →
        orderK.run [.bytes (slots a)] = (twoPass lb 4).exec (inputBuf [.bytes (slots a)]) s →
        orderK.inBounds [.bytes (slots a)] = true ∧
          orderK.denote [.bytes (slots a)] = .buf (slots (Walsh.naiveG id 0 a)) ∧
          orderK.used [.bytes (slots a)] ≤ 4 * a.size + 32 := fun lb h4 h28 hs run => by
      have hl : lb + 4 ≤ m := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (hm ▸ hs)
      obtain ⟨t1, t2, t3⟩ := twoPass_ok (inp := inputBuf [.bytes (slots a)]) (lb := lb) (lg := 4) (ρ := m - (lb + 4))
        h4 h28 rfl (by rw [hm]; congr 1; omega) hN r0 b0 ok
      rw [← run] at t1 t2 t3
      exact ⟨t1, congrArg Res.buf t2, by rw [hu, Nat.zero_add] at t3; exact t3⟩
    by_cases g : bigBytes ≤ a.size * 8
    · rw [ite_eq_left g] at run
      exact two 10 (by decide) (by decide) (by unfold bigBytes at g; omega) run
    · rw [ite_eq_right g] at run
      exact two 8 (by decide) (by decide) (by unfold switchBytes at h; omega) run
  · rw [ite_eq_right h] at run
    refine ⟨(congrArg St.ok run).trans o1, (congrArg (fun s : St => Res.buf (s.bufs.get 0)) run).trans o2, ?_⟩
    exact Nat.le_of_eq ((congrArg St.used run).trans o3)

end LeanNative.Loop.WalshO
