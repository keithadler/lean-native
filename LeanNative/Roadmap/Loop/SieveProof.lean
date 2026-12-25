import LeanNative.Roadmap.Loop.SieveK
import LeanNative.Roadmap.Loop.SieveMath

/-! # `sieveK` computes the naive divisor sum, for every 64-bit word -/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open _root_.DivisorSum (sigma part part_two part_all part_zero divisorSum)

/-! ## The sieve of one block -/

theorem or_bit {b : BitVec 32} {p : Bool} (h : (b ||| if p = true then 1#32 else 0#32) = 0#32) :
    b = 0#32 ∧ p = false := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h
  refine ⟨h1, ?_⟩
  cases p
  · rfl
  · exact absurd h2 (by decide)

theorem sieveStep_exec (inp : Nat → ByteArray) (t : St) {M a j l : Nat}
    (hj : (t.vars.get (.i64, 14)).toNat = j) (h23 : t.vars.get (.int .i32, 23) = BitVec.ofNat 32 M)
    (h26 : t.vars.get (.int .i32, 26) = BitVec.ofNat 32 (2 * a + 1))
    (h24 : (t.vars.get (.int .i32, 24)).toNat = l) :
    (sieveStep.exec inp t).ok = t.ok ∧
      ((sieveStep.exec inp t).vars.get (.int .i32, 25) = 0#32 →
        t.vars.get (.int .i32, 25) = 0#32 ∧ ¬ Passes M (2 * (a + j) + 1) l) := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp sieveStep (by decide) t
  refine ⟨h2, ?_⟩
  rw [h1]
  generalize t.vars.get = r at *
  let J : BitVec 64 := r (.i64, 14)
  let m : BitVec 32 := r (.int .i32, 23)
  let D : BitVec 32 := r (.int .i32, 26)
  let L : BitVec 32 := r (.int .i32, 24)
  let B : BitVec 32 := r (.int .i32, 25)
  have hJ : J.setWidth 32 = BitVec.ofNat 32 j := by
    rw [← hj]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl
  have hm : m = BitVec.ofNat 32 M := h23
  have hD : D = BitVec.ofNat 32 (2 * a + 1) := h26
  have hL : L.toNat = l := h24
  let d := D + J.setWidth 32 + J.setWidth 32
  have hd : d = BitVec.ofNat 32 (2 * (a + j) + 1) := by
    show D + J.setWidth 32 + J.setWidth 32 = _
    rw [hD, hJ, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  have e : sieveStep.regs r (.int .i32, 25) =
      B ||| if truth (BitVec.ofBool ((m * inv32 d).ule L)) = true then 1#32 else 0#32 := rfl
  rw [e, truth_ofBool]
  intro h
  obtain ⟨k1, k2⟩ := or_bit h
  refine ⟨k1, fun hp => ?_⟩
  unfold Passes at hp
  rw [← hm, ← hd, ← hL] at hp
  rw [BitVec.ule, decide_eq_false_iff_not] at k2
  exact k2 hp

/-- If variable 25 is still 0 after the loop, no candidate of the block passes. -/
theorem sieveLoop_ok {inp : Nat → ByteArray} {s : St} {M a l : Nat} (ok : s.ok = true)
    (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M)
    (h26 : s.vars.get (.int .i32, 26) = BitVec.ofNat 32 (2 * a + 1))
    (h24 : (s.vars.get (.int .i32, 24)).toNat = l) :
    (sieveLoop.exec inp s).ok = true ∧ ((sieveLoop.exec inp s).vars.get (.int .i32, 25) = 0#32 →
      ∀ j, j < 64 → ¬ Passes M (2 * (a + j) + 1) l) := by
  have key := for_rule (inp := inp) (x := 14) (lo := c64 0) (hi := c64 64) (step := c64 1)
    (body := sieveStep) (s := s)
    (fun k t => t.vars.get (.int .i32, 25) = 0#32 → ∀ j, j < k → ¬ Passes M (2 * (a + j) + 1) l)
    (.lit 0 (by omega)) (.lit 64 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t b h h' => h ((setVar_ne t b (by simp)).symm.trans h'))
    (fun _ j hj => absurd hj (Nat.not_lt_zero _)) ?_
  · rwa [trip_one] at key
  · intro k t _ P ht A h14
    rw [Nat.zero_add, Nat.mul_one] at h14
    obtain ⟨r1, r2⟩ := sieveStep_exec inp t (M := M) (a := a) (l := l) h14
      ((A.vars _ (by simp) (by decide)).trans h23) ((A.vars _ (by simp) (by decide)).trans h26)
      ((congrArg _ (A.vars _ (by simp) (by decide))).trans h24)
    refine ⟨r1.trans ht, fun h j hj => ?_⟩
    obtain ⟨p1, p2⟩ := r2 h
    by_cases e : j = k
    · subst e; exact p2
    · exact P p1 j (by omega)

theorem limit_exec (inp : Nat → ByteArray) (s : St) {M a : Nat}
    (h1 : (s.vars.get (.i64, 1)).toNat = M) (h13 : (s.vars.get (.i64, 13)).toNat = a)
    (ha : 2 * a + 1 < 2 ^ 64) :
    let t := limit.exec inp s
    t.ok = s.ok ∧ (t.vars.get (.i64, 15)).toNat = M / (2 * a + 1) ∧
      (t.vars.get (.int .i32, 24)).toNat = M / (2 * a + 1) % 2 ^ 32 ∧
      t.vars.get (.int .i32, 25) = 0#32 ∧
      t.vars.get (.int .i32, 26) = BitVec.ofNat 32 (2 * a + 1) := by
  obtain ⟨g, ok, _⟩ := exec_straight inp limit (by decide) s
  dsimp only
  rw [g]
  generalize s.vars.get = r at *
  let m : BitVec 64 := r (.i64, 1)
  let A : BitVec 64 := r (.i64, 13)
  have hm : m.toNat = M := h1
  have hA : A.toNat = a := h13
  have hd : (A + A + 1#64).toNat = 2 * a + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hA]
    show ((a + a) % 2 ^ 64 + 1) % 2 ^ 64 = _
    omega
  have hq : (m / (A + A + 1#64)).toNat = M / (2 * a + 1) := by rw [BitVec.toNat_udiv, hd, hm]
  refine ⟨ok, hq, ?_, rfl, ?_⟩
  · show ((m / (A + A + 1#64)).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, hq]
  · show (A + A + 1#64).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hd, BitVec.toNat_ofNat]

/-- The test before the sieve bounds the limit. -/
theorem below {M d k : Nat} (hk : k ≤ 32) (h : M / 2 ^ k < d) : M / d < 2 ^ 32 := by
  have h1 : M < d * 2 ^ k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).1 h
  exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul h1) (Nat.pow_le_pow_right (by omega) hk)

/-- **The sieve of a block.** If variable 25 is 0 after it, the block has no divisor. -/
theorem sieve_ok {inp : Nat → ByteArray} {s : St} {M a : Nat} (ok : s.ok = true)
    (h1 : (s.vars.get (.i64, 1)).toNat = M) (h13 : (s.vars.get (.i64, 13)).toNat = a)
    (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M) (ha : 2 * a + 1 < 2 ^ 64) :
    let t := sieve.exec inp s
    t.ok = true ∧
      (t.vars.get (.int .i32, 25) = 0#32 → ∀ j, j < 64 → ¬ 2 * (a + j) + 1 ∣ M) := by
  obtain ⟨ok1, -, l24, -, l26⟩ := limit_exec inp s h1 h13 ha
  have l23 := (exec_vars inp limit (v := (.int .i32, 23)) (by decide) s).trans h23
  have hc : truth ((Exp.cmp .ult (lshr (v64 1) sieveShift) (v64 13 + v64 13)).eval s.vars) =
      decide (M / 2 ^ sieveShift < a + a) :=
    EvN.ult ((EvN.var h1).lshr (by decide)) ((EvN.var h13).add (.var h13) (by omega))
  dsimp only
  unfold sieve
  rw [exec_ite hc]
  by_cases h : M / 2 ^ sieveShift < a + a
  · rw [ite_eq_left h]
    show (sieveLoop.exec inp (limit.exec inp s)).ok = true ∧ _
    rw [Nat.mod_eq_of_lt (below (by decide) (show M / 2 ^ sieveShift < 2 * a + 1 by omega))] at l24
    obtain ⟨r1, r2⟩ := sieveLoop_ok (inp := inp) (s := limit.exec inp s) (M := M) (a := a)
      (ok1.trans ok) l23 l26 l24
    exact ⟨r1, fun h0 j hj hd => r2 h0 j hj (passes_block (by omega) (by omega) (by omega) hd)⟩
  · rw [ite_eq_right h]
    refine ⟨ok, fun h0 => ?_⟩
    have h1 : ((set32 25 (c32 1)).exec inp s).vars.get (.int .i32, 25) = 1#32 := Env.get_set_same ..
    exact absurd (h1.symm.trans h0) (by decide : ¬ (1#32 : BitVec 32) = 0#32)

/-! ## The exact steps of one block -/

theorem trip_from {a b : Nat} : trip a b 1 = b - a := by
  unfold trip; rw [ite_eq_right (by omega), Nat.div_one]; omega

/-- `pairs_ok` for the candidates from `a` to `b`. -/
theorem steps_ok {inp : Nat → ByteArray} {s : St} {M a b r : Nat} {lo hi : Exp .i64} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 1)).toNat = M) (hodd : M % 2 = 1) (hlo : EvN s.vars lo a)
    (hhi : EvN s.vars hi b) (hab : a ≤ b) (hbr : 2 * b ≤ r + 1) (hr : r < 2 ^ 32) (hrr : r * r ≤ M)
    (h5 : s.vars.get (.i64, 5) = BitVec.ofNat 64 (part M (2 * a))) :
    let t := (Stmt.for_ 11 lo hi (c64 1) pairStep).exec inp s
    t.ok = true ∧ t.vars.get (.i64, 5) = BitVec.ofNat 64 (part M (2 * b)) := by
  have key := for_rule (inp := inp) (x := 11) (step := c64 1) (body := pairStep) (s := s)
    (fun k t => t.vars.get (.i64, 5) = BitVec.ofNat 64 (part M (2 * (a + k))))
    hlo hhi (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t c h => (setVar_ne t c (by simp)).trans h) h5 ?_
  · rw [trip_from, show a + (b - a) = b by omega] at key
    exact key
  · intro k t hk P ht A h11
    rw [Nat.mul_one] at hk h11
    have hle : 2 * (a + k) + 1 ≤ r := by omega
    have hsq := Nat.le_trans (Nat.mul_le_mul hle hle) hrr
    have hm' : (t.vars.get (.i64, 1)).toNat = M :=
      (congrArg _ (A.vars _ (by simp) (by decide))).trans hm
    obtain ⟨r1, r2⟩ := pairStep_exec inp t h11 hm' (by omega)
    refine ⟨r1.trans ht, r2.trans ?_⟩
    rw [P, ← Nat.add_assoc a k 1, part_two hodd hsq, BitVec.ofNat_add]

/-! ## One block, and all blocks -/

theorem blockStep_ok {inp : Nat → ByteArray} {s : St} {M a B r : Nat} (ok : s.ok = true)
    (h1 : (s.vars.get (.i64, 1)).toNat = M) (hodd : M % 2 = 1)
    (h12 : (s.vars.get (.i64, 12)).toNat = B) (h13 : (s.vars.get (.i64, 13)).toNat = a)
    (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M)
    (haB : a < B) (hBr : 2 * B ≤ r + 1) (hr : r < 2 ^ 32) (hrr : r * r ≤ M)
    (h5 : s.vars.get (.i64, 5) = BitVec.ofNat 64 (part M (2 * a))) :
    (blockStep.exec inp s).ok = true ∧ (blockStep.exec inp s).vars.get (.i64, 5) =
      BitVec.ofNat 64 (part M (2 * if a + 64 < B then a + 64 else B)) := by
  obtain ⟨ok1, none⟩ := sieve_ok (inp := inp) ok h1 h13 h23 (by omega)
  have k : ∀ i, i ∈ [1, 5, 12, 13] → (sieve.exec inp s).vars.get (.i64, i) =
      s.vars.get (.i64, i) := fun i hi => exec_vars inp sieve (by revert i; decide) s
  show ((Stmt.ite (.cmp .eq (v32 25) (c32 0)) .skip exactSteps).exec inp
    (sieve.exec inp s)).ok = true ∧ ((Stmt.ite (.cmp .eq (v32 25) (c32 0)) .skip
      exactSteps).exec inp (sieve.exec inp s)).vars.get (.i64, 5) = _
  dsimp only at ok1 none
  generalize sieve.exec inp s = t at *
  have hc : truth ((Exp.cmp .eq (v32 25) (c32 0)).eval t.vars) =
      decide ((show BitVec 32 from t.vars.get (.int .i32, 25)) = 0#32) := truth_ofBool _
  have t5 := (k 5 (by decide)).trans h5
  rw [exec_ite hc]
  by_cases h : (show BitVec 32 from t.vars.get (.int .i32, 25)) = 0#32
  · rw [ite_eq_left h]
    refine ⟨ok1, t5.trans (congrArg _ ?_)⟩
    have : ∃ n, n ≤ 64 ∧ (if a + 64 < B then a + 64 else B) = a + n := by
      by_cases hb : a + 64 < B
      · exact ⟨64, by omega, ite_eq_left hb⟩
      · exact ⟨B - a, by omega, by rw [ite_eq_right hb]; omega⟩
    obtain ⟨n, hn, e⟩ := this
    rw [e]
    exact (part_run hodd fun j hj => none h j (by omega)).symm
  · rw [ite_eq_right h]
    have e13 : EvN t.vars (v64 13) a := EvN.var ((congrArg _ (k 13 (by decide))).trans h13)
    have e12 : EvN t.vars (v64 12) B := EvN.var ((congrArg _ (k 12 (by decide))).trans h12)
    have e64 := e13.add (.lit 64 (by omega)) (by omega)
    exact steps_ok ok1 ((congrArg _ (k 1 (by decide))).trans h1) hodd e13
      (EvN.sel (EvN.ult e64 e12) e64 e12) (by split <;> omega) (by split <;> omega) hr hrr t5

/-- **Lemma 3.** `pairs_ok` for the loop in blocks. `B` is the number of odd candidates up to the root `r`. -/
theorem blocks_ok {inp : Nat → ByteArray} {s : St} {M r : Nat} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 1)).toNat = M) (hodd : M = 0 ∨ M % 2 = 1)
    (h12 : (s.vars.get (.i64, 12)).toNat = (r + 1) / 2)
    (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M) (h5 : s.vars.get (.i64, 5) = 0#64)
    (hr : r < 2 ^ 32) (hlo : r * r ≤ M) (hhi : M < (r + 1) * (r + 1)) :
    (blocks.exec inp s).ok = true ∧
      (blocks.exec inp s).vars.get (.i64, 5) = BitVec.ofNat 64 (sigma M) := by
  have key := for_rule (inp := inp) (x := 13) (lo := c64 0) (hi := v64 12) (step := c64 64)
    (body := blockStep) (s := s)
    (fun k t => t.vars.get (.i64, 5) =
      BitVec.ofNat 64 (part M (2 * if 64 * k < (r + 1) / 2 then 64 * k else (r + 1) / 2)))
    (.lit 0 (by omega)) (.var h12) (.lit 64 (by omega)) (by omega) (by omega) ok
    (fun k t a h => (setVar_ne t a (by simp)).trans h)
    (by
      rw [h5, show (if 64 * 0 < (r + 1) / 2 then 64 * 0 else (r + 1) / 2) = 0 by split <;> omega]
      rcases Nat.eq_zero_or_pos M with rfl | h
      · rfl
      · rw [Nat.mul_zero, part_zero h]) ?_
  · refine ⟨key.1, key.2.trans ?_⟩
    have e : ¬ 64 * trip 0 ((r + 1) / 2) 64 < (r + 1) / 2 := by
      unfold trip; rw [ite_eq_right (by omega)]; omega
    rw [ite_eq_right e, part_all (Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul (by omega) (by omega)))]
  · intro k t hk P ht A h13
    rw [Nat.zero_add] at hk h13
    have h1 : 1 * 1 ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_comm 64 k, ite_eq_left hk] at P
    have := blockStep_ok (inp := inp) ht ((congrArg _ (A.vars _ (by simp) (by decide))).trans hm)
      (by omega) ((congrArg _ (A.vars _ (by simp) (by decide))).trans h12) h13
      ((A.vars _ (by simp) (by decide)).trans h23) hk (by omega) hr hlo P
    rwa [show 64 * (k + 1) = k * 64 + 64 by omega]

/-- `blocks_ok` with the choice of the loop. -/
theorem candidates_ok {inp : Nat → ByteArray} {s : St} {M r : Nat} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 1)).toNat = M) (hodd : M = 0 ∨ M % 2 = 1)
    (h12 : (s.vars.get (.i64, 12)).toNat = (r + 1) / 2)
    (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M) (h5 : s.vars.get (.i64, 5) = 0#64)
    (hr : r < 2 ^ 32) (hlo : r * r ≤ M) (hhi : M < (r + 1) * (r + 1)) :
    (candidates.exec inp s).ok = true ∧
      (candidates.exec inp s).vars.get (.i64, 5) = BitVec.ofNat 64 (sigma M) := by
  have hc : truth ((Exp.cmp .ult (v64 1) (c64 (2 ^ blockLimit))).eval s.vars) =
      decide (M < 2 ^ blockLimit) := EvN.ult (.var hm) (.lit _ (by decide))
  unfold candidates
  rw [exec_ite hc]
  by_cases h : M < 2 ^ blockLimit
  · rw [ite_eq_left h]
    exact blocks_ok ok hm hodd h12 h23 h5 hr hlo hhi
  · rw [ite_eq_right h]
    have h0 : 0 < M := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_of_not_lt h)
    obtain ⟨r1, r2⟩ := steps_ok (inp := inp) (a := 0) (r := r) ok hm (by omega) (.lit 0 (by omega)) (.var h12)
      (by omega) (by omega) hr hlo (by rw [h5, Nat.mul_zero, part_zero h0])
    refine ⟨r1, r2.trans ?_⟩
    rw [part_all (Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul (by omega) (by omega)))]

/-! ## The program -/

/-- The size class of `m`: the root has at most `32 - k` bits. -/
theorem bySize_ok {e : Env} {M : Nat} (h1 : EvN e (v64 1) M) : ∃ k, k ≤ 24 ∧ M < 2 ^ (32 - k) * 2 ^ (32 - k) ∧
    EvN e (bySize 24 16 0) k ∧ EvN e (bySize (2 ^ 7) (2 ^ 15) (2 ^ 31)) (2 ^ (32 - k) / 2) := by
  have hM : M < 2 ^ 64 := h1 ▸ BitVec.isLt _
  have c1 := EvN.ult h1 (.lit (2 ^ 16) (by decide))
  have c2 := EvN.ult h1 (.lit (2 ^ 32) (by decide))
  have all : ∀ a b c : Nat, a < 2 ^ 64 → b < 2 ^ 64 → c < 2 ^ 64 →
      EvN e (bySize a b c) (if M < 2 ^ 16 then a else if M < 2 ^ 32 then b else c) := fun a b c ha hb hc =>
    EvN.sel c1 (.lit a ha) (EvN.sel c2 (.lit b hb) (.lit c hc))
  have x := all 24 16 0 (by decide) (by decide) (by decide)
  have y := all (2 ^ 7) (2 ^ 15) (2 ^ 31) (by decide) (by decide) (by decide)
  by_cases h : M < 2 ^ 16
  · rw [ite_eq_left h] at x y
    exact ⟨24, by omega, h, x, y⟩
  · rw [ite_eq_right h] at x y
    by_cases h' : M < 2 ^ 32
    · rw [ite_eq_left h'] at x y
      exact ⟨16, by omega, h', x, y⟩
    · rw [ite_eq_right h'] at x y
      exact ⟨0, by omega, hM, x, y⟩

theorem headS_ok (inp : Nat → ByteArray) (s : St) {n : BitVec 64}
    (h0 : s.vars.get (.i64, 0) = n) (h5 : s.vars.get (.i64, 5) = 0#64) :
    let t := headS.exec inp s
    t.ok = s.ok ∧ t.vars.get (.i64, 1) = n / (n &&& (0#64 - n)) ∧
      t.vars.get (.i64, 2) = n &&& (0#64 - n) ∧ t.vars.get (.i64, 3) = 0#64 ∧
      EvN t.vars (bySize (2 ^ 7) (2 ^ 15) (2 ^ 31)) (t.vars.get (.i64, 4)).toNat ∧
      t.vars.get (.i64, 5) = 0#64 := by
  obtain ⟨g, ok, _⟩ := exec_straight inp headS (by decide) s
  dsimp only
  refine ⟨ok, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g, ← h0]; rfl
  · rw [g, ← h0]; rfl
  · rw [g]; rfl
  · unfold EvN; rw [Exp.eval_eq, g]; rfl
  · rw [g]; exact h5

/-- `root_ok` for the search that leaves out the high bits. -/
theorem rootS_ok {inp : Nat → ByteArray} {s : St} {M : Nat} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 1)).toNat = M) (h3 : s.vars.get (.i64, 3) = 0#64)
    (h4 : EvN s.vars (bySize (2 ^ 7) (2 ^ 15) (2 ^ 31)) (s.vars.get (.i64, 4)).toNat) :
    let t := rootS.exec inp s
    t.ok = true ∧ ∃ r, (t.vars.get (.i64, 3)).toNat = r ∧ r < 2 ^ 32 ∧ r * r ≤ M ∧
      M < (r + 1) * (r + 1) := by
  obtain ⟨z, hz, hM, e1, e2⟩ := bySize_ok (.var hm)
  have h4 : (s.vars.get (.i64, 4)).toNat = 2 ^ (32 - z) / 2 := h4.symm.trans e2
  have key := for_rule (inp := inp) (x := 9) (hi := c64 32) (step := c64 1)
    (body := rootStep) (s := s)
    (fun k t => ∃ r, (t.vars.get (.i64, 3)).toNat = r ∧
      (t.vars.get (.i64, 4)).toNat = 2 ^ (32 - (z + k)) / 2 ∧ r + 2 ^ (32 - (z + k)) ≤ 2 ^ 32 ∧ r * r ≤ M ∧
      M < (r + 2 ^ (32 - (z + k))) * (r + 2 ^ (32 - (z + k))))
    e1 (.lit 32 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t a ⟨r, h1, h2, h⟩ => ⟨r, (congrArg _ (setVar_ne t a (by simp))).trans h1,
      (congrArg _ (setVar_ne t a (by simp))).trans h2, h⟩)
    ⟨0, by rw [h3]; rfl, h4, by
      rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by omega) (by omega), by omega, by
      rw [Nat.zero_add]; exact hM⟩ ?_
  · rw [trip_from, show z + (32 - z) = 32 by omega] at key
    obtain ⟨k1, r, h1, _, h2, h3, h4⟩ := key
    exact ⟨k1, r, h1, by simp at h2; omega, h3, by simpa using h4⟩
  · intro k t hk ⟨r, h1, h2, h3, h4, h5⟩ ht A _
    have hk : z + k < 32 := by omega
    have hp : 2 ^ (32 - (z + k)) = 2 * 2 ^ (32 - (z + (k + 1))) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [hp, Nat.mul_div_cancel_left _ (by omega)] at h2
    rw [hp] at h3 h5
    have hb := Nat.two_pow_pos (32 - (z + (k + 1)))
    generalize 2 ^ (32 - (z + (k + 1))) = b at *
    have hm' : (t.vars.get (.i64, 1)).toNat = M :=
      (congrArg _ (A.vars _ (by simp) (by decide))).trans hm
    obtain ⟨r1, r2, r3⟩ := rootStep_exec inp t hm' h1 h2 (by omega)
    refine ⟨r1.trans ht, _, r2, r3, ?_⟩
    by_cases c : (r + b) * (r + b) ≤ M
    · rw [ite_eq_left c]
      exact ⟨by omega, c, by rw [Nat.add_assoc, ← Nat.two_mul]; exact h5⟩
    · rw [ite_eq_right c]
      exact ⟨by omega, h4, by omega⟩

theorem middle_ok (inp : Nat → ByteArray) (s : St) {M r : Nat} (h1 : (s.vars.get (.i64, 1)).toNat = M)
    (h3 : (s.vars.get (.i64, 3)).toNat = r) (hr : r < 2 ^ 32) :
    let t := middle.exec inp s
    t.ok = s.ok ∧ (t.vars.get (.i64, 12)).toNat = (r + 1) / 2 ∧
      t.vars.get (.int .i32, 23) = BitVec.ofNat 32 M := by
  obtain ⟨g, ok, _⟩ := exec_straight inp middle (by decide) s
  dsimp only
  rw [g]
  generalize s.vars.get = f at *
  let m : BitVec 64 := f (.i64, 1)
  let R : BitVec 64 := f (.i64, 3)
  have hm : m.toNat = M := h1
  have hR : R.toNat = r := h3
  refine ⟨ok, ?_, ?_⟩
  · show ((R + 1#64) >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hR, Nat.shiftRight_eq_div_pow]
    show (r + 1) % 2 ^ 64 / 2 ^ 1 = _
    omega
  · show m.setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hm, BitVec.toNat_ofNat]

theorem sieve_body_ok (inp : Nat → ByteArray) (s : St) {n : BitVec 64} (ok : s.ok = true)
    (h0 : s.vars.get (.i64, 0) = n) (h5 : s.vars.get (.i64, 5) = 0#64) :
    let t := candidates.exec inp (middle.exec inp (rootS.exec inp (headS.exec inp s)))
    t.ok = true ∧ (v64 5 * (v64 2 + v64 2 - c64 1)).eval t.vars =
      BitVec.ofNat 64 (sigma n.toNat) := by
  obtain ⟨M, m1, m2, m3⟩ := split_ok n
  obtain ⟨ok1, f1, f2, f3, f4, f5⟩ := headS_ok inp s h0 h5
  generalize headS.exec inp s = s1 at *
  obtain ⟨ok2, r, r1, r2, r3, r4⟩ :=
    rootS_ok (inp := inp) (s := s1) (ok1.trans ok) ((congrArg _ f1).trans m1) f3 f4
  have k1 : ∀ i, i ∈ [1, 2, 5] → (rootS.exec inp s1).vars.get (.i64, i) = s1.vars.get (.i64, i) :=
    fun i hi => exec_vars inp rootS (by revert i; decide) s1
  change (rootS.exec inp s1).ok = true at ok2
  change ((rootS.exec inp s1).vars.get (.i64, 3)).toNat = r at r1
  generalize rootS.exec inp s1 = s2 at *
  have g1 := (congrArg _ ((k1 1 (by decide)).trans f1)).trans m1
  obtain ⟨ok3, g12, g23⟩ := middle_ok inp s2 g1 r1 r2
  have k2 : ∀ i, i ∈ [1, 2, 5] → (middle.exec inp s2).vars.get (.i64, i) = s2.vars.get (.i64, i) :=
    fun i hi => exec_vars inp middle (by revert i; decide) s2
  generalize middle.exec inp s2 = s3 at *
  obtain ⟨ok4, r5⟩ := candidates_ok (inp := inp) (s := s3) (ok3.trans ok2)
    ((congrArg _ (k2 1 (by decide))).trans g1) m2 g12 g23
    ((k2 5 (by decide)).trans ((k1 5 (by decide)).trans f5)) r2 r3 r4
  have k3 : (candidates.exec inp s3).vars.get (.i64, 2) = n &&& (0#64 - n) :=
    (exec_vars inp candidates (by decide) s3).trans
      ((k2 2 (by decide)).trans ((k1 2 (by decide)).trans f2))
  dsimp only
  generalize candidates.exec inp s3 = s4 at *
  refine ⟨ok4, Eq.trans ?_ m3⟩
  show (show BitVec 64 from s4.vars.get (.i64, 5)) * ((show BitVec 64 from s4.vars.get (.i64, 2)) +
    (show BitVec 64 from s4.vars.get (.i64, 2)) - 1#64) = _
  rw [k3, r5]

theorem sieve_body_exec (inp : Nat → ByteArray) (s : St) : sieveK.body.exec inp s =
    candidates.exec inp (middle.exec inp (rootS.exec inp (headS.exec inp s))) := rfl

theorem sieve_run_eq (xs : List Arg) : sieveK.run xs = candidates.exec (inputBuf xs) (middle.exec (inputBuf xs)
    (rootS.exec (inputBuf xs) (headS.exec (inputBuf xs) (sieveK.start xs)))) :=
  sieve_body_exec (inputBuf xs) (sieveK.start xs)

theorem sieve_start_ok (n : BitVec 64) : (sieveK.start [.word .i64 n]).ok = true ∧
    (sieveK.start [.word .i64 n]).vars.get (.i64, 0) = n ∧
    (sieveK.start [.word .i64 n]).vars.get (.i64, 5) = 0#64 ∧
    (sieveK.start [.word .i64 n]).used = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem sieveK_run (n : BitVec 64) :
    (sieveK.run [.word .i64 n]).ok = true ∧
      (v64 5 * (v64 2 + v64 2 - c64 1)).eval (sieveK.run [.word .i64 n]).vars =
        BitVec.ofNat 64 (sigma n.toNat) := by
  obtain ⟨ok, h0, h5, _⟩ := sieve_start_ok n
  rw [sieve_run_eq]
  generalize sieveK.start [.word .i64 n] = s at *
  generalize inputBuf [.word .i64 n] = inp
  exact sieve_body_ok inp s ok h0 h5

theorem sieve_denote_eq (xs : List Arg) : sieveK.denote xs =
    .word .i64 ((v64 5 * (v64 2 + v64 2 - c64 1)).eval (sieveK.run xs).vars) := rfl

/-- **The sieve kernel is right.** For every 64-bit word, `sieveK` returns the answer of the unchanged naive
program. -/
theorem sieve_denote (n : UInt64) :
    sieveK.inBounds [.word .i64 n.toBitVec] = true ∧
      sieveK.denote [.word .i64 n.toBitVec] = .word .i64 (divisorSum n).toBitVec := by
  rw [inBounds_eq, sieve_denote_eq, ← answer_eq]
  obtain ⟨h1, h2⟩ := sieveK_run n.toBitVec
  exact ⟨h1, by rw [h2]⟩

theorem sieveK_check : sieveK.check = true := by decide

theorem sieve_used_eq (xs : List Arg) :
    sieveK.used xs = (sieveK.body.exec (inputBuf xs) (sieveK.start xs)).used := rfl

theorem sieveK_used (n : BitVec 64) : sieveK.used [.word .i64 n] = 0 := by
  rw [sieve_used_eq, exec_used _ sieveK.body (by decide)]
  exact (sieve_start_ok n).2.2.2

/-- **The machine version**, as `divisor_machine`. -/
theorem sieve_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M sieveK) (st : ExecState)
    (hm : WF st.mem) (hr : A.Room 0 st.mem) (n : UInt64) :
    ∃ F m', (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = st.mem.allocs) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc (.int .i64) "k1_divisor_sum" [.bits .i64 n.toBitVec]
          A.oracle =
        .inr (bindReg { st with mem := m' } dst (.bits .i64 (divisorSum n).toBitVec)) := by
  have h := sieve_denote n
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A sieveK M sieveK_check hM st hm
    (.word .i64 n.toBitVec .nil) h.1 (sieveK_used _ ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, rfl, k1⟩ := h1
  exact ⟨F, m', ⟨k0, k1⟩, run⟩

/-- Every premise of `sieve_machine` holds for the module `lowerModule sieveK`, the empty memory and the
bump allocator, for every input. -/
theorem sieve_machine_all (n : UInt64) : ∃ F m', ∀ f, F ≤ f → ∀ dst,
    runCallWith (lowerModule sieveK) f {} (some dst) .ccc (.int .i64) "k1_divisor_sum"
        [.bits .i64 n.toBitVec] bump.oracle =
      .inr (bindReg { mem := m' } dst (.bits .i64 (divisorSum n).toBitVec)) := by
  obtain ⟨F, m', _, run⟩ := sieve_machine bump (lowerModule sieveK)
    (lowerModule_hosts sieveK_check) {} ⟨by simp, by simp⟩ ⟨by simp, by decide⟩ n
  exact ⟨F, m', run⟩

end LeanNative.Loop.Divisor
