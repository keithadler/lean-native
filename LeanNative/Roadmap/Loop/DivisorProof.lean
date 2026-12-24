import LeanNative.Roadmap.Loop.Reason
import LeanNative.Roadmap.Loop.DivisorK
import LeanNative.Roadmap.Loop.DivisorMath
import LeanNative.Roadmap.Loop.Witness

/-! # `divisorK` computes the naive divisor sum, for every 64-bit word -/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open _root_.DivisorSum (sigma part both part_two part_all part_zero sigma_pow divisorSum)

/-! ## The lowest set bit -/

theorem exists_odd (n : Nat) (h : 0 < n) : ∃ j m, n = 2 ^ j * m ∧ m % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n % 2 = 1
    · exact ⟨0, n, by simp, h2⟩
    · obtain ⟨j, m, e, hm⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨j + 1, m, by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← e]; omega, hm⟩

theorem low_bit {n : BitVec 64} {j t : Nat} (h : n.toNat = 2 ^ j * (2 * t + 1)) :
    (n &&& (0#64 - n)).toNat = 2 ^ j := by
  have hn := n.isLt
  have hj : j < 64 := by
    refine (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (Nat.lt_of_le_of_lt ?_ hn)
    rw [h]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hp : (2 : Nat) ^ 64 = 2 ^ j * 2 ^ (64 - j) := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : 2 * t < 2 ^ (64 - j) := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ j) ?_
    rw [← hp]; refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) (h ▸ hn)
  have hneg : (0#64 - n).toNat = 2 ^ j * (2 ^ (64 - j) - (2 * t + 1)) := by
    have hpos : 0 < n.toNat := by rw [h]; exact Nat.mul_pos (Nat.two_pow_pos j) (by omega)
    rw [Nat.mul_sub, ← hp, ← h, BitVec.toNat_sub]
    show (2 ^ 64 - n.toNat + 0) % 2 ^ 64 = _
    omega
  rw [BitVec.toNat_and, hneg, h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_succ hlt, Nat.testBit_two_pow]
  by_cases hi : j ≤ i
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left]
    cases s with
    | zero => simp [Nat.testBit_zero]; omega
    | succ s =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * t + 1) / 2 = t by omega,
        show 2 * t / 2 = t by omega, show decide (j = j + (s + 1)) = false by simp]
      cases t.testBit s <;> simp
  · rw [show decide (i ≥ j) = false by simpa using hi, show decide (j = i) = false by simp; omega]
    rfl

/-! ## The inverse modulo `2 ^ 64` -/

/-- `3 * d xor 2` is the inverse of an odd `d` modulo 32. -/
theorem five_bits (d : BitVec 64) (hd : d.toNat % 2 = 1) :
    ∃ c, 1#64 - d * ((3#64 * d) ^^^ 2#64) = 32#64 * c := by
  have small : ∀ r, r < 32 → r % 2 = 1 → r * ((3 * r % 32) ^^^ 2) % 32 = 1 := by decide
  have hy : ((3#64 * d) ^^^ 2#64).toNat % 32 = (3 * (d.toNat % 32) % 32) ^^^ 2 := by
    rw [BitVec.toNat_xor, BitVec.toNat_mul]
    show ((3 * d.toNat % 2 ^ 64) ^^^ 2) % 2 ^ 5 = _
    rw [Nat.xor_mod_two_pow]
    congr 1
    omega
  have hp : (d * ((3#64 * d) ^^^ 2#64)).toNat % 32 = 1 := by
    have := small (d.toNat % 32) (Nat.mod_lt _ (by omega)) (by omega)
    rw [← hy, ← Nat.mul_mod] at this
    rw [BitVec.toNat_mul]; omega
  generalize d * ((3#64 * d) ^^^ 2#64) = p at hp
  refine ⟨BitVec.ofNat 64 ((1#64 - p).toNat / 32), BitVec.eq_of_toNat_eq ?_⟩
  have hl := (1#64 - p).isLt
  have hp' := p.isLt
  have he : (1#64 - p).toNat % 32 = 0 := by
    rw [BitVec.toNat_sub]; show (2 ^ 64 - p.toNat + 1) % 2 ^ 64 % 32 = 0; omega
  rw [BitVec.toNat_mul]
  show _ = 32 * ((1#64 - p).toNat / 32 % 2 ^ 64) % 2 ^ 64
  omega

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

theorem ring_error {a e : R} (h : 1 - a = e) : a = 1 - e := by grind

/-- Four rounds square the error `e` four times. -/
theorem ring_rounds {d x e : R} (h : d * x = 1 - e)
    (h0 : e * e * (e * e) * (e * e * (e * e)) * (e * e * (e * e) * (e * e * (e * e))) = 0) :
    d * (x * (1 + e) * (1 + e * e) * (1 + e * e * (e * e)) *
      (1 + e * e * (e * e) * (e * e * (e * e)))) = 1 := by grind

theorem ring_small {k c : R} (h : k * k * (k * k) * (k * k * (k * k)) *
    (k * k * (k * k) * (k * k * (k * k))) = 0) :
    k * c * (k * c) * (k * c * (k * c)) * (k * c * (k * c) * (k * c * (k * c))) *
      (k * c * (k * c) * (k * c * (k * c)) * (k * c * (k * c) * (k * c * (k * c)))) = 0 := by
  grind

theorem ring_back {d x m : R} (h : d * x = 1) : m * x * d = m := by grind

theorem ring_quot {d x c : R} (h : d * x = 1) : d * c * x = c := by grind

theorem ring_twos {p a b : R} (h : b + a = 2 * p * a) : a * (p + p - 1) = b := by grind

end Ring

/-- The value that `inverse` leaves in variable 7. -/
def inv (d : BitVec 64) : BitVec 64 :=
  let x := (3#64 * d) ^^^ 2#64
  let e := 1#64 - d * x
  let e2 := e * e
  let e4 := e2 * e2
  x * (1#64 + e) * (1#64 + e2) * (1#64 + e4) * (1#64 + e4 * e4)

theorem mul_inv {d : BitVec 64} (hd : d.toNat % 2 = 1) : d * inv d = 1#64 := by
  obtain ⟨c, hc⟩ := five_bits d hd
  unfold inv
  generalize (3#64 * d) ^^^ 2#64 = x at hc ⊢
  dsimp only
  generalize he : 1#64 - d * x = e at hc ⊢
  refine ring_rounds (ring_error he) ?_
  rw [hc]
  exact ring_small (by decide)

/-! ## The exactness test -/

/-- `q * d < 2 ^ 64`, from 32-bit halves. -/
theorem high_half {q d : Nat} (hq : q < 2 ^ 64) (hd : d < 2 ^ 32) :
    ((q / 2 ^ 32 * d % 2 ^ 64 + q % 2 ^ 32 * d % 2 ^ 64 / 2 ^ 32) % 2 ^ 64) / 2 ^ 32 = 0 ↔
      q * d < 2 ^ 64 := by
  have h1 : q / 2 ^ 32 * d ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : q % 2 ^ 32 * d ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : q * d = 2 ^ 32 * (q / 2 ^ 32 * d) + q % 2 ^ 32 * d := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
  rw [h3]
  generalize q / 2 ^ 32 * d = a at *
  generalize q % 2 ^ 32 * d = b at *
  omega

/-- The quotient by the inverse is small exactly for a divisor, and then it is the quotient. -/
theorem quotient {m d q : BitVec 64} (h : d * inv d = 1#64) (hq : q = m * inv d)
    (h0 : 0 < d.toNat) : (q.toNat * d.toNat < 2 ^ 64 ↔ d.toNat ∣ m.toNat) ∧
      (d.toNat ∣ m.toNat → q.toNat = m.toNat / d.toNat) := by
  have hm := m.isLt
  have e1 : q * d = m := by rw [hq]; exact ring_back h
  have e2 : d.toNat ∣ m.toNat → q.toNat = m.toNat / d.toNat := by
    rintro ⟨c, hc⟩
    have hle : c ≤ d.toNat * c := Nat.le_mul_of_pos_left c h0
    have : m = d * BitVec.ofNat 64 c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), ← hc,
        Nat.mod_eq_of_lt hm]
    have : q = BitVec.ofNat 64 c := by rw [hq, this]; exact ring_quot h
    rw [this, hc, Nat.mul_div_cancel_left c h0, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨fun h' => ⟨q.toNat, ?_⟩, fun h' => ?_⟩, e2⟩
  · have := congrArg BitVec.toNat e1
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h'] at this
    rw [← this, Nat.mul_comm]
  · rw [e2 h', Nat.div_mul_cancel h']; exact hm

theorem test_eq {q d : BitVec 64} (hd : d.toNat < 2 ^ 32) :
    (((q >>> 32) * (d &&& 4294967295#64) +
      ((q &&& 4294967295#64) * (d &&& 4294967295#64)) >>> 32) >>> 32 == 0#64) =
      decide (q.toNat * d.toNat < 2 ^ 64) := by
  have hand : ∀ x : BitVec 64, (x &&& 4294967295#64).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← high_half q.isLt hd, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul, hand,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hd]
  rfl

theorem pair_eq (d q : BitVec 64) : d + (if (q == d) = true then 0#64 else q) =
    BitVec.ofNat 64 (d.toNat + if q.toNat = d.toNat then 0 else q.toNat) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 1
  by_cases h' : q = d
  · rw [h', ite_eq_left (by simp), ite_eq_left rfl]
  · rw [ite_eq_right (by simpa using h'), ite_eq_right (fun x => h' (BitVec.eq_of_toNat_eq x)),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## One round of each loop -/

theorem truth_ofBool (b : Bool) : truth (BitVec.ofBool b) = b := by cases b <;> rfl

theorem pairStep_exec (inp : Nat → ByteArray) (t : St) {k M : Nat}
    (hk : (t.vars.get (.i64, 11)).toNat = k) (hm : (t.vars.get (.i64, 1)).toNat = M)
    (hd : 2 * k + 1 < 2 ^ 32) :
    (pairStep.exec inp t).ok = t.ok ∧ (pairStep.exec inp t).vars.get (.i64, 5) =
      (show BitVec 64 from t.vars.get (.i64, 5)) + BitVec.ofNat 64 (both M (2 * k + 1)) := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp pairStep (by decide) t
  refine ⟨h2, ?_⟩
  rw [h1]
  generalize t.vars.get = r at hk hm ⊢
  let i : BitVec 64 := r (.i64, 11)
  let m : BitVec 64 := r (.i64, 1)
  have hk : i.toNat = k := hk
  have hm : m.toNat = M := hm
  let d := i + i + 1#64
  let q := m * inv d
  have hd' : d.toNat = 2 * k + 1 := by
    show ((i + i) + 1#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, hk]
    show ((k + k) % 2 ^ 64 + 1) % 2 ^ 64 = _
    omega
  have hinv := mul_inv (d := d) (by omega)
  obtain ⟨q1, q2⟩ := quotient (m := m) (q := q) hinv rfl (by omega)
  let c := (((q >>> 32) * (d &&& 4294967295#64) +
    ((q &&& 4294967295#64) * (d &&& 4294967295#64)) >>> 32) >>> 32 == 0#64)
  have e : pairStep.regs r (.i64, 5) = (show BitVec 64 from r (.i64, 5)) + if truth (BitVec.ofBool c) then
      d + (if truth (BitVec.ofBool (q == d)) then 0#64 else q) else 0#64 := rfl
  have hc : c = decide (2 * k + 1 ∣ M) :=
    (test_eq (by omega)).trans (decide_eq_decide.2 (by rw [← hd', ← hm]; exact q1))
  rw [e, truth_ofBool, truth_ofBool, hc]
  congr 1
  unfold both
  by_cases h : 2 * k + 1 ∣ M
  · have hq : M / (2 * k + 1) = q.toNat := by rw [← hd', ← hm]; exact (q2 (by rwa [hd', hm])).symm
    rw [ite_eq_left (decide_eq_true h), ite_eq_left h, hq, ← hd']
    exact pair_eq d q
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]

/-- `r` is the root as far as the bits from `b` up are concerned. -/
theorem rootStep_exec (inp : Nat → ByteArray) (t : St) {M r b : Nat}
    (hm : (t.vars.get (.i64, 1)).toNat = M) (hr : (t.vars.get (.i64, 3)).toNat = r)
    (hb : (t.vars.get (.i64, 4)).toNat = b) (h : r + b < 2 ^ 32) :
    (rootStep.exec inp t).ok = t.ok ∧
      ((rootStep.exec inp t).vars.get (.i64, 3)).toNat =
        (if (r + b) * (r + b) ≤ M then r + b else r) ∧
      ((rootStep.exec inp t).vars.get (.i64, 4)).toNat = b / 2 := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp rootStep (by decide) t
  refine ⟨h2, ?_⟩
  rw [h1]
  generalize t.vars.get = g at *
  let R : BitVec 64 := g (.i64, 3)
  let B : BitVec 64 := g (.i64, 4)
  let N : BitVec 64 := g (.i64, 1)
  have hm : N.toNat = M := hm
  have hr : R.toNat = r := hr
  have hb : B.toNat = b := hb
  have hs : (R + B).toNat = r + b := by
    rw [BitVec.toNat_add, hr, hb]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have hq : (r + b) * (r + b) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt h) (Nat.le_pred_of_lt h)) (by decide)
  constructor
  · show (if truth (BitVec.ofBool (((R + B) * (R + B)).ule
      N)) then R + B else R : BitVec 64).toNat = _
    rw [truth_ofBool, BitVec.ule, BitVec.toNat_mul, hs, hm, Nat.mod_eq_of_lt hq]
    by_cases c : (r + b) * (r + b) ≤ M
    · rw [ite_eq_left (by simpa using c), ite_eq_left c, hs]
    · rw [ite_eq_right (by simpa using c), ite_eq_right c, hr]
  · show (B >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]

/-! ## The loops -/

theorem root_ok {inp : Nat → ByteArray} {s : St} {M : Nat} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 1)).toNat = M) (h3 : s.vars.get (.i64, 3) = 0#64)
    (h4 : s.vars.get (.i64, 4) = 2147483648#64) :
    let t := (Stmt.for_ 9 (c64 0) (c64 32) (c64 1) rootStep).exec inp s
    t.ok = true ∧ ∃ r, (t.vars.get (.i64, 3)).toNat = r ∧ r < 2 ^ 32 ∧ r * r ≤ M ∧
      M < (r + 1) * (r + 1) := by
  have hM : M < 2 ^ 64 := hm ▸ (s.vars.get (.i64, 1)).isLt
  have key := for_rule (inp := inp) (x := 9) (lo := c64 0) (hi := c64 32) (step := c64 1)
    (body := rootStep) (s := s)
    (fun k t => ∃ r, (t.vars.get (.i64, 3)).toNat = r ∧
      (t.vars.get (.i64, 4)).toNat = 2 ^ (32 - k) / 2 ∧ r + 2 ^ (32 - k) ≤ 2 ^ 32 ∧ r * r ≤ M ∧
      M < (r + 2 ^ (32 - k)) * (r + 2 ^ (32 - k)))
    (.lit 0 (by omega)) (.lit 32 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t a ⟨r, h1, h2, h⟩ => ⟨r, (congrArg _ (setVar_ne t a (by simp))).trans h1,
      (congrArg _ (setVar_ne t a (by simp))).trans h2, h⟩)
    ⟨0, by rw [h3]; rfl, by rw [h4]; rfl, by omega, by omega, by
      show M < (0 + 2 ^ 32) * (0 + 2 ^ 32); omega⟩ ?_
  · rw [trip_one] at key
    obtain ⟨k1, r, h1, _, h2, h3, h4⟩ := key
    exact ⟨k1, r, h1, by simp at h2; omega, h3, by simpa using h4⟩
  · intro k t hk ⟨r, h1, h2, h3, h4, h5⟩ ht A _
    have hk : k < 32 := by omega
    have hp : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [hp, Nat.mul_div_cancel_left _ (by omega)] at h2
    rw [hp] at h3 h5
    have hb := Nat.two_pow_pos (32 - (k + 1))
    generalize 2 ^ (32 - (k + 1)) = b at *
    have hm' : (t.vars.get (.i64, 1)).toNat = M :=
      (congrArg _ (A.vars _ (by simp) (by decide))).trans hm
    obtain ⟨r1, r2, r3⟩ := rootStep_exec inp t hm' h1 h2 (by omega)
    refine ⟨r1.trans ht, _, r2, r3, ?_⟩
    by_cases c : (r + b) * (r + b) ≤ M
    · rw [ite_eq_left c]
      exact ⟨by omega, c, by rw [Nat.add_assoc, ← Nat.two_mul]; exact h5⟩
    · rw [ite_eq_right c]
      exact ⟨by omega, h4, by omega⟩

theorem pairs_ok {inp : Nat → ByteArray} {s : St} {M r : Nat} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 1)).toNat = M) (hodd : M = 0 ∨ M % 2 = 1)
    (h3 : (s.vars.get (.i64, 3)).toNat = r) (h5 : s.vars.get (.i64, 5) = 0#64)
    (hr : r < 2 ^ 32) (hlo : r * r ≤ M) (hhi : M < (r + 1) * (r + 1)) :
    let t := (Stmt.for_ 11 (c64 0) (lshr (v64 3 + c64 1) 1) (c64 1) pairStep).exec inp s
    t.ok = true ∧ t.vars.get (.i64, 5) = BitVec.ofNat 64 (sigma M) := by
  have hhalf : EvN s.vars (lshr (v64 3 + c64 1) 1) ((r + 1) / 2 ^ 1) :=
    ((EvN.var h3).add (.lit 1 (by omega)) (by omega)).lshr (k := 1) (by omega)
  have key := for_rule (inp := inp) (x := 11) (lo := c64 0) (step := c64 1)
    (body := pairStep) (s := s)
    (fun k t => t.vars.get (.i64, 5) = BitVec.ofNat 64 (part M (2 * k)))
    (.lit 0 (by omega)) hhalf (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t a h => (setVar_ne t a (by simp)).trans h)
    (by
      rw [h5]
      rcases Nat.eq_zero_or_pos M with rfl | h
      · rfl
      · rw [Nat.mul_zero, part_zero h]) ?_
  · rw [trip_one] at key
    refine ⟨key.1, key.2.trans ?_⟩
    rw [part_all (Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul (by omega) (by omega)))]
  · intro k t hk P ht A h11
    rw [Nat.zero_add, Nat.mul_one] at hk h11
    have hle : 2 * k + 1 ≤ r := by omega
    have hsq := Nat.le_trans (Nat.mul_le_mul hle hle) hlo
    have hm' : (t.vars.get (.i64, 1)).toNat = M :=
      (congrArg _ (A.vars _ (by simp) (by decide))).trans hm
    obtain ⟨r1, r2⟩ := pairStep_exec inp t h11 hm' (by omega)
    refine ⟨r1.trans ht, r2.trans ?_⟩
    have : 0 < (2 * k + 1) * (2 * k + 1) := Nat.mul_pos (by omega) (by omega)
    rw [P, part_two (by omega) hsq, BitVec.ofNat_add]

/-! ## The program -/

/-- The opening: `n = p * m`. -/
theorem split_ok (n : BitVec 64) : ∃ M, (n / (n &&& (0#64 - n))).toNat = M ∧
    (M = 0 ∨ M % 2 = 1) ∧ BitVec.ofNat 64 (sigma M) *
      ((n &&& (0#64 - n)) + (n &&& (0#64 - n)) - 1#64) = BitVec.ofNat 64 (sigma n.toNat) := by
  rcases Nat.eq_zero_or_pos n.toNat with h | h
  · obtain rfl : n = 0#64 := BitVec.eq_of_toNat_eq h
    exact ⟨0, by decide, .inl rfl, by decide⟩
  · obtain ⟨j, m, e, hm⟩ := exists_odd _ h
    have hp : (n &&& (0#64 - n)).toNat = 2 ^ j :=
      low_bit (t := m / 2) (by rw [e]; congr 1; omega)
    refine ⟨m, ?_, .inr hm, ?_⟩
    · rw [BitVec.toNat_udiv, hp, e, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
    · have h1 := congrArg (BitVec.ofNat 64) (sigma_pow hm j).1
      rw [← e, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul, ← hp, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at h1
      generalize n &&& (0#64 - n) = p at *
      exact ring_twos h1

def head : Stmt :=
  block [set 2 (.bin .and_ (v64 0) (c64 0 - v64 0)), set 1 (.bin .udiv (v64 0) (v64 2)),
    set 3 (c64 0), set 4 (c64 (2 ^ 31))]

theorem head_ok (inp : Nat → ByteArray) (s : St) {n : BitVec 64}
    (h0 : s.vars.get (.i64, 0) = n) (h5 : s.vars.get (.i64, 5) = 0#64) :
    let t := head.exec inp s
    t.ok = s.ok ∧ t.vars.get (.i64, 1) = n / (n &&& (0#64 - n)) ∧
      t.vars.get (.i64, 2) = n &&& (0#64 - n) ∧ t.vars.get (.i64, 3) = 0#64 ∧
      t.vars.get (.i64, 4) = 2147483648#64 ∧ t.vars.get (.i64, 5) = 0#64 := by
  obtain ⟨g, ok, _⟩ := exec_straight inp head (by decide) s
  dsimp only
  rw [g, ← h0]
  generalize s.vars.get = r at h5 ⊢
  exact ⟨ok, rfl, rfl, rfl, rfl, h5⟩

def L1 : Stmt := .for_ 9 (c64 0) (c64 32) (c64 1) rootStep
def L2 : Stmt := .for_ 11 (c64 0) (lshr (v64 3 + c64 1) 1) (c64 1) pairStep

theorem body_ok (inp : Nat → ByteArray) (s : St) {n : BitVec 64} (ok : s.ok = true)
    (h0 : s.vars.get (.i64, 0) = n) (h5 : s.vars.get (.i64, 5) = 0#64) :
    let t := L2.exec inp (L1.exec inp (head.exec inp s))
    t.ok = true ∧ (v64 5 * (v64 2 + v64 2 - c64 1)).eval t.vars =
      BitVec.ofNat 64 (sigma n.toNat) := by
  obtain ⟨M, m1, m2, m3⟩ := split_ok n
  obtain ⟨ok1, f1, f2, f3, f4, f5⟩ := head_ok inp s h0 h5
  generalize head.exec inp s = s1 at *
  obtain ⟨ok2, r, r1, r2, r3, r4⟩ :=
    root_ok (inp := inp) (s := s1) (ok1.trans ok) ((congrArg _ f1).trans m1) f3 f4
  have k1 : ∀ i, i ∈ [1, 2, 5] → (L1.exec inp s1).vars.get (.i64, i) = s1.vars.get (.i64, i) :=
    fun i hi => exec_vars inp L1 (by revert i; decide) s1
  change (L1.exec inp s1).ok = true at ok2
  change ((L1.exec inp s1).vars.get (.i64, 3)).toNat = r at r1
  generalize L1.exec inp s1 = s2 at *
  obtain ⟨ok3, r5⟩ := pairs_ok (inp := inp) (s := s2) ok2
    ((congrArg _ ((k1 1 (by decide)).trans f1)).trans m1) m2 r1 ((k1 5 (by decide)).trans f5)
    r2 r3 r4
  have k2 : (L2.exec inp s2).vars.get (.i64, 2) = n &&& (0#64 - n) :=
    ((exec_vars inp L2 (by decide) s2).trans (k1 2 (by decide))).trans f2
  change (L2.exec inp s2).ok = true at ok3
  change (L2.exec inp s2).vars.get (.i64, 5) = _ at r5
  generalize L2.exec inp s2 = s3 at *
  refine ⟨ok3, Eq.trans ?_ m3⟩
  show (show BitVec 64 from s3.vars.get (.i64, 5)) * ((show BitVec 64 from s3.vars.get (.i64, 2)) +
    (show BitVec 64 from s3.vars.get (.i64, 2)) - 1#64) = _
  rw [k2, r5]

theorem body_exec (inp : Nat → ByteArray) (s : St) :
    divisorK.body.exec inp s = L2.exec inp (L1.exec inp (head.exec inp s)) := rfl

theorem run_eq (xs : List Arg) : divisorK.run xs =
    L2.exec (inputBuf xs) (L1.exec (inputBuf xs) (head.exec (inputBuf xs) (divisorK.start xs))) :=
  body_exec (inputBuf xs) (divisorK.start xs)

theorem start_ok (n : BitVec 64) : (divisorK.start [.word .i64 n]).ok = true ∧
    (divisorK.start [.word .i64 n]).vars.get (.i64, 0) = n ∧
    (divisorK.start [.word .i64 n]).vars.get (.i64, 5) = 0#64 ∧
    (divisorK.start [.word .i64 n]).used = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem divisorK_run (n : BitVec 64) :
    (divisorK.run [.word .i64 n]).ok = true ∧
      (v64 5 * (v64 2 + v64 2 - c64 1)).eval (divisorK.run [.word .i64 n]).vars =
        BitVec.ofNat 64 (sigma n.toNat) := by
  obtain ⟨ok, h0, h5, _⟩ := start_ok n
  rw [run_eq]
  generalize divisorK.start [.word .i64 n] = s at *
  generalize inputBuf [.word .i64 n] = inp
  exact body_ok inp s ok h0 h5

theorem denote_eq (xs : List Arg) : divisorK.denote xs =
    .word .i64 ((v64 5 * (v64 2 + v64 2 - c64 1)).eval (divisorK.run xs).vars) := rfl

theorem inBounds_eq (k : K) (xs : List Arg) : k.inBounds xs = (k.run xs).ok := rfl

theorem answer_eq (n : UInt64) :
    BitVec.ofNat 64 (sigma n.toBitVec.toNat) = (divisorSum n).toBitVec := by
  rw [_root_.DivisorSum.divisorSum_eq n]
  show _ = (UInt64.ofNat (sigma n.toBitVec.toNat)).toBitVec
  generalize sigma n.toBitVec.toNat = k
  rfl

/-- **Task 1.** For every 64-bit word, `divisorK` returns the answer of the unchanged naive
program. -/
theorem divisor_denote (n : UInt64) :
    divisorK.inBounds [.word .i64 n.toBitVec] = true ∧
      divisorK.denote [.word .i64 n.toBitVec] = .word .i64 (divisorSum n).toBitVec := by
  rw [inBounds_eq, denote_eq, ← answer_eq]
  obtain ⟨h1, h2⟩ := divisorK_run n.toBitVec
  exact ⟨h1, by rw [h2]⟩

theorem divisorK_check : divisorK.check = true := by decide

theorem used_eq (xs : List Arg) : divisorK.used xs = (divisorK.start xs).used :=
  exec_used (inputBuf xs) divisorK.body (by decide) (divisorK.start xs)

theorem divisorK_used (n : BitVec 64) : divisorK.used [.word .i64 n] = 0 := by
  rw [used_eq]; exact (start_ok n).2.2.2

/-- **The machine version.** In every module that contains `lower divisorK`, from every well-formed
state, the call returns the naive answer for all large fuels. The live blocks are the same as before
and keep their bytes. -/
theorem divisor_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M divisorK) (st : ExecState)
    (hm : WF st.mem) (hr : A.Room 0 st.mem) (n : UInt64) :
    ∃ F m', (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = st.mem.allocs) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc (.int .i64) "k1_divisor_sum" [.bits .i64 n.toBitVec]
          A.oracle =
        .inr (bindReg { st with mem := m' } dst (.bits .i64 (divisorSum n).toBitVec)) := by
  have h := divisor_denote n
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A divisorK M divisorK_check hM st hm
    (.word .i64 n.toBitVec .nil) h.1 (divisorK_used _ ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, rfl, k1⟩ := h1
  exact ⟨F, m', ⟨k0, k1⟩, run⟩

/-- Every premise of `divisor_machine` holds for the module `lowerModule divisorK`, the empty memory
and the bump allocator, for every input. -/
theorem divisor_machine_all (n : UInt64) : ∃ F m', ∀ f, F ≤ f → ∀ dst,
    runCallWith (lowerModule divisorK) f {} (some dst) .ccc (.int .i64) "k1_divisor_sum"
        [.bits .i64 n.toBitVec] bump.oracle =
      .inr (bindReg { mem := m' } dst (.bits .i64 (divisorSum n).toBitVec)) := by
  obtain ⟨F, m', _, run⟩ := divisor_machine bump (lowerModule divisorK)
    (lowerModule_hosts divisorK_check) {} ⟨by simp, by simp⟩ ⟨by simp, by decide⟩ n
  exact ⟨F, m', run⟩

#print axioms divisorK_run
#print axioms divisor_denote
#print axioms divisor_machine
#print axioms divisor_machine_all

end LeanNative.Loop.Divisor
