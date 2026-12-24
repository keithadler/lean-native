import LeanNative.Roadmap.Loop.WalshProof

/-! # The Walsh transform of size `2^a * 2^b` as two passes, and a transform of 16 lanes in 4 steps -/

namespace LeanNative.Loop.WalshP
open LeanNative.Loop LeanNative.Loop.Walsh
open _root_.Walsh (row sum signed sign idx splitRow sum_next sum_congr)

theorem signed_add (b : Bool) (x y : UInt32) : signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [signed, UInt32.neg_add, UInt32.sub_eq_add_neg]

theorem signed_signed (b d : Bool) (x : UInt32) : signed b (signed d x) = signed d (signed b x) := by
  cases b <;> cases d <;> simp [signed]

theorem sum_add (n : Nat) (f g : Nat → UInt32) : sum n (fun j => f j + g j) = sum n f + sum n g := by
  induction n with
  | zero => exact (UInt32.zero_add 0).symm
  | succ n ih => rw [sum_next, sum_next, sum_next, ih]; ac_rfl

theorem row_congr {n i : Nat} {f g : Nat → UInt32} (h : ∀ j, j < n → f j = g j) : row n i f = row n i g :=
  sum_congr fun j hj => by rw [h j hj]

/-- The transform is linear. -/
theorem row_lin (n i : Nat) (b : Bool) (f g : Nat → UInt32) :
    row n i (fun j => f j + signed b (g j)) = row n i f + signed b (row n i g) := by
  unfold row
  rw [_root_.Walsh.signed_sum, ← sum_add]
  exact sum_congr fun j _ => by rw [signed_add, signed_signed]

theorem row_one (g : Nat → UInt32) : row (2 ^ 0) 0 g = g 0 := UInt32.zero_add _

/-- **Two passes**: the inner one over the high digits of the inputs, the outer one over the low digits. -/
theorem row_two (a : Nat) : ∀ (b : Nat) {u v : Nat} (f : Nat → UInt32), v < 2 ^ a → u < 2 ^ b → a + b ≤ 64 →
    row (2 ^ (a + b)) (2 ^ a * u + v) f =
      row (2 ^ a) v fun j0 => row (2 ^ b) u fun j1 => f (2 ^ a * j1 + j0)
  | 0, u, v, f, hv, hu, _ => by
    obtain rfl : u = 0 := by omega
    rw [Nat.mul_zero, Nat.zero_add]
    exact row_congr fun j _ => by rw [row_one, Nat.mul_zero, Nat.zero_add]
  | b + 1, u, v, f, hv, hu, hs => by
    obtain ⟨d, u', hu', rfl⟩ : ∃ d u', u' < 2 ^ b ∧ u = idx b d u' := by
      rw [Nat.pow_succ] at hu
      by_cases h : u < 2 ^ b
      · exact ⟨false, u, h, rfl⟩
      · exact ⟨true, u - 2 ^ b, by omega, by simp only [idx, ite_true]; omega⟩
    have e : 2 ^ a * idx b d u' + v = idx (a + b) d (2 ^ a * u' + v) := by
      cases d
      · rfl
      · simp only [idx, ite_true]; rw [Nat.mul_add, Nat.pow_add]; omega
    have hlt : 2 ^ a * u' + v < 2 ^ (a + b) := by
      have := word_le (sz := 2 ^ a) hu'
      rw [Nat.pow_add, Nat.mul_comm (2 ^ a) (2 ^ b), Nat.mul_comm (2 ^ a) u']; omega
    rw [e, ← Nat.add_assoc, splitRow _ _ d hlt, row_two a b f hv hu' (by omega),
      row_two a b (fun j => f (2 ^ (a + b) + j)) hv hu' (by omega), ← row_lin]
    refine row_congr fun j0 _ => ?_
    rw [splitRow b u' d hu', decide_eq_true (show a + b < 64 by omega), decide_eq_true (show b < 64 by omega)]
    refine congrArg (fun x => _ + signed _ x) (row_congr fun j1 _ => congrArg f ?_)
    rw [Nat.mul_add, Nat.pow_add, Nat.add_assoc]

/-! ## 16 lanes -/

/-- One step of the transform of the lanes. -/
def laneF (d : Nat) (X : Nat → UInt32) (i : Nat) : UInt32 :=
  if i &&& d = 0 then X i + X (i ^^^ d) else X (i ^^^ d) - X i

theorem lane_two {f X : Nat → UInt32} {k Q : Nat} (L : Lev f 16 k X) (hQ : 16 = Q * (2 * 2 ^ k)) (hk : k < 4)
    (h : ∀ q, q < Q → ∀ i, i < 2 ^ k → pos 2 (2 ^ k) q i 0 &&& 2 ^ k = 0 ∧ pos 2 (2 ^ k) q i 0 ^^^ 2 ^ k = pos 2 (2 ^ k) q i 1 ∧
      pos 2 (2 ^ k) q i 1 &&& 2 ^ k ≠ 0 ∧ pos 2 (2 ^ k) q i 1 ^^^ 2 ^ k = pos 2 (2 ^ k) q i 0) :
    Lev f 16 (k + 1) (laneF (2 ^ k) X) := by
  refine L.two hQ (by omega) fun q i c hq hi hc => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h q hq i hi
  match c, hc with
  | 0, _ => rw [laneF, ite_eq_left h1, h2]; rfl
  | 1, _ => rw [laneF, ite_eq_right h3, h4]; rfl

theorem lanes_ok (X : Nat → UInt32) {l : Nat} (hl : l < 16) :
    laneF 8 (laneF 4 (laneF 2 (laneF 1 X))) l = row 16 l X := by
  have L0 : Lev X 16 0 X := fun q i _ hi => by
    obtain rfl : i = 0 := by omega
    rw [Nat.pow_zero, Nat.mul_one]; exact (T_zero X q).symm
  have L1 := lane_two (k := 0) (Q := 8) L0 (by decide) (by decide) (by decide)
  have L2 := lane_two (k := 1) (Q := 4) L1 (by decide) (by decide) (by decide)
  have L3 := lane_two (k := 2) (Q := 2) L2 (by decide) (by decide) (by decide)
  have L4 := lane_two (k := 3) (Q := 1) L3 (by decide) (by decide) (by decide)
  have := L4 0 l (by decide) hl
  simpa only [Nat.zero_mul, Nat.zero_add, T] using this

end LeanNative.Loop.WalshP
