import LeanNative.Roadmap.Loop.DivisorProof

/-! # The arithmetic of the 32-bit sieve -/

namespace LeanNative.Loop.Divisor

open _root_.DivisorSum (part part_skip)

/-! ## The inverse modulo `2 ^ 32` -/

/-- `3 * d xor 2` is the inverse of an odd `d` modulo 32. -/
theorem five_bits32 (d : BitVec 32) (hd : d.toNat % 2 = 1) :
    ∃ c, 1#32 - d * ((3#32 * d) ^^^ 2#32) = 32#32 * c := by
  have small : ∀ r, r < 32 → r % 2 = 1 → r * ((3 * r % 32) ^^^ 2) % 32 = 1 := by decide
  have hy : ((3#32 * d) ^^^ 2#32).toNat % 32 = (3 * (d.toNat % 32) % 32) ^^^ 2 := by
    rw [BitVec.toNat_xor, BitVec.toNat_mul]
    show ((3 * d.toNat % 2 ^ 32) ^^^ 2) % 2 ^ 5 = _
    rw [Nat.xor_mod_two_pow]
    congr 1
    omega
  have hp : (d * ((3#32 * d) ^^^ 2#32)).toNat % 32 = 1 := by
    have := small (d.toNat % 32) (Nat.mod_lt _ (by omega)) (by omega)
    rw [← hy, ← Nat.mul_mod] at this
    rw [BitVec.toNat_mul]; omega
  generalize d * ((3#32 * d) ^^^ 2#32) = p at hp
  refine ⟨BitVec.ofNat 32 ((1#32 - p).toNat / 32), BitVec.eq_of_toNat_eq ?_⟩
  have hl := (1#32 - p).isLt
  have hp' := p.isLt
  have he : (1#32 - p).toNat % 32 = 0 := by
    rw [BitVec.toNat_sub]; show (2 ^ 32 - p.toNat + 1) % 2 ^ 32 % 32 = 0; omega
  rw [BitVec.toNat_mul]
  show _ = 32 * ((1#32 - p).toNat / 32 % 2 ^ 32) % 2 ^ 32
  omega

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-- Three rounds square the error `e` three times. -/
theorem ring_rounds3 {d x e : R} (h : d * x = 1 - e) (h0 : e * e * (e * e) * (e * e * (e * e)) = 0) :
    d * (x * (1 + e) * (1 + e * e) * (1 + e * e * (e * e))) = 1 := by grind

theorem ring_small3 {k c : R} (h : k * k * (k * k) * (k * k * (k * k)) = 0) :
    k * c * (k * c) * (k * c * (k * c)) * (k * c * (k * c) * (k * c * (k * c))) = 0 := by grind

end Ring

/-- The value that `inverse32` leaves in variable 21. -/
def inv32 (d : BitVec 32) : BitVec 32 :=
  let x := (3#32 * d) ^^^ 2#32
  let e := 1#32 - d * x
  let e2 := e * e
  x * (1#32 + e) * (1#32 + e2) * (1#32 + e2 * e2)

/-- **Lemma 1.** -/
theorem mul_inv32 {d : BitVec 32} (hd : d.toNat % 2 = 1) : d * inv32 d = 1#32 := by
  obtain ⟨c, hc⟩ := five_bits32 d hd
  unfold inv32
  generalize (3#32 * d) ^^^ 2#32 = x at hc ⊢
  dsimp only
  generalize he : 1#32 - d * x = e at hc ⊢
  refine ring_rounds3 (ring_error he) ?_
  rw [hc]
  exact ring_small3 (by decide)

/-! ## The sieve drops no divisor -/

/-- The test of the candidate `d` with the limit `l`, on numbers. -/
def Passes (M d l : Nat) : Prop := (BitVec.ofNat 32 M * inv32 (BitVec.ofNat 32 d)).toNat ≤ l

/-- **Lemma 2.** A divisor passes the test for every limit from `M / d` on. The candidate needs no bound. -/
theorem passes {M d l : Nat} (hd : d % 2 = 1) (h : d ∣ M) (hl : M / d ≤ l) : Passes M d l := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_div_cancel_left c (by omega)] at hl
  have hodd : (BitVec.ofNat 32 d).toNat % 2 = 1 := by rw [BitVec.toNat_ofNat]; omega
  unfold Passes
  rw [BitVec.ofNat_mul, ring_quot (mul_inv32 hodd), BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) hl

/-- The same for the limit of a block: `a` is not above the candidate. -/
theorem passes_block {M a d : Nat} (h0 : 0 < a) (ha : a ≤ d) (hd : d % 2 = 1) (h : d ∣ M) :
    Passes M d (M / a) :=
  passes hd h (Nat.div_le_div_left ha h0)

/-! ## A run of candidates without a divisor -/

theorem part_run {M a : Nat} (hm : M % 2 = 1) : ∀ {n : Nat},
    (∀ j, j < n → ¬ 2 * (a + j) + 1 ∣ M) → part M (2 * (a + n)) = part M (2 * a)
  | 0, _ => rfl
  | n + 1, h => by
    rw [show 2 * (a + (n + 1)) = 2 * (a + n) + 1 + 1 by omega, part_skip fun ⟨c, hc⟩ => by
      rw [show 2 * (a + n) + 1 + 1 = 2 * (a + n + 1) by omega, Nat.mul_assoc] at hc; omega,
      part_skip (h n (by omega)), part_run hm fun j hj => h j (by omega)]

#print axioms mul_inv32
#print axioms passes_block
#print axioms part_run

end LeanNative.Loop.Divisor
