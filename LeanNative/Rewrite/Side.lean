import LeanNative.Rewrite.DivisorFold
import LeanNative.Rewrite.Keystream
import LeanNative.Rewrite.MaxSubarray
import LeanNative.Rewrite.Contract

/-!
# Side-condition tactics for the algorithm rewrites

The engine states the side conditions of a rewrite for the program at hand and runs these tactics
on them. If one fails, the program is left as written. The kernel checks every proof they find.
-/

namespace LeanNative.Rewrite

theorem toNat_index_succ {n : UInt64} {i : Nat} (h : i < n.toNat) : (UInt64.ofNat i + 1).toNat = i + 1 := by
  have := n.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  simp; omega

/-- `n % (i + 1)` on words, for an index `i` below `n`. -/
theorem mod_index_ne {n : UInt64} {i : Nat} (h : i < n.toNat) (hm : n.toNat % (i + 1) ≠ 0) :
    ¬ n % (UInt64.ofNat i + 1) = 0 := by
  intro h0
  apply hm
  have := congrArg UInt64.toNat h0
  rwa [UInt64.toNat_mod, toNat_index_succ h] at this

theorem ofNat_succ (i : Nat) : UInt64.ofNat (i + 1) = UInt64.ofNat i + 1 := by
  rw [← UInt64.toNat_inj]; simp

/-- `f i a = a` whenever `i + 1` does not divide `n`. -/
macro "divisor_skip" : tactic => `(tactic| (
  intro i a hi hm
  have h1 := mod_index_ne hi hm
  have h2 := hm
  simp only [Nat.toUInt64_eq, ofNat_succ, UInt64.add_comm 1, Nat.add_comm 1] at *
  simp [h1, h2, Nat.dvd_iff_mod_eq_zero]
  done))

/-- `f i (f j a) = f j (f i a)`. -/
macro "steps_commute" : tactic => `(tactic| (
  intro i j a
  try dsimp only
  repeat' split
  all_goals first | rfl | ac_rfl | grind))

end LeanNative.Rewrite
