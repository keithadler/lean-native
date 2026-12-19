import LeanNative.Proofs.Countdown.Ownership

namespace LeanNative.Countdown.Ownership.Tests

private def empty : Store := fun _ => none
private def first : Store := put empty 8 (some ⟨2^63, 0⟩)

-- The first heap counter is released when the predecessor becomes immediate.
example : Own empty 0xffffffffffffffff#64 (2^63-1) (drop first 8) := by
  have h : Own empty 8 ((2^63-1)+1) first :=
    .heap (by unfold liveAddress; decide) (by decide) rfl
  exact release_after_sub h (by decide) (.immediate (n := 2^63-1) (by decide))

private def frame : Store := put empty 8 (some ⟨2^64+2, 0⟩)
private def shared : Store := put frame 8 (some ⟨2^64+2, 1⟩)
private def allocated : Store := put shared 16 (some ⟨2^64+1, 0⟩)

-- The old alias survives. Only the word conversion may wrap.
example : Own frame 16 (2^64+1) (drop allocated 8) := by
  have h : Own frame 8 ((2^64+1)+1) shared :=
    .heap (by unfold liveAddress; decide) (by decide) rfl
  exact release_after_sub h (by decide) (.heap (by unfold liveAddress; decide) (by decide) rfl)

example : drop allocated 8 8 = some ⟨2^64+2, 0⟩ ∧
    drop allocated 8 16 = some ⟨2^64+1, 0⟩ ∧
    BitVec.ofNat 64 (2^64+1) = 1#64 ∧ drop first 8 8 = none := by decide +kernel

example (next : Store) : ¬ Fresh shared 8 (2^64+1) next := by
  have large : 2^63 ≤ (2^64+1 : Nat) := by decide
  have busy : shared 8 ≠ none := by decide
  generalize (2^64+1 : Nat) = n at large ⊢
  generalize (8 : Ptr) = p at busy ⊢
  intro f
  cases f with
  | immediate small => exact Nat.not_lt_of_ge large small
  | heap _ _ free => exact busy free

private def before : Store := put empty 8 (some ⟨2^63+1, 0⟩)
private def afterSub : Store := put before 16 (some ⟨2^63, 0⟩)

theorem unique_heap_step : Own empty 16 (2^63) (drop afterSub 8) := by
  have h : Own empty 8 (2^63+1) before :=
    .heap (by unfold liveAddress; decide) (by decide) rfl
  exact release_after_sub h (by decide) (.heap (by unfold liveAddress; decide) (by decide) rfl)

-- Dropping the predecessor loses the result. A second release of a shared
-- counter takes away the client's remaining reference.
theorem wrong_release :
    drop afterSub 16 16 = none ∧ drop afterSub 8 16 ≠ none ∧
    drop (drop allocated 8) 8 8 = none ∧ drop allocated 8 8 ≠ none := by decide +kernel

end LeanNative.Countdown.Ownership.Tests
