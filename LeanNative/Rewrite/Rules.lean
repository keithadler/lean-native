import LeanNative.Rewrite.Divisors
import LeanNative.Rewrite.Subarray
import LeanNative.Rewrite.Buckets
import LeanNative.Rewrite.Search
import LeanNative.Rewrite.Stages
import LeanNative.Rewrite.Packed
import LeanNative.Rewrite.Matmul
import LeanNative.Rewrite.CrcFold
import LeanNative.Rewrite.Trees
/-! Library of proved program equations read by `LeanNative.Driver.RuleEngine`. One import per theorem file. -/

namespace LeanNative.Rules

universe u

/-- A rule with a run-time test keeps the original term for the other case. -/
theorem guarded {α : Type u} {g : Bool} {a b : α} (h : g = true → a = b) : a = if g = true then b else a := by
  split
  · exact h ‹_›
  · rfl

end LeanNative.Rules
