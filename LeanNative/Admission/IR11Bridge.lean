import LeanNative.Admission.Contract
import LeanNative.Roadmap.IR11MaxSegmentSum

namespace LeanNative.Admission
open IR11MaxSegmentSum

/-- The right scan needs only two of the four fields used for arbitrary joins. -/
private theorem segmentMaxima_eq (xs : List Int) :
    segmentMaxima xs = ((mssSummarize xs).maxPref, (mssSummarize xs).best) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := (mssSummarize xs).bounds
    unfold segmentMaxima at *
    rw [List.foldr_cons, ih, mss_cons]
    simp only [mssJoin, mssElem]
    apply Prod.ext <;> dsimp <;> omega

theorem maxSegmentSumClient_eq_ir11_summarize (xs : List Int) :
    maxSegmentSumClient xs = (mssSummarize xs).best.toNat.toUInt64 := by
  unfold maxSegmentSumClient
  rw [segmentMaxima_eq]

theorem maxSegmentSumClient_eq_ir11_ref (xs : List Int) :
    maxSegmentSumClient xs = (mssExhaustiveRef xs).toNat.toUInt64 := by
  rw [maxSegmentSumClient_eq_ir11_summarize, mss_best_eq_ref]

theorem maxSegmentSumClient_eq_ir11_join (xs ys : List Int) :
    maxSegmentSumClient (xs ++ ys) =
      (mssJoin (mssSummarize xs) (mssSummarize ys)).best.toNat.toUInt64 := by
  rw [maxSegmentSumClient_eq_ir11_summarize, mssSummarize, mssMonoid.summarize_append]
  rfl

private theorem best_bound (xs : List Int) (h : ∀ x ∈ xs, x.natAbs < 2^32) :
    (mssSummarize xs).best ≤ (xs.length : Int) * (2^32 - 1) := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have hb := ih h.2
    have := (mssSummarize xs).bounds
    rw [mss_cons, List.length_cons]
    simp only [mssJoin, mssElem]
    omega

/-- On the dispatch domain the UInt64 answer is exact, not just congruent. -/
theorem maxSegmentSumClient_exact (xs : List Int) (h : Guard.ints.satisfied (.ints xs) = true) :
    ((maxSegmentSumClient xs).toNat : Int) = mssExhaustiveRef xs := by
  simp [Guard.satisfied] at h
  have hb := best_bound xs h.2
  have := (mssSummarize xs).bounds
  rw [maxSegmentSumClient_eq_ir11_summarize, ← mss_best_eq_ref]
  rw [UInt64.toNat_ofNat_of_lt']
  · omega
  · unfold UInt64.size
    omega

end LeanNative.Admission
