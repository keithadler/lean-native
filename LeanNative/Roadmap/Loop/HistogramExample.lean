import LeanNative.Roadmap.Loop.HistogramProof

/-! # The theorem applied to a function of a user: a second copy of the source text, by `Eq.refl` -/

namespace HistogramUser

def count (a : ByteArray) (b : UInt8) : UInt32 :=
  a.size.fold (fun i h c => if a[i] == b then c + 1 else c) 0

def histogram (a : ByteArray) : Array UInt32 := (Array.range 256).map fun (b : Nat) => count a b.toUInt8

end HistogramUser

namespace LeanNative.Loop.Hist

open LeanNative.Loop.Walsh (slots)

theorem example_user (a : ByteArray) (small : a.size < 2 ^ 63) :
    hist.inBounds [.bytes a] = true ∧ hist.denote [.bytes a] = .buf (slots (HistogramUser.histogram a)) ∧
      hist.used [.bytes a] = 2080 :=
  user_histogram (Eq.refl HistogramUser.histogram) a small

/-- The premise holds, and the answer is not trivial: `7` occurs twice. -/
example : (HistogramUser.histogram ⟨#[7, 0, 7]⟩)[7]? = some 2 := by decide +kernel

#print axioms example_user

end LeanNative.Loop.Hist
