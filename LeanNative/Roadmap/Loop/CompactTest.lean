/-! # The tests of a filter that `compactK` can run; their meaning is in `CompactPred.lean` -/

namespace LeanNative.Loop.Compact

inductive Pred where
  | dvd (d inv : UInt32)
  | eq (c : UInt32) | ne (c : UInt32) | lt (c : UInt32) | le (c : UInt32) | gt (c : UInt32) | ge (c : UInt32)
  /-- `x &&& m == c` -/
  | mask (m c : UInt32)
  | conj (a b : Pred) | disj (a b : Pred) | neg (a : Pred)
  deriving Repr, DecidableEq, Inhabited

end LeanNative.Loop.Compact
