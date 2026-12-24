import LeanNative.Roadmap.Loop.Wrap
import LeanNative.Roadmap.Loop.WrapDesc
import LeanNative.Roadmap.Loop.CompactK

/-! # The wrapper around `compactK` -/

namespace LeanNative.Loop.Compact

open LeanNative.Loop

/-- The wrapper for a function `ByteArray → Array UInt32` that keeps some of the numbers. -/
def compactDesc (kernel name old : String) (owned : Bool) : Desc where
  name := name
  old := old
  kernel := kernel
  params := [.bytes owned]
  guard := .cmp .ult (.var (w := .i64) 0) (.lit (BitVec.ofNat 64 (2 ^ 60)))
  ret := .upto (.bin .mul (.lit (BitVec.ofNat 64 8)) (.bin .udiv (.var 0) (.lit (BitVec.ofNat 64 4))))

end LeanNative.Loop.Compact
