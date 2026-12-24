import LeanNative.Driver.CrcProof

namespace LeanNative.CrcFold
abbrev crcSource := run

/-- Transport the checked kernel result through the equality provided by the frontend. -/
theorem user_crc {f : ByteArray → UInt32} (h : f = crcSource) (b : ByteArray)
    (hn : 256 ≤ b.size) (hm : b.size % 256 = 0) (hb : b.size < 2^63) :
    kernel.denote [.bytes b] = .word .i32 (f b).toBitVec ∧
    kernel.inBounds [.bytes b] = true ∧ kernel.used [.bytes b] = 0 := by
  subst f; exact crcK_correct b hn hm hb

#print axioms user_crc
end LeanNative.CrcFold
