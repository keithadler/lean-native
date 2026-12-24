import LeanNative.Roadmap.Loop.ChaLanes

/-!
# The bytes that a vector store writes
-/

namespace LeanNative.Loop.Cha

open ChaCha (State)

theorem byte_of_digit (v r : Nat) (b : UInt8) (h : v / 256 ^ r % 256 = b.toNat) :
    UInt8.ofNat (v / 256 ^ r % 256) = b := by rw [h, UInt8.ofNat_toNat]

/-- Byte `r` of a word that was just written. -/
theorem getB_writeLE_in (b : ByteArray) (o n v r : Nat) (hs : o + n ≤ b.size) (hr : r < n) :
    getB (writeLE b o n v) (o + r) = UInt8.ofNat (v / 256 ^ r % 256) := by
  refine (byte_of_digit _ _ _ ?_).symm
  rw [← readLE_digit _ o n r hr, readLE_writeLE _ _ _ _ hs]
  rw [show n = r + (n - r) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (by rw [show n - r = (n - r - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left ..)]

theorem getB_writeWords_out (vs : List Nat) (b : ByteArray) (o n p : Nat) (hs : o + vs.length * n ≤ b.size)
    (h : p < o ∨ o + vs.length * n ≤ p) : getB (writeWords b o n vs) p = getB b p := by
  induction vs generalizing b o with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons, Nat.succ_mul] at hs h
    rw [writeWords, ih _ _ (by rw [size_writeLE]; omega) (by omega),
      getB_writeLE_out _ _ _ _ _ (by omega) (by omega)]

theorem getB_writeWords_in (vs : List Nat) (b : ByteArray) (o n i r : Nat) (hs : o + vs.length * n ≤ b.size)
    (hi : i < vs.length) (hr : r < n) :
    getB (writeWords b o n vs) (o + i * n + r) = UInt8.ofNat (vs[i] / 256 ^ r % 256) := by
  induction vs generalizing b o i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons v vs ih =>
    rw [List.length_cons, Nat.succ_mul] at hs
    cases i with
    | zero =>
      rw [writeWords, Nat.zero_mul, Nat.add_zero, getB_writeWords_out _ _ _ _ _ (by rw [size_writeLE]; omega)
        (by omega), getB_writeLE_in _ _ _ _ _ (by omega) hr]
      rfl
    | succ i =>
      rw [writeWords, show o + (i + 1) * n + r = (o + n) + i * n + r by rw [Nat.succ_mul]; omega,
        ih _ _ i (by rw [size_writeLE]; omega) (Nat.lt_of_succ_lt_succ hi)]
      rfl

/-- One byte of the exclusive or of a word of the key stream with a word of the message. -/
theorem xor_byte (x : UInt32) (w r : Nat) (b : UInt8) (hr : r < 4) (hb : w / 256 ^ r % 256 = b.toNat) :
    UInt8.ofNat ((x.toBitVec ^^^ BitVec.ofNat 32 w).toNat / 256 ^ r % 256) =
      b ^^^ (x >>> (8 * r).toUInt32).toUInt8 := by
  apply UInt8.toNat_inj.1
  have e1 : ((8 * r).toUInt32).toNat % 32 = 8 * r := by
    show (8 * r) % 2 ^ 32 % 32 = _; omega
  have e2 : (2 : Nat) ^ (8 * r) = 256 ^ r := by rw [Nat.pow_mul]
  have e3 : w % 2 ^ 32 / 256 ^ r % 256 = w / 256 ^ r % 256 := by
    rw [show (2 : Nat) ^ 32 = 256 ^ r * (256 ^ (3 - r) * 256) by
      rw [← Nat.pow_succ, ← Nat.pow_add, show r + (3 - r).succ = 4 by omega], Nat.mod_mul_right_div_self,
      Nat.mod_mul_left_mod]
  rw [UInt8.toNat_xor, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow, e2, ← hb, ← e3,
    BitVec.toNat_xor, BitVec.toNat_ofNat]
  show (_ % 256) % 2 ^ 8 = _
  rw [Nat.mod_mod, ← e2, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib, show 256 = 2 ^ 8 from rfl, Nat.xor_mod_two_pow, Nat.xor_comm]
  rfl

end LeanNative.Loop.Cha
