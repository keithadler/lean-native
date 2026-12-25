import LeanNative.Roadmap.Loop.Lower

/-! # The bit count of `lowerPop`: fields of 2, 4 and 8 bits, byte by byte -/

namespace LeanNative.Loop.Pop

/-- `k` bytes `b`. -/
def rep (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 256 * rep b k + b

/-- One bits of a byte, one bits of `k` bytes, and the counts of the bytes packed again. -/
def cnt (l : Nat) : Nat := (List.range 8).countP l.testBit

def total : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => total k (x / 256) + cnt (x % 256)

def pack : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => 256 * pack k (x / 256) + cnt (x % 256)

def s2 (k x : Nat) : Nat := x - (x / 2 &&& rep 0x55 k)
def s3 (k x : Nat) : Nat := (x &&& rep 0x33 k) + (x / 4 &&& rep 0x33 k)
def s4 (k x : Nat) : Nat := x + x / 16 &&& rep 0x0f k

theorem and_split (a c : Nat) {b d : Nat} (hb : b < 256) (hd : d < 256) :
    (256 * a + b) &&& (256 * c + d) = 256 * (a &&& c) + (b &&& d) := by
  have h1 := Nat.and_div_two_pow (a := 256 * a + b) (b := 256 * c + d) (n := 8)
  have h2 := Nat.and_mod_two_pow (a := 256 * a + b) (b := 256 * c + d) (n := 8)
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at h1 h2
  rw [show (256 * a + b) / 256 = a from by omega, show (256 * c + d) / 256 = c from by omega] at h1
  rw [show (256 * a + b) % 256 = b from by omega, show (256 * c + d) % 256 = d from by omega] at h2
  omega

theorem byte2 : ∀ l, l < 256 → ∀ c, c < 2 → (128 * c + l / 2) &&& 0x55 = (l / 2) &&& 0x55 ∧
    (l / 2) &&& 0x55 ≤ l := by decide +kernel

theorem byte3 : ∀ l, l < 256 → ∀ c, c < 4 →
    (64 * c + s2 1 l / 4) &&& 0x33 = (s2 1 l / 4) &&& 0x33 ∧ s2 1 l < 256 := by decide +kernel

theorem byte4 : ∀ l, l < 256 → ∀ c, c < 5 →
    s3 1 (s2 1 l) + (16 * c + s3 1 (s2 1 l) / 16) < 256 ∧
    (s3 1 (s2 1 l) + (16 * c + s3 1 (s2 1 l) / 16)) &&& 0x0f = cnt l ∧
    s3 1 (s2 1 l) % 16 < 5 ∧ cnt l ≤ 8 := by decide +kernel

theorem s2_split (k h : Nat) {l : Nat} (hl : l < 256) :
    s2 (k + 1) (256 * h + l) = 256 * s2 k h + s2 1 l := by
  have h1 := byte2 l hl (h % 2) (by omega)
  have h2 := and_split (h / 2) (rep 0x55 k) (b := 128 * (h % 2) + l / 2) (d := 0x55) (by omega)
    (by omega)
  have h3 : h / 2 &&& rep 0x55 k ≤ h := Nat.le_trans Nat.and_le_left (by omega)
  simp only [s2, rep]
  rw [show (256 * h + l) / 2 = 256 * (h / 2) + (128 * (h % 2) + l / 2) from by omega, h2, h1.1]
  rw [show 256 * 0 + 0x55 = 0x55 from rfl]
  omega

theorem s3_split (k h : Nat) {l : Nat} (hl : l < 256) :
    s3 (k + 1) (256 * h + s2 1 l) = 256 * s3 k h + s3 1 (s2 1 l) := by
  have h1 := byte3 l hl (h % 4) (by omega)
  have h2 := and_split (h / 4) (rep 0x33 k) (b := 64 * (h % 4) + s2 1 l / 4) (d := 0x33) (by omega)
    (by omega)
  have h3 := and_split h (rep 0x33 k) (b := s2 1 l) (d := 0x33) h1.2 (by omega)
  simp only [s3, rep]
  rw [show (256 * h + s2 1 l) / 4 = 256 * (h / 4) + (64 * (h % 4) + s2 1 l / 4) from by omega, h2,
    h3, h1.1, show 256 * 0 + 0x33 = 0x33 from rfl]
  omega

/-- The three stages count the bits of each byte, and nothing overflows. -/
theorem stages (k : Nat) : ∀ x, x < 256 ^ k →
    s4 k (s3 k (s2 k x)) = pack k x ∧ s3 k (s2 k x) % 16 < 5 ∧
    s3 k (s2 k x) + s3 k (s2 k x) / 16 < 256 ^ k := by
  induction k with
  | zero => intro x hx; obtain rfl : x = 0 := by simpa using hx
            decide
  | succ k ih =>
    intro x hx
    obtain ⟨h, l, hl, rfl⟩ : ∃ h l, l < 256 ∧ x = 256 * h + l := ⟨x / 256, x % 256, by omega, by omega⟩
    have hh : h < 256 ^ k := by rw [Nat.pow_succ] at hx; omega
    obtain ⟨i1, i2, i3⟩ := ih h hh
    rw [s2_split k h hl, s3_split k _ hl]
    simp only [pack]
    rw [show (256 * h + l) / 256 = h from by omega, show (256 * h + l) % 256 = l from by omega,
      ← i1]
    generalize s3 k (s2 k h) = y at *
    have b4 := byte4 l hl (y % 16) i2
    generalize s3 1 (s2 1 l) = z at *
    have e : 256 * y + z + (256 * y + z) / 16 = 256 * (y + y / 16) + (z + (16 * (y % 16) + z / 16)) := by
      omega
    refine ⟨?_, by omega, by rw [Nat.pow_succ]; omega⟩
    simp only [s4, rep]
    rw [e, and_split _ _ b4.1 (by omega), b4.2.1]

theorem total_countP (k : Nat) : ∀ x, (List.range (8 * k)).countP x.testBit = total k x := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [show 8 * (k + 1) = 8 + 8 * k from by omega, List.range_add, List.countP_append,
      List.countP_map, total, ← ih (x / 256), Nat.add_comm]
    congr 1
    · refine List.countP_congr fun i _ => ?_
      show x.testBit (8 + i) = true ↔ _
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    · refine List.countP_congr fun i hi => ?_
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
      simp [List.mem_range.mp hi]

theorem ones_eq (x : BitVec 64) : ones x = total 8 x.toNat := by
  rw [← total_countP]; rfl

theorem cnt_le (l : Nat) : cnt l ≤ 8 := by
  have := List.countP_le_length (p := l.testBit) (l := List.range 8)
  simpa [cnt] using this

theorem sum_aux {c0 c1 c2 c3 c4 c5 c6 c7 : Nat} (h0 : c0 ≤ 8) (h1 : c1 ≤ 8) (h2 : c2 ≤ 8) (h3 : c3 ≤ 8)
    (h4 : c4 ≤ 8) (h5 : c5 ≤ 8) (h6 : c6 ≤ 8) (h7 : c7 ≤ 8) :
    (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * 0 + c7) + c6) + c5) + c4) + c3) +
      c2) + c1) + c0) * 0x0101010101010101 % 2 ^ 64 / 2 ^ 56 =
    0 + c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by
  obtain ⟨q, hq⟩ : ∃ q, q = 1 * c1 + 257 * c2 + 65793 * c3 + 16843009 * c4 + 4311810305 * c5 + 1103823438081 * c6 + 282578800148737 * c7 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 282578800148737 * c0 + 282578800148736 * c1 + 282578800148480 * c2 + 282578800082944 * c3 + 282578783305728 * c4 + 282574488338432 * c5 + 281474976710656 * c6 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := ⟨_, rfl⟩
  have hr' : r < 2 ^ 56 := by omega
  have hs' : s ≤ 64 := by omega
  have e : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * 0 + c7) + c6) + c5) + c4) + c3) +
      c2) + c1) + c0) * 0x0101010101010101 = 2 ^ 64 * q + (2 ^ 56 * s + r) := by
    rw [hq, hs, hr]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.zero_mul, ← Nat.mul_assoc]
    omega
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hr', hs]
  clear e hq hr hs hr' hs'
  omega

/-- The product with `0x0101010101010101` sums the bytes in the top byte. -/
theorem sum_bytes (x : Nat) : pack 8 x * 0x0101010101010101 % 2 ^ 64 / 2 ^ 56 = total 8 x := by
  simp only [pack, total]
  have h0 := cnt_le (x % 256)
  have h1 := cnt_le (x / 256 % 256)
  have h2 := cnt_le (x / 256 / 256 % 256)
  have h3 := cnt_le (x / 256 / 256 / 256 % 256)
  have h4 := cnt_le (x / 256 / 256 / 256 / 256 % 256)
  have h5 := cnt_le (x / 256 / 256 / 256 / 256 / 256 % 256)
  have h6 := cnt_le (x / 256 / 256 / 256 / 256 / 256 / 256 % 256)
  have h7 := cnt_le (x / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256)
  generalize cnt (x % 256) = c0 at *
  generalize cnt (x / 256 % 256) = c1 at *
  generalize cnt (x / 256 / 256 % 256) = c2 at *
  generalize cnt (x / 256 / 256 / 256 % 256) = c3 at *
  generalize cnt (x / 256 / 256 / 256 / 256 % 256) = c4 at *
  generalize cnt (x / 256 / 256 / 256 / 256 / 256 % 256) = c5 at *
  generalize cnt (x / 256 / 256 / 256 / 256 / 256 / 256 % 256) = c6 at *
  generalize cnt (x / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256) = c7 at *
  exact sum_aux h0 h1 h2 h3 h4 h5 h6 h7

/-- What the code of `lowerPop` computes. -/
def swar (x : BitVec 64) : BitVec 64 :=
  let a := x - (x >>> 1 &&& 0x5555555555555555#64)
  let b := (a &&& 0x3333333333333333#64) + (a >>> 2 &&& 0x3333333333333333#64)
  ((b + b >>> 4 &&& 0x0f0f0f0f0f0f0f0f#64) * 0x0101010101010101#64) >>> 56

theorem swar_eq (x : BitVec 64) : swar x = BitVec.ofNat 64 (ones x) := by
  obtain ⟨h1, _, h3⟩ := stages 8 x.toNat (x.isLt)
  have e55 : rep 0x55 8 = 0x5555555555555555 := by decide
  have e33 : rep 0x33 8 = 0x3333333333333333 := by decide
  have e0f : rep 0x0f 8 = 0x0f0f0f0f0f0f0f0f := by decide
  have hx := x.isLt
  obtain ⟨a, ea⟩ : ∃ a, a = x - (x >>> 1 &&& 0x5555555555555555#64) := ⟨_, rfl⟩
  have ha : a.toNat = s2 8 x.toNat := by
    have h : x.toNat / 2 &&& 0x5555555555555555 ≤ x.toNat := Nat.le_trans Nat.and_le_left (by omega)
    have h' : (x >>> 1 &&& 0x5555555555555555#64).toNat = x.toNat / 2 &&& 0x5555555555555555 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [ea, BitVec.toNat_sub, h', s2, e55]
    omega
  obtain ⟨b, eb⟩ : ∃ b, b = (a &&& 0x3333333333333333#64) + (a >>> 2 &&& 0x3333333333333333#64) :=
    ⟨_, rfl⟩
  have hb : b.toNat = s3 8 (s2 8 x.toNat) := by
    have h' : (a >>> 2 &&& 0x3333333333333333#64).toNat = a.toNat / 4 &&& 0x3333333333333333 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have h2 : (a &&& 0x3333333333333333#64).toNat = a.toNat &&& 0x3333333333333333 := by
      rw [BitVec.toNat_and]; rfl
    rw [eb, BitVec.toNat_add, h', h2, s3, e33, ← ha]
    have l1 : a.toNat &&& 0x3333333333333333 ≤ 0x3333333333333333 := Nat.and_le_right
    have l2 : a.toNat / 4 &&& 0x3333333333333333 ≤ 0x3333333333333333 := Nat.and_le_right
    omega
  have hc : (b + b >>> 4 &&& 0x0f0f0f0f0f0f0f0f#64).toNat = pack 8 x.toNat := by
    have h' : (b >>> 4).toNat = b.toNat / 16 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [← hb] at h1 h3
    rw [← h1, BitVec.toNat_and, BitVec.toNat_add, h', s4, e0f, Nat.mod_eq_of_lt h3]
    rfl
  have hs : swar x =
      ((b + b >>> 4 &&& 0x0f0f0f0f0f0f0f0f#64) * 0x0101010101010101#64) >>> 56 := by
    rw [eb, ea]; rfl
  apply BitVec.eq_of_toNat_eq
  have h64 : total 8 x.toNat < 2 ^ 64 := by
    rw [← total_countP]
    have := List.countP_le_length (p := x.toNat.testBit) (l := List.range (8 * 8))
    rw [List.length_range] at this
    omega
  rw [hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hc, ones_eq,
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h64), ← sum_bytes]
  rfl

end LeanNative.Loop.Pop
