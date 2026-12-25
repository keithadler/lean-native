module

public import X86.Arith.Crypto.Galois

/-! CRC-32C as published (reflected polynomial `0x82F63B78`, bit by bit), and the model's CRC32
instruction is eight bytes of it. Both are linear over XOR, so agreement on single bits is enough. -/

@[expose] public section
namespace Kernels.Crc32c
open X86 X86.Insn

def bitStep (c : Bits 32) : Bits 32 :=
  if c.getLsbD 0 then (c >>> 1) ^^^ 0x82F63B78#32 else c >>> 1

/-- One byte, lowest bit first. -/
def byteStep (c : Bits 32) (b : Byte) : Bits 32 :=
  Nat.repeat bitStep 8 (c ^^^ b.setWidth 32)

def update (c : Bits 32) (bytes : List Byte) : Bits 32 := bytes.foldl byteStep c

/-- The checksum of a string of bytes. -/
def crc32c (bytes : List Byte) : Bits 32 := update 0xFFFFFFFF#32 bytes ^^^ 0xFFFFFFFF#32

/-- The published check value: `"123456789"` gives `0xE3069283`. -/
example : crc32c [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] = 0xE3069283#32 := by
  decide +kernel

/-! ## Linearity -/

theorem xor_swap {n} (a b c d : BitVec n) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ac_rfl

def Linear {n m : Nat} (f : BitVec n → BitVec m) : Prop := ∀ x y, f (x ^^^ y) = f x ^^^ f y

theorem Linear.zero {n m} {f : BitVec n → BitVec m} (l : Linear f) : f 0#n = 0#m := by
  have := l 0#n 0#n
  rwa [BitVec.xor_self, BitVec.xor_self] at this

theorem Linear.comp {n m k} {f : BitVec m → BitVec k} {g : BitVec n → BitVec m} (l : Linear f)
    (l' : Linear g) : Linear fun x => f (g x) := fun x y => by simp only [l' x y, l _ _]

/-- Linear functions that agree on every single bit are equal. -/
theorem Linear.ext {n m} {f g : BitVec n → BitVec m} (lf : Linear f) (lg : Linear g)
    (basis : ∀ i < n, f (BitVec.twoPow n i) = g (BitVec.twoPow n i)) (x) : f x = g x := by
  suffices ∀ k ≤ n, ∀ x : BitVec n, (∀ i, k ≤ i → x.getLsbD i = false) → f x = g x from
    this n (Nat.le_refl _) x fun i le => BitVec.getLsbD_of_ge x i le
  intro k
  induction k with
  | zero =>
    intro _ x none
    obtain rfl : x = 0#n := BitVec.eq_of_getLsbD_eq fun i _ => by simp [none i (Nat.zero_le _)]
    rw [lf.zero, lg.zero]
  | succ k ih =>
    intro le x above
    have ih := ih (by omega)
    by_cases top : x.getLsbD k = true
    · have rest : f (x ^^^ BitVec.twoPow n k) = g (x ^^^ BitVec.twoPow n k) := ih _ fun i ge => by
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
        by_cases same : i = k
        · subst same
          simp [top]; omega
        · rw [above i (by omega)]
          simp; omega
      rw [lf, lg, basis k (by omega)] at rest
      exact (BitVec.xor_left_inj _).1 rest
    · refine ih x fun i ge => ?_
      by_cases same : i = k
      · subst same; simpa using top
      · exact above i (by omega)

theorem linear_zext {n m} : Linear (Bits.zext m : Bits n → Bits m) := fun x y => by
  simp [Bits.zext, BitVec.setWidth_xor]

theorem linear_lane {n w i} : Linear fun x : Bits n => x.lane w i := fun x y => by
  simp [Bits.lane, Bits.slice, Bits.zext, BitVec.setWidth_xor, BitVec.ushiftRight_xor_distrib]

theorem linear_bitStep : Linear bitStep := fun x y => by
  simp only [bitStep, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> simp <;> first | ac_rfl | skip
  rw [xor_swap, BitVec.xor_self, BitVec.xor_zero]

theorem linear_repeat {n} {f : BitVec n → BitVec n} (l : Linear f) (k : Nat) :
    Linear (Nat.repeat f k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact l.comp ih

theorem byteStep_xor (c d : Bits 32) (a b : Byte) :
    byteStep (c ^^^ d) (a ^^^ b) = byteStep c a ^^^ byteStep d b := by
  rw [byteStep, BitVec.setWidth_xor, xor_swap, linear_repeat linear_bitStep]; rfl

theorem update_xor {f g : Nat → Byte} (is : List Nat) (c d : Bits 32) :
    update (c ^^^ d) (is.map fun i => f i ^^^ g i) = update c (is.map f) ^^^ update d (is.map g) := by
  induction is generalizing c d with
  | nil => rfl
  | cons i is ih => simp only [update, List.map_cons, List.foldl_cons, byteStep_xor] at ih ⊢; exact ih ..

theorem linear_timesX {d} (low : Bits d) : Linear (Polynomial.timesX low) := fun x y => by
  simp only [Polynomial.timesX, Bits.msb, Bits.bit, BitVec.getLsbD_xor, BitVec.shiftLeft_xor_distrib]
  by_cases p : x.getLsbD (d - 1) = true <;> by_cases q : y.getLsbD (d - 1) = true <;>
    simp [p, q] <;> first | ac_rfl | skip
  rw [xor_swap, BitVec.xor_self, BitVec.xor_zero]

theorem linear_reduce {n d} (low : Bits d) : Linear (Polynomial.reduce low : Bits n → Bits d) := by
  intro x y
  have one (a b : Bool) : Bits.ofBool d (a ^^ b) = Bits.ofBool d a ^^^ Bits.ofBool d b := by
    cases a <;> cases b <;> simp [Bits.ofBool]
  simp only [Polynomial.reduce, Bits.bit, BitVec.getLsbD_xor, one]
  induction List.range n with
  | nil => simp
  | cons i is ih =>
    rw [List.foldr_cons, ih, linear_timesX low _ _]
    exact xor_swap ..

theorem linear_reverse {n} : Linear (reverseLanes 1 : Bits n → Bits n) := by
  intro x y
  simp only [reverseLanes, Bits.ofLanes, Bits.ofList, fun i => linear_lane (w := 1) (i := i) x y]
  rw [← BitVec.ofNat_xor]
  congr 1
  induction List.range (n / 1) with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    generalize List.foldr _ _ _ = p, List.foldr _ _ _ = q
    generalize Bits.lane _ _ _ = s, Bits.lane _ _ _ = t
    have low (s : Bits 1) (p : Nat) : s.toNat + 2 ^ 1 * p = 2 ^ 1 * p ||| s.toNat := by
      rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt s.isLt]
    simp only [Bits.toNat] at low ⊢
    rw [low, low s, low t, BitVec.toNat_xor]
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_mul]
    by_cases first : 1 ≤ j
    · have above (s : Bits 1) : s.toNat.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by decide) first))
      simp [above, first]
    · simp [first]

/-! ## The instruction -/

/-- The model's CRC32 as a function of the message. -/
def model (x : Bits 96) : Bits 32 :=
  reverseLanes 1 (Polynomial.reduce 0x1EDC6F41#32 (reverseLanes 1 x))

theorem linear_model : Linear model :=
  linear_reverse.comp ((linear_reduce _).comp linear_reverse)

theorem crc32c_eq (c : Bits 32) (w : Bits 64) :
    X86.Insn.crc32c c w = model (Bits.zext 96 c) ^^^ model (Bits.zext 96 w) :=
  linear_model _ _

theorem update_split (c d : Bits 32) (x y : Bits 64) :
    update (c ^^^ d) (Bits.toBytes (x ^^^ y)) = update c x.toBytes ^^^ update d y.toBytes := by
  simp only [Bits.toBytes, ← update_xor]
  exact congrArg _ (List.map_congr_left fun i _ => linear_lane x y)

theorem basis_crc : ∀ i < 32, model (Bits.zext 96 (BitVec.twoPow 32 i)) =
    update (BitVec.twoPow 32 i) (Bits.toBytes 0#64) := by decide +kernel

theorem basis_word : ∀ i < 64, model (Bits.zext 96 (BitVec.twoPow 64 i)) =
    update 0#32 (Bits.toBytes (BitVec.twoPow 64 i)) := by decide +kernel

/-- The model's CRC32 with a 64-bit operand is eight bytes of the published checksum. -/
theorem crc32_word (c : Bits 32) (w : Bits 64) : X86.Insn.crc32c c w = update c w.toBytes := by
  have split := update_split c 0#32 0#64 w
  rw [BitVec.xor_zero, BitVec.zero_xor] at split
  have left := Linear.ext (f := fun c : Bits 32 => model (Bits.zext 96 c))
    (g := fun c => update c (Bits.toBytes 0#64)) (linear_model.comp linear_zext)
    (fun x y => by rw [← update_split, BitVec.xor_self]) basis_crc c
  have right := Linear.ext (f := fun w : Bits 64 => model (Bits.zext 96 w))
    (g := fun w => update 0#32 (Bits.toBytes w)) (linear_model.comp linear_zext)
    (fun x y => by rw [← update_split, BitVec.xor_self]) basis_word w
  rw [crc32c_eq, split]
  exact congr (congrArg _ left) right

end Kernels.Crc32c
