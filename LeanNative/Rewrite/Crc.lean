import LeanNative.Rewrite.Buckets
/-!
# Tables instead of single bits for a cyclic redundancy check

The naive form shifts the remainder one bit at a time. The bit step is linear over exclusive or, so sixteen bytes can be
advanced at once by sixteen table look-ups. The table belongs to the polynomial of the program and is built once.
The equation holds for every polynomial, start value and input.
-/
namespace LeanNative.Rules.Crc

/-- One bit of the naive form. -/
def bit (p c : UInt32) : UInt32 := if c &&& 1 == 1 then (c >>> 1) ^^^ p else c >>> 1

def adv (p : UInt32) : Nat → UInt32 → UInt32
  | 0, c => c
  | n + 1, c => adv p n (bit p c)

theorem xor_left (x y z : UInt32) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← UInt32.xor_assoc, UInt32.xor_comm x, UInt32.xor_assoc]

theorem xor_self_left (x y : UInt32) : x ^^^ (x ^^^ y) = y := by
  rw [← UInt32.xor_assoc, UInt32.xor_self, UInt32.zero_xor]

theorem bit_xor (p x y : UInt32) : bit p (x ^^^ y) = bit p x ^^^ bit p y := by
  have low (z : UInt32) : z &&& 1 = 0 ∨ z &&& 1 = 1 := by
    have h : (z &&& 1).toNat = z.toNat % 2 := by
      rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 1
    rcases Nat.mod_two_eq_zero_or_one z.toNat with e | e
    · left; exact UInt32.toNat_inj.mp (h.trans e)
    · right; exact UInt32.toNat_inj.mp (h.trans e)
  have ha : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
    apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor]
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor, Bool.and_xor_distrib_right]
  have hs : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := UInt32.shiftRight_xor ..
  unfold bit
  rw [ha, hs]
  rcases low x with hx | hx <;> rcases low y with hy | hy <;> rw [hx, hy] <;>
    simp [UInt32.xor_comm, xor_left, xor_self_left]

theorem adv_xor (p : UInt32) (n : Nat) (x y : UInt32) : adv p n (x ^^^ y) = adv p n x ^^^ adv p n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [adv, adv, adv, bit_xor, ih]

theorem adv_add (p : UInt32) (m n : Nat) (x : UInt32) : adv p (m + n) x = adv p n (adv p m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, adv, adv, ih]

/-- Zero bits are shifted out. -/
theorem adv_shift (p : UInt32) (n : Nat) (x y : UInt32) (h : y.toNat = x.toNat * 2 ^ n) : adv p n y = x := by
  induction n generalizing y with
  | zero => exact UInt32.toNat_inj.mp (by rw [Nat.pow_zero, Nat.mul_one] at h; exact h)
  | succ n ih =>
    rw [adv]; apply ih
    have h0 : y &&& 1 = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and]
      refine (Nat.and_two_pow_sub_one_eq_mod y.toNat 1).trans ?_
      rw [h, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    unfold bit
    rw [h0]
    show (y >>> 1).toNat = _
    rw [UInt32.toNat_shiftRight, h, Nat.pow_succ, ← Nat.mul_assoc]
    show _ / 2 = _
    exact Nat.mul_div_cancel _ (by decide)

/-- Eight bits: the low byte goes through the table, the rest is shifted. -/
theorem adv_byte (p c : UInt32) : adv p 8 c = adv p 8 (c &&& 255) ^^^ (c >>> 8) := by
  have e : c = (c &&& (255 : UInt32)) ^^^ ((c >>> (8 : UInt32)) <<< (8 : UInt32)) := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have low : (UInt32.toBitVec 255).getLsbD i = decide (i < 8) := Nat.testBit_two_pow_sub_one 8 i
    by_cases h : i < 8
    · simp [low, h, -UInt32.toBitVec_ofNat]
    · simp [low, h, hi, show 8 + (i - 8) = i by omega, -UInt32.toBitVec_ofNat, -BitVec.getLsbD_eq_getElem]
  have s : adv p 8 ((c >>> 8) <<< 8) = c >>> 8 := by
    apply adv_shift
    have h1 : (c >>> 8).toNat = c.toNat / 256 := by
      rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 8
    have h2 : ((c >>> 8) <<< 8).toNat = (c >>> 8).toNat * 256 % 4294967296 := by
      rw [UInt32.toNat_shiftLeft]; exact congrArg (· % 2 ^ 32) (Nat.shiftLeft_eq _ 8)
    have := c.toNat_lt
    rw [h2, h1]; omega
  conv => lhs; rw [e]
  rw [adv_xor, s]

/-! ## The table -/

def val (p : UInt32) (i : Nat) : UInt32 := adv p (8 * (i / 256 + 1)) (UInt32.ofNat (i % 256))

/-- `val p` for all `i < n`. -/
def Upto (p : UInt32) (n : Nat) : Type := { t : Array UInt32 // t.size = n ∧ ∀ i (h : i < t.size), t[i] = val p i }

/-- Each value is the one 256 places before it, advanced by one more byte. -/
def more {p : UInt32} {n : Nat} (t : Upto p n) : Upto p (n + 1) :=
  have hs := t.2.1
  ⟨t.1.push (if h : n < 256 then adv p 8 (UInt32.ofNat n) else adv p 8 (t.1[n - 256]'(by omega))),
    by rw [Array.size_push, hs], fun i h => by
    rw [Array.getElem_push]
    split
    · exact t.2.2 i _
    · have hi : i = n := by rw [Array.size_push] at h; omega
      subst hi
      split
      · rename_i h; unfold val; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      · rename_i h
        rw [t.2.2]; unfold val
        rw [← adv_add, show (i - 256) % 256 = i % 256 by omega,
          show 8 * ((i - 256) / 256 + 1) + 8 = 8 * (i / 256 + 1) by omega]⟩

def build (p : UInt32) : (n : Nat) → Upto p n
  | 0 => ⟨Array.emptyWithCapacity 4096, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n + 1 => more (build p n)

abbrev Table (p : UInt32) : Type := Upto p 4096

@[noinline] def table (p : UInt32) : Table p := build p 4096

theorem at_toNat (k : Nat) (hk : k < 16) (x : UInt32) :
    (USize.ofNat (256 * k) + (x &&& 255).toUSize).toNat = 256 * k + (x &&& 255).toNat ∧ (x &&& 255).toNat < 256 := by
  have hx : (x &&& 255).toNat < 256 := by
    rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨?_, hx⟩
  rw [USize.toNat_add, UInt32.toNat_toUSize, Buckets.usize_ofNat (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (m := 4096) (by omega)
    (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) System.Platform.le_numBits)))

/-- The low byte of `x`, advanced by `k + 1` bytes. -/
@[inline] def look {p : UInt32} (t : Table p) (k : Nat) (hk : k < 16) (x : UInt32) : UInt32 :=
  t.1.uget (USize.ofNat (256 * k) + (x &&& 255).toUSize) (by have := at_toNat k hk x; have := t.2.1; omega)

theorem look_eq {p : UInt32} (t : Table p) (k : Nat) (hk : k < 16) (x : UInt32) :
    look t k hk x = adv p (8 * (k + 1)) (x &&& 255) := by
  have h := at_toNat k hk x
  refine (t.2.2 _ _).trans ?_
  unfold val
  rw [h.1, show (256 * k + (x &&& 255).toNat) / 256 = k by omega,
    show (256 * k + (x &&& 255).toNat) % 256 = (x &&& 255).toNat by omega, UInt32.ofNat_toNat]

/-! ## The loops -/

/-- One byte of the naive form. -/
def one (p c : UInt32) (b : UInt8) : UInt32 := adv p 8 (c ^^^ b.toUInt32)

theorem adv_one (p : UInt32) (k : Nat) (c : UInt32) (b : UInt8) :
    adv p (8 * k) (one p c b) = adv p (8 * (k + 1)) c ^^^ adv p (8 * (k + 1)) b.toUInt32 := by
  rw [← adv_xor, one, ← adv_add, show 8 + 8 * k = 8 * (k + 1) by omega]

theorem byte_and (b : UInt8) : b.toUInt32 &&& 255 = b.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  refine (Nat.and_two_pow_sub_one_eq_mod b.toUInt32.toNat 8).trans (Nat.mod_eq_of_lt ?_)
  rw [UInt8.toNat_toUInt32]; exact b.toNat_lt

theorem byte_shift (c : UInt32) (b : UInt8) : (c ^^^ b.toUInt32) >>> 8 = c >>> 8 := by
  have h : b.toUInt32 >>> 8 = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, UInt8.toNat_toUInt32]
    show b.toNat >>> 8 = 0
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt b.toNat_lt
  rw [UInt32.shiftRight_xor, h, UInt32.xor_zero]

theorem look_byte {p : UInt32} (t : Table p) (k : Nat) (hk : k < 16) (b : UInt8) :
    look t k hk b.toUInt32 = adv p (8 * (k + 1)) b.toUInt32 := by rw [look_eq, byte_and]

/-- A byte of the remainder and a byte of the input share one look-up. -/
theorem roll {p : UInt32} (t : Table p) (k : Nat) (hk : k < 16) (c : UInt32) (b : UInt8) :
    adv p (8 * (k + 1)) c ^^^ adv p (8 * (k + 1)) b.toUInt32 = look t k hk (c ^^^ b.toUInt32) ^^^ adv p (8 * k) (c >>> 8) := by
  rw [← adv_xor, look_eq, show 8 * (k + 1) = 8 + 8 * k by omega, adv_add, adv_byte, adv_xor, byte_shift, ← adv_add]

theorem roll' {p : UInt32} (t : Table p) (k : Nat) (hk : k < 16) (z c : UInt32) (b : UInt8) :
    z ^^^ adv p (8 * (k + 1)) c ^^^ adv p (8 * (k + 1)) b.toUInt32 =
      z ^^^ look t k hk (c ^^^ b.toUInt32) ^^^ adv p (8 * k) (c >>> 8) := by
  rw [UInt32.xor_assoc, roll t k hk, ← UInt32.xor_assoc]

theorem four (c : UInt32) : c >>> 8 >>> 8 >>> 8 >>> 8 = 0 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight]
  show c.toNat >>> 8 >>> 8 >>> 8 >>> 8 = 0
  have := c.toNat_lt
  simp only [Nat.shiftRight_eq_div_pow]; omega

theorem adv_zero (p : UInt32) (n : Nat) : adv p n 0 = 0 := adv_shift p n 0 0 (by simp)

/-- Sixteen bytes at once. The look-ups that wait for the remainder come last. -/
@[inline] def sixteen {p : UInt32} (t : Table p) (c : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) : UInt32 :=
  (look t 11 (by decide) b4.toUInt32 ^^^ look t 10 (by decide) b5.toUInt32 ^^^ look t 9 (by decide) b6.toUInt32 ^^^ look t 8 (by decide) b7.toUInt32 ^^^
    look t 7 (by decide) b8.toUInt32 ^^^ look t 6 (by decide) b9.toUInt32 ^^^ look t 5 (by decide) b10.toUInt32 ^^^ look t 4 (by decide) b11.toUInt32 ^^^
    look t 3 (by decide) b12.toUInt32 ^^^ look t 2 (by decide) b13.toUInt32 ^^^ look t 1 (by decide) b14.toUInt32 ^^^ look t 0 (by decide) b15.toUInt32) ^^^
  (look t 15 (by decide) (c ^^^ b0.toUInt32) ^^^ look t 14 (by decide) (c >>> 8 ^^^ b1.toUInt32) ^^^ look t 13 (by decide) (c >>> 8 >>> 8 ^^^ b2.toUInt32) ^^^ look t 12 (by decide) (c >>> 8 >>> 8 >>> 8 ^^^ b3.toUInt32))

theorem sixteen_eq {p : UInt32} (t : Table p) (c : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) :
    sixteen t c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
      one p (one p (one p (one p (one p (one p (one p (one p (one p (one p (one p (one p (one p (one p (one p (one p c b0) b1) b2) b3) b4) b5) b6) b7) b8) b9) b10) b11) b12) b13) b14) b15 := by
  have e (x : UInt32) : x = adv p (8 * 0) x := rfl
  unfold sixteen
  rw [UInt32.xor_comm]; simp only [← UInt32.xor_assoc]
  conv => rhs; rw [e (one p _ _)]
  rw [adv_one p 0, adv_one p 1, adv_one p 2, adv_one p 3, adv_one p 4, adv_one p 5, adv_one p 6, adv_one p 7, adv_one p 8, adv_one p 9, adv_one p 10, adv_one p 11, adv_one p 12, adv_one p 13, adv_one p 14, adv_one p 15]
  rw [look_byte t 0, look_byte t 1, look_byte t 2, look_byte t 3, look_byte t 4, look_byte t 5, look_byte t 6, look_byte t 7, look_byte t 8, look_byte t 9, look_byte t 10, look_byte t 11]
  rw [roll t 15 (by decide)]
  rw [roll' t 14 (by decide), roll' t 13 (by decide), roll' t 12 (by decide), four, adv_zero, UInt32.xor_zero]

theorem get {a : ByteArray} {n i : USize} (hn : n.toNat = a.size) (h : i ≤ n ∧ 16 ≤ n - i) (j : Nat) (hj : j < 16) :
    a.uget (i + USize.ofNat j) (Buckets.idx16_lt hn h j hj)
      = a[i.toNat + j]'(by have := (Buckets.idx16 h j (by omega)).2; omega) := by
  show a[(i + USize.ofNat j).toNat]'_ = _
  congr 1; exact (Buckets.idx16 h j (by omega)).1

/-- The naive form on the first `n` bytes. -/
def upto (p : UInt32) (a : ByteArray) (c : UInt32) : (n : Nat) → n ≤ a.size → UInt32
  | 0, _ => c
  | n + 1, h => one p (upto p a c n (by omega)) (a[n]'h)

theorem fold_upto (p : UInt32) (a : ByteArray) (c : UInt32) (n : Nat) (h : n ≤ a.size) :
    n.fold (fun i hi c => one p c (a[i]'(by omega))) c = upto p a c n h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.fold_succ, ih (by omega)]; rfl

def tail {p : UInt32} (t : Table p) (a : ByteArray) (n : USize) (hn : n.toNat = a.size) (i : USize) (c : UInt32) : UInt32 :=
  if h : i < n then
    let x := c ^^^ (a.uget i (by have := USize.lt_iff_toNat_lt.mp h; omega)).toUInt32
    tail t a n hn (i + 1) (look t 0 (by decide) x ^^^ (x >>> 8))
  else c
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [Buckets.succ_toNat h]; omega

def loop {p : UInt32} (t : Table p) (a : ByteArray) (n : USize) (hn : n.toNat = a.size) (i : USize) (c : UInt32) : UInt32 :=
  if h : i ≤ n ∧ 16 ≤ n - i then
    loop t a n hn (i + USize.ofNat 16) (sixteen t c
      (a.uget (i + USize.ofNat 0) (Buckets.idx16_lt hn h 0 (by decide)))
      (a.uget (i + USize.ofNat 1) (Buckets.idx16_lt hn h 1 (by decide)))
      (a.uget (i + USize.ofNat 2) (Buckets.idx16_lt hn h 2 (by decide)))
      (a.uget (i + USize.ofNat 3) (Buckets.idx16_lt hn h 3 (by decide)))
      (a.uget (i + USize.ofNat 4) (Buckets.idx16_lt hn h 4 (by decide)))
      (a.uget (i + USize.ofNat 5) (Buckets.idx16_lt hn h 5 (by decide)))
      (a.uget (i + USize.ofNat 6) (Buckets.idx16_lt hn h 6 (by decide)))
      (a.uget (i + USize.ofNat 7) (Buckets.idx16_lt hn h 7 (by decide)))
      (a.uget (i + USize.ofNat 8) (Buckets.idx16_lt hn h 8 (by decide)))
      (a.uget (i + USize.ofNat 9) (Buckets.idx16_lt hn h 9 (by decide)))
      (a.uget (i + USize.ofNat 10) (Buckets.idx16_lt hn h 10 (by decide)))
      (a.uget (i + USize.ofNat 11) (Buckets.idx16_lt hn h 11 (by decide)))
      (a.uget (i + USize.ofNat 12) (Buckets.idx16_lt hn h 12 (by decide)))
      (a.uget (i + USize.ofNat 13) (Buckets.idx16_lt hn h 13 (by decide)))
      (a.uget (i + USize.ofNat 14) (Buckets.idx16_lt hn h 14 (by decide)))
      (a.uget (i + USize.ofNat 15) (Buckets.idx16_lt hn h 15 (by decide))))
  else tail t a n hn i c
termination_by n.toNat - i.toNat
decreasing_by all_goals (have := Buckets.idx16 h 16 (Nat.le_refl _); omega)

theorem tail_eq {p : UInt32} (t : Table p) (a : ByteArray) (n : USize) (hn : n.toNat = a.size) (c₀ : UInt32) (i : USize)
    (c : UInt32) (hle : i.toNat ≤ a.size) (inv : c = upto p a c₀ i.toNat hle) :
    tail t a n hn i c = upto p a c₀ a.size (Nat.le_refl _) := by
  fun_induction tail t a n hn i c with
  | case1 i c h x ih =>
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := Buckets.succ_toNat h
    refine ih (by omega) ?_
    have : look t 0 (by decide) x ^^^ (x >>> 8) = one p c (a[i.toNat]'(by omega)) := by
      rw [look_eq, one]; exact (adv_byte p _).symm
    rw [this, inv]
    have g (m : Nat) (hm : m ≤ a.size) (hq : m = i.toNat + 1) :
        one p (upto p a c₀ i.toNat hle) (a[i.toNat]'(by omega)) = upto p a c₀ m hm := by subst hq; rfl
    exact g _ _ e
  | case2 i c h =>
    have h' : ¬ i.toNat < n.toNat := fun c => h (USize.lt_iff_toNat_lt.mpr c)
    have g (m : Nat) (hm : m ≤ a.size) (hq : m = a.size) : upto p a c₀ m hm = upto p a c₀ a.size (Nat.le_refl _) := by
      subst hq; rfl
    rw [inv]; exact g _ _ (by omega)

theorem loop_eq {p : UInt32} (t : Table p) (a : ByteArray) (n : USize) (hn : n.toNat = a.size) (c₀ : UInt32) (m : Nat)
    (i : USize) (c : UInt32) (hm : n.toNat - i.toNat ≤ m) (hle : i.toNat ≤ a.size) (inv : c = upto p a c₀ i.toNat hle) :
    loop t a n hn i c = upto p a c₀ a.size (Nat.le_refl _) := by
  induction m generalizing i c with
  | zero =>
    unfold loop
    rw [dite_eq_right (fun h => by have := Buckets.idx16 h 16 (Nat.le_refl _); omega)]
    exact tail_eq t a n hn c₀ i c hle inv
  | succ m ih =>
    unfold loop
    split
    · rename_i h
      have hb := (Buckets.idx16 h 16 (Nat.le_refl _)).2
      have e := (Buckets.idx16 h 16 (Nat.le_refl _)).1
      refine ih _ _ (by omega) (by omega) ?_
      rw [sixteen_eq, get hn h 0 (by decide), get hn h 1 (by decide), get hn h 2 (by decide), get hn h 3 (by decide), get hn h 4 (by decide), get hn h 5 (by decide), get hn h 6 (by decide), get hn h 7 (by decide), get hn h 8 (by decide), get hn h 9 (by decide), get hn h 10 (by decide), get hn h 11 (by decide), get hn h 12 (by decide), get hn h 13 (by decide), get hn h 14 (by decide), get hn h 15 (by decide), inv]
      have g (m : Nat) (hm : m ≤ a.size) (hq : m = i.toNat + 16) :
          upto p a c₀ (i.toNat + 16) (by omega) = upto p a c₀ m hm := by subst hq; rfl
      exact g _ _ e
    · exact tail_eq t a n hn c₀ i c hle inv

end LeanNative.Rules.Crc
