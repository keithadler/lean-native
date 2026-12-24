import LeanNative.Rewrite.Crc
/-!
# Folding with exclusive or

A block of words far from the end can be moved towards the end without changing the remainder: if a multiple of the
polynomial has few terms, a word is replaced by copies of itself at the distances of these terms. Squaring keeps such a
multiple, so the same distances work for bytes and for words. No multiplication is needed, only exclusive or of whole words,
which clang turns into vector code.

Nothing is assumed about the polynomial: `good` tests once whether the distances belong to it.
-/
namespace LeanNative.Rules.Crc.Fold

/-! ## The bit step on 64-bit words -/

def bit (p c : UInt64) : UInt64 := if c &&& 1 == 1 then (c >>> 1) ^^^ p else c >>> 1

def adv (p : UInt64) : Nat → UInt64 → UInt64
  | 0, c => c
  | n + 1, c => adv p n (bit p c)

theorem xor_left (x y z : UInt64) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← UInt64.xor_assoc, UInt64.xor_comm x, UInt64.xor_assoc]

theorem xor_self_left (x y : UInt64) : x ^^^ (x ^^^ y) = y := by
  rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

theorem swap4 (a b c d : UInt64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [UInt64.xor_assoc, UInt64.xor_assoc, xor_left b]

theorem low (z : UInt64) : z &&& 1 = 0 ∨ z &&& 1 = 1 := by
  have h : (z &&& 1).toNat = z.toNat % 2 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 1
  rcases Nat.mod_two_eq_zero_or_one z.toNat with e | e
  · left; exact UInt64.toNat_inj.mp (h.trans e)
  · right; exact UInt64.toNat_inj.mp (h.trans e)

theorem bit_xor (p x y : UInt64) : bit p (x ^^^ y) = bit p x ^^^ bit p y := by
  have ha : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
    apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor]
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor, Bool.and_xor_distrib_right]
  have hs : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := UInt64.shiftRight_xor ..
  unfold bit
  rw [ha, hs]
  rcases low x with hx | hx <;> rcases low y with hy | hy <;> rw [hx, hy] <;>
    simp [UInt64.xor_comm, xor_left, xor_self_left]

theorem adv_xor (p : UInt64) (n : Nat) (x y : UInt64) : adv p n (x ^^^ y) = adv p n x ^^^ adv p n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [adv, adv, adv, bit_xor, ih]

theorem adv_add (p : UInt64) (m n : Nat) (x : UInt64) : adv p (m + n) x = adv p n (adv p m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, adv, adv, ih]

theorem adv_comm (p : UInt64) (m n : Nat) (x : UInt64) : adv p m (adv p n x) = adv p n (adv p m x) := by
  rw [← adv_add, ← adv_add, Nat.add_comm]

theorem adv_shift (p : UInt64) (n : Nat) (x y : UInt64) (h : y.toNat = x.toNat * 2 ^ n) : adv p n y = x := by
  induction n generalizing y with
  | zero => exact UInt64.toNat_inj.mp (by rw [Nat.pow_zero, Nat.mul_one] at h; exact h)
  | succ n ih =>
    rw [adv]; apply ih
    have h0 : y &&& 1 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and]
      refine (Nat.and_two_pow_sub_one_eq_mod y.toNat 1).trans ?_
      rw [h, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    unfold bit
    rw [h0]
    show (y >>> 1).toNat = _
    rw [UInt64.toNat_shiftRight, h, Nat.pow_succ, ← Nat.mul_assoc]
    show _ / 2 = _
    exact Nat.mul_div_cancel _ (by decide)

theorem adv_zero (p : UInt64) (n : Nat) : adv p n 0 = 0 := adv_shift p n 0 0 (by simp)

/-- The 32-bit step is the 64-bit step. -/
theorem adv_wide (p : UInt32) (n : Nat) (c : UInt32) : (Crc.adv p n c).toUInt64 = adv p.toUInt64 n c.toUInt64 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [adv, Crc.adv, ih]
    congr 1
    have h : c.toUInt64 &&& 1 = (c &&& 1).toUInt64 := by rw [UInt32.toUInt64_and]; rfl
    have s : c.toUInt64 >>> 1 = (c >>> 1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight]; rfl
    unfold bit Crc.bit
    rw [h, s]
    have e : ((c &&& 1).toUInt64 == 1) = (c &&& 1 == 1) := by
      have : (c &&& 1).toNat = c.toNat % 2 := by
        rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod c.toNat 1
      rcases Nat.mod_two_eq_zero_or_one c.toNat with e | e
      · rw [show c &&& 1 = 0 from UInt32.toNat_inj.mp (this.trans e)]; rfl
      · rw [show c &&& 1 = 1 from UInt32.toNat_inj.mp (this.trans e)]; rfl
    rw [e]
    split
    · rw [UInt32.toUInt64_xor]
    · rfl

/-! ## Sums over the distances -/

def acc (E : List Nat) (m : UInt64) (f : Nat → UInt64) : UInt64 := E.foldl (fun r e => r ^^^ f e) m

theorem acc_cons (e : Nat) (E : List Nat) (m : UInt64) (f : Nat → UInt64) : acc (e :: E) m f = acc E (m ^^^ f e) f := rfl

theorem acc_xor (E : List Nat) (m m' : UInt64) (f g : Nat → UInt64) :
    acc E (m ^^^ m') (fun e => f e ^^^ g e) = acc E m f ^^^ acc E m' g := by
  induction E generalizing m m' with
  | nil => rfl
  | cons e E ih => rw [acc_cons, acc_cons, acc_cons, swap4, ih]

theorem acc_congr (E : List Nat) (m : UInt64) (f g : Nat → UInt64) (h : ∀ e ∈ E, f e = g e) : acc E m f = acc E m g := by
  induction E generalizing m with
  | nil => rfl
  | cons e E ih =>
    rw [acc_cons, acc_cons, h e List.mem_cons_self, ih _ fun e he => h e (List.mem_cons_of_mem _ he)]

theorem acc_zero (E : List Nat) (m : UInt64) (f : Nat → UInt64) (h : ∀ e ∈ E, f e = 0) : acc E m f = m := by
  induction E generalizing m with
  | nil => rfl
  | cons e E ih =>
    rw [acc_cons, h e List.mem_cons_self, UInt64.xor_zero, ih _ fun e he => h e (List.mem_cons_of_mem _ he)]

theorem acc_start (E : List Nat) (m : UInt64) (f : Nat → UInt64) : acc E m f = m ^^^ acc E 0 f := by
  have h := acc_xor E m 0 (fun _ => 0) f
  rw [acc_zero E m _ fun _ _ => rfl, UInt64.xor_zero] at h
  rw [← h]; exact acc_congr _ _ _ _ fun _ _ => UInt64.zero_xor.symm

theorem acc_map (φ : UInt64 → UInt64) (hφ : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y) (E : List Nat) (m : UInt64)
    (f : Nat → UInt64) : φ (acc E m f) = acc E (φ m) (fun e => φ (f e)) := by
  induction E generalizing m with
  | nil => rfl
  | cons e E ih => rw [acc_cons, acc_cons, ih, hφ]

/-! ## The remainder of a sequence of words -/

/-- `n` words further. -/
def P (p : UInt64) (n : Nat) (x : UInt64) : UInt64 := adv p (64 * n) x

theorem P_add (p : UInt64) (m n : Nat) (x : UInt64) : P p (m + n) x = P p n (P p m x) := by
  unfold P; rw [Nat.mul_add, adv_add]

def R (p : UInt64) (f : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => adv p 64 (R p f n ^^^ f n)

theorem R_xor (p : UInt64) (f g : Nat → UInt64) (n : Nat) : R p (fun q => f q ^^^ g q) n = R p f n ^^^ R p g n := by
  induction n with
  | zero => exact UInt64.xor_self.symm
  | succ n ih => rw [R, R, R, ih, swap4, adv_xor]

theorem R_congr (p : UInt64) (f g : Nat → UInt64) (n : Nat) (h : ∀ q, q < n → f q = g q) : R p f n = R p g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R, R, ih fun q hq => h q (by omega), h n (by omega)]

theorem R_acc (p : UInt64) (E : List Nat) (m : Nat → UInt64) (f : Nat → Nat → UInt64) (n : Nat) :
    R p (fun q => acc E (m q) (fun e => f e q)) n = acc E (R p m n) (fun e => R p (f e) n) := by
  induction E generalizing m with
  | nil => rfl
  | cons e E ih =>
    rw [acc_cons, ← R_xor, ← ih]; rfl

def pt (t : Nat) (w : UInt64) (q : Nat) : UInt64 := if q = t then w else 0

theorem R_zero (p : UInt64) (f : Nat → UInt64) (n : Nat) (h : ∀ q, q < n → f q = 0) : R p f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R, ih fun q hq => h q (by omega), h n (by omega), UInt64.xor_zero, adv_zero]

theorem R_pt (p : UInt64) (t : Nat) (w : UInt64) (k : Nat) : R p (pt t w) (t + 1 + k) = P p (k + 1) w := by
  induction k with
  | zero =>
    rw [Nat.add_zero, R, R_zero p _ t fun q hq => by unfold pt; rw [ite_eq_right (by omega)]]
    unfold pt P; rw [ite_eq_left rfl, UInt64.zero_xor]
  | succ k ih =>
    rw [← Nat.add_assoc, R, ih, show pt t w (t + 1 + k) = 0 by unfold pt; rw [ite_eq_right (by omega)], UInt64.xor_zero,
      P_add p (k + 1) 1]
    rfl

/-- Skipping leading zeros. -/
theorem R_skip (p : UInt64) (f : Nat → UInt64) (s n : Nat) (h : ∀ q, q < s → f q = 0) :
    R p f (s + n) = R p (fun j => f (s + j)) n := by
  induction n with
  | zero => exact R_zero p f s h
  | succ n ih => rw [← Nat.add_assoc, R, ih, R]

/-! ## Moving words -/

/-- The sequence after the words before `s` have been moved. -/
def X (E : List Nat) (M : Nat → UInt64) : Nat → Nat → UInt64
  | 0 => M
  | s + 1 => fun q => acc E (X E M s q ^^^ pt s (X E M s s) q) (fun e => pt (s + e) (X E M s s) q)

/-- The value of word `q` when it is moved. -/
def V (E : List Nat) (M : Nat → UInt64) (q : Nat) : UInt64 := X E M q q

theorem X_below (E : List Nat) (hE : ∀ e ∈ E, 0 < e) (M : Nat → UInt64) (s q : Nat) (h : q < s) : X E M s q = 0 := by
  induction s with
  | zero => omega
  | succ s ih =>
    unfold X
    rw [acc_zero _ _ _ fun e he => by have := hE e he; unfold pt; rw [ite_eq_right (by omega)]]
    unfold pt
    split
    · rename_i h; subst h; exact UInt64.xor_self
    · rw [ih (by omega), UInt64.xor_zero]

theorem X_above (E : List Nat) (hE : ∀ e ∈ E, 0 < e) (M : Nat → UInt64) (s q : Nat) (h : s ≤ q) :
    X E M s q = acc E (M q) (fun e => cond (Nat.ble e q && Nat.blt q (s + e)) (V E M (q - e)) 0) := by
  induction s with
  | zero =>
    refine (acc_zero _ _ _ fun e he => ?_).symm
    have : (Nat.ble e q && Nat.blt q (0 + e)) = false := by
      rw [Bool.and_eq_false_iff]; simp only [Nat.blt, Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    rw [this]; rfl
  | succ s ih =>
    unfold X
    rw [show pt s (X E M s s) q = 0 by unfold pt; rw [ite_eq_right (by omega)], ih (by omega), UInt64.xor_zero, acc_start, ← acc_xor,
      UInt64.xor_zero]
    refine acc_congr _ _ _ _ fun e he => ?_
    have := hE e he
    unfold pt
    have key (u v : Bool) (hu : (u = true) ↔ (e ≤ q ∧ q < s + e)) (hv : (v = true) ↔ (e ≤ q ∧ q < s + 1 + e)) :
        cond u (V E M (q - e)) 0 ^^^ (if q = s + e then X E M s s else 0) = cond v (V E M (q - e)) 0 := by
      by_cases h1 : q = s + e
      · have hu' : u = false := by rw [Bool.eq_false_iff]; intro c; have := hu.mp c; omega
        have hv' : v = true := hv.mpr (by omega)
        rw [ite_eq_left h1, hu', hv', h1, Nat.add_sub_cancel]; exact UInt64.zero_xor
      · have : u = v := by
          rw [Bool.eq_iff_iff, hu, hv]; omega
        rw [ite_eq_right h1, this]; exact UInt64.xor_zero
    refine key _ _ ?_ ?_ <;>
      · rw [Bool.and_eq_true]; simp only [Nat.blt, Nat.ble_eq]; omega

/-- The distances `E` belong to the polynomial. -/
def Valid (p : UInt64) (E : List Nat) (L : Nat) : Prop := ∀ w, acc E (P p L w) (fun e => P p (L - e) w) = 0

theorem X_same (p : UInt64) (E : List Nat) (L : Nat) (hE : ∀ e ∈ E, 0 < e ∧ e ≤ L) (hv : Valid p E L)
    (M : Nat → UInt64) (s n : Nat) (h : s + L ≤ n) : R p (X E M s) n = R p M n := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold X
    rw [R_acc p E (fun q => X E M s q ^^^ pt s (X E M s s) q) (fun e => pt (s + e) (X E M s s)), R_xor, ih (by omega)]
    generalize X E M s s = w
    obtain ⟨m, rfl⟩ : ∃ m, n = s + 1 + (L + m) := ⟨n - s - 1 - L, by omega⟩
    have e1 : R p (pt s w) (s + 1 + (L + m)) = P p (m + 1) (P p L w) := by
      rw [R_pt, ← P_add]; congr 1
    have e2 : ∀ e ∈ E, R p (pt (s + e) w) (s + 1 + (L + m)) = 0 ^^^ P p (m + 1) (P p (L - e) w) := by
      intro e he
      have := hE e he
      rw [show s + 1 + (L + m) = s + e + 1 + (L - e + m) by omega, R_pt, ← P_add, UInt64.zero_xor]; congr 1
    rw [acc_congr _ _ _ _ e2, e1, acc_xor, acc_zero _ _ _ fun _ _ => rfl,
      ← acc_map (P p (m + 1)) (fun x y => adv_xor _ _ _ _), hv]
    unfold P; rw [adv_zero, UInt64.xor_zero]

/-! ## Testing the distances -/

/-- One word decides: every other word is a sum of shifted copies of it. -/
def test (p : UInt64) (E : List Nat) (L : Nat) : Bool :=
  acc E (P p L 0x8000000000000000) (fun e => P p (L - e) 0x8000000000000000) == 0

theorem test_valid (p : UInt64) (E : List Nat) (L : Nat) (h : test p E L = true) : Valid p E L := by
  have hg : acc E (P p L 0x8000000000000000) (fun e => P p (L - e) 0x8000000000000000) = 0 := eq_of_beq h
  have hadd (x y : UInt64) (hx : acc E (P p L x) (fun e => P p (L - e) x) = 0)
      (hy : acc E (P p L y) (fun e => P p (L - e) y) = 0) :
      acc E (P p L (x ^^^ y)) (fun e => P p (L - e) (x ^^^ y)) = 0 := by
    have l (n : Nat) : P p n (x ^^^ y) = P p n x ^^^ P p n y := adv_xor _ _ _ _
    simp only [l]
    rw [acc_xor, hx, hy]; rfl
  have hbit (i : Nat) (hi : i < 64) :
      acc E (P p L (UInt64.ofNat (2 ^ i))) (fun e => P p (L - e) (UInt64.ofNat (2 ^ i))) = 0 := by
    have e : UInt64.ofNat (2 ^ i) = adv p (63 - i) 0x8000000000000000 := by
      symm; apply adv_shift
      have : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hi
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this, ← Nat.pow_add, show i + (63 - i) = 63 by omega]; rfl
    rw [e]
    have c (n : Nat) : P p n (adv p (63 - i) 0x8000000000000000) = adv p (63 - i) (P p n 0x8000000000000000) := adv_comm ..
    simp only [c]
    rw [← acc_map (adv p (63 - i)) (fun x y => adv_xor _ _ _ _), hg, adv_zero]
  have all (n : Nat) (hn : n ≤ 64) (w : UInt64) (hw : w.toNat < 2 ^ n) :
      acc E (P p L w) (fun e => P p (L - e) w) = 0 := by
    induction n generalizing w with
    | zero =>
      have : w = 0 := UInt64.toNat_inj.mp (by simpa using hw)
      subst this
      have z (n : Nat) : P p n 0 = 0 := adv_zero _ _
      simp only [z]; exact acc_zero _ _ _ fun _ _ => rfl
    | succ n ih =>
      by_cases hs : w.toNat < 2 ^ n
      · exact ih (by omega) w hs
      · have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        have hb : (UInt64.ofNat (2 ^ n)).toNat = 2 ^ n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp]
        have e : w = (w ^^^ UInt64.ofNat (2 ^ n)) ^^^ UInt64.ofNat (2 ^ n) := by
          rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
        rw [e]
        refine hadd _ _ (ih (by omega) _ ?_) (hbit n (by omega))
        rw [UInt64.toNat_xor, hb]
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hin : n = i
        · subst hin
          have : w.toNat.testBit n = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : w.toNat / 2 ^ n = 1 := by
              apply Nat.div_eq_of_lt_le <;> rw [Nat.pow_succ] at hw <;> omega
            rw [this]; rfl
          rw [this]; simp
        · have : w.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [this]; simp [hin]
  exact fun w => all 64 (Nat.le_refl _) w w.toNat_lt

/-! ## Words of the input -/

/-- Eight bytes, the first one lowest. -/
@[inline] def join (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) |||
    (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

/-- `k` bytes from `i` on lie inside the input. -/
def Fits (a : ByteArray) (i : USize) (k : Nat) : Prop := i.toNat + k ≤ a.size ∧ a.size < USize.size

theorem inside {a : ByteArray} {i : USize} {k : Nat} (h : Fits a i k) (j : Nat) (hj : j ≤ k) (hk : k ≤ 4096) :
    (i + USize.ofNat j).toNat = i.toNat + j := by
  have := h.1; have := h.2
  rw [USize.toNat_add, Buckets.usize_ofNat (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) h.2)

theorem idx {a : ByteArray} {i : USize} (h : Fits a i 8) (j : Nat) (hj : j < 8) : (i + USize.ofNat j).toNat < a.size := by
  rw [inside h j (by omega) (by decide)]; have := h.1; omega

theorem room {a : ByteArray} {i : USize} (h : Fits a i 896) (j : Nat) (hj : j < 112) : Fits a (i + USize.ofNat (8 * j)) 8 := by
  refine ⟨?_, h.2⟩
  rw [inside h (8 * j) (by omega) (by decide)]; have := h.1; omega

/-- The test always succeeds. It keeps the compiler from placing this function in another object file than the loop. -/
@[noinline] def word (a : ByteArray) (i : USize) (h : Fits a i 8) : UInt64 :=
  if i &&& 1 < 2 then
    join (a.uget (i + USize.ofNat 0) (idx h 0 (by decide))) (a.uget (i + USize.ofNat 1) (idx h 1 (by decide)))
      (a.uget (i + USize.ofNat 2) (idx h 2 (by decide))) (a.uget (i + USize.ofNat 3) (idx h 3 (by decide)))
      (a.uget (i + USize.ofNat 4) (idx h 4 (by decide))) (a.uget (i + USize.ofNat 5) (idx h 5 (by decide)))
      (a.uget (i + USize.ofNat 6) (idx h 6 (by decide))) (a.uget (i + USize.ofNat 7) (idx h 7 (by decide)))
  else word a i h
partial_fixpoint

theorem get {a : ByteArray} {i : USize} (h : Fits a i 8) (j : Nat) (hj : j < 8) :
    a.uget (i + USize.ofNat j) (idx h j hj) = a[i.toNat + j]'(by have := h.1; omega) := by
  show a[(i + USize.ofNat j).toNat]'_ = _
  congr 1; exact inside h j (by omega) (by decide)

/-- The word at byte `n`. -/
def raw (a : ByteArray) (n : Nat) : UInt64 :=
  if h : n + 8 ≤ a.size then
    join (a[n]'(by omega)) (a[n + 1]'(by omega)) (a[n + 2]'(by omega)) (a[n + 3]'(by omega)) (a[n + 4]'(by omega))
      (a[n + 5]'(by omega)) (a[n + 6]'(by omega)) (a[n + 7]'(by omega))
  else 0

theorem word_eq {a : ByteArray} {i : USize} (h : Fits a i 8) : word a i h = raw a i.toNat := by
  have ht : i &&& 1 < 2 := by
    rw [USize.lt_iff_toNat_lt, USize.toNat_and, show (2 : USize).toNat = 2 from Buckets.usize_ofNat (k := 2) (by decide),
      show (1 : USize).toNat = 1 from Buckets.usize_ofNat (k := 1) (by decide)]
    exact Nat.lt_succ_of_le Nat.and_le_right
  rw [word, ite_eq_left ht, get h 0 (by decide), get h 1 (by decide), get h 2 (by decide), get h 3 (by decide),
    get h 4 (by decide), get h 5 (by decide), get h 6 (by decide), get h 7 (by decide)]
  unfold raw
  rw [dite_eq_left h.1]; rfl

/-- 111 zeros, a word that brings in the start value, and the input. -/
def msg (a : ByteArray) (st : UInt64) (q : Nat) : UInt64 :=
  if q < 111 then 0 else if q = 111 then st else raw a (8 * (q - 112))

theorem word_msg (st : UInt64) {a : ByteArray} {i : USize} (h : Fits a i 896) (b : Nat) (hb : i.toNat = 8 * b) (j : Nat) (hj : j < 112) :
    word a (i + USize.ofNat (8 * j)) (room h j hj) = msg a st (b + (112 + j)) := by
  rw [word_eq, inside h (8 * j) (by omega) (by decide), hb]
  unfold msg
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

/-! ## Look-ups for eight bytes -/

theorem adv_byte (p c : UInt64) : adv p 8 c = adv p 8 (c &&& 255) ^^^ (c >>> 8) := by
  have e : c = (c &&& (255 : UInt64)) ^^^ ((c >>> (8 : UInt64)) <<< (8 : UInt64)) := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have low : (UInt64.toBitVec 255).getLsbD i = decide (i < 8) := Nat.testBit_two_pow_sub_one 8 i
    by_cases h : i < 8
    · simp [low, h, -UInt64.toBitVec_ofNat]
    · simp [low, h, hi, show 8 + (i - 8) = i by omega, -UInt64.toBitVec_ofNat, -BitVec.getLsbD_eq_getElem]
  have s : adv p 8 ((c >>> 8) <<< 8) = c >>> 8 := by
    apply adv_shift
    have h1 : (c >>> 8).toNat = c.toNat / 256 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 8
    have h2 : ((c >>> 8) <<< 8).toNat = (c >>> 8).toNat * 256 % 18446744073709551616 := by
      rw [UInt64.toNat_shiftLeft]; exact congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ 8)
    have := c.toNat_lt
    rw [h2, h1]; omega
  conv => lhs; rw [e]
  rw [adv_xor, s]

theorem low_byte (x : UInt64) : (x.toUInt32 &&& 255).toUInt64 = x &&& 255 := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt32.toNat_and, UInt64.toNat_and, UInt64.toNat_toUInt32]
  refine (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Eq.trans ?_ (Nat.and_two_pow_sub_one_eq_mod _ 8).symm)
  omega

theorem look_wide {p : UInt32} (t : Table p) (k : Nat) (hk : k < 16) (x : UInt64) :
    adv p.toUInt64 (8 * (k + 1)) x = (look t k hk x.toUInt32).toUInt64 ^^^ adv p.toUInt64 (8 * k) (x >>> 8) := by
  rw [look_eq, adv_wide, low_byte, show 8 * (k + 1) = 8 + 8 * k by omega, adv_add, adv_byte, adv_xor, ← adv_add]

/-- The remainder of one word. -/
@[inline] def slice {p : UInt32} (t : Table p) (x : UInt64) : UInt64 :=
  (look t 7 (by decide) x.toUInt32 ^^^ look t 6 (by decide) (x >>> 8).toUInt32 ^^^ look t 5 (by decide) (x >>> 16).toUInt32 ^^^
    look t 4 (by decide) (x >>> 24).toUInt32 ^^^ look t 3 (by decide) (x >>> 32).toUInt32 ^^^
    look t 2 (by decide) (x >>> 40).toUInt32 ^^^ look t 1 (by decide) (x >>> 48).toUInt32 ^^^
    look t 0 (by decide) (x >>> 56).toUInt32).toUInt64

theorem shift_more (x : UInt64) (k : Nat) (hk : k < 56) : x >>> UInt64.ofNat k >>> 8 = x >>> UInt64.ofNat (k + 8) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    ← Nat.shiftRight_add]
  congr 1
  show k % 2 ^ 64 % 64 + 8 = (k + 8) % 2 ^ 64 % 64
  omega

theorem slice_eq {p : UInt32} (t : Table p) (x : UInt64) : slice t x = adv p.toUInt64 64 x := by
  have z : x >>> 56 >>> 8 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
    show x.toNat >>> 56 >>> 8 = 0
    have := x.toNat_lt
    simp only [Nat.shiftRight_eq_div_pow]; omega
  symm
  rw [show 64 = 8 * (7 + 1) from rfl, look_wide t 7 (by decide), look_wide t 6 (by decide), look_wide t 5 (by decide),
    look_wide t 4 (by decide), look_wide t 3 (by decide), look_wide t 2 (by decide), look_wide t 1 (by decide),
    look_wide t 0 (by decide)]
  rw [show x >>> 8 >>> 8 = x >>> 16 from shift_more x 8 (by decide), show x >>> 16 >>> 8 = x >>> 24 from shift_more x 16 (by decide),
    show x >>> 24 >>> 8 = x >>> 32 from shift_more x 24 (by decide), show x >>> 32 >>> 8 = x >>> 40 from shift_more x 32 (by decide),
    show x >>> 40 >>> 8 = x >>> 48 from shift_more x 40 (by decide), show x >>> 48 >>> 8 = x >>> 56 from shift_more x 48 (by decide),
    z, adv_zero, UInt64.xor_zero]
  unfold slice
  simp only [UInt32.toUInt64_xor, UInt64.xor_assoc]

/-! ## Eight naive bytes are one word -/

theorem or_shift (x : UInt64) (b : UInt8) (k : Nat) (hk : k ≤ 56) (hx : x.toNat < 2 ^ k) :
    x ||| (b.toUInt64 <<< UInt64.ofNat k) = x ^^^ (b.toUInt64 <<< UInt64.ofNat k) ∧
      (x ||| (b.toUInt64 <<< UInt64.ofNat k)).toNat < 2 ^ (k + 8) ∧
      (b.toUInt64 <<< UInt64.ofNat k).toNat = b.toUInt64.toNat * 2 ^ k := by
  have hb : b.toNat < 2 ^ 8 := b.toNat_lt
  have hp : b.toNat * 2 ^ k < 2 ^ (k + 8) := by
    rw [Nat.add_comm, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)
  have h64 : 2 ^ (k + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : (b.toUInt64 <<< UInt64.ofNat k).toNat = b.toNat * 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide)), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide)), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hp h64)
  refine ⟨?_, ?_, by rw [hs, UInt8.toNat_toUInt64]⟩
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, UInt64.toNat_xor, hs]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_mul_two_pow]
    by_cases h : k ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))]; simp
    · simp [h]
  · rw [UInt64.toNat_or, hs]
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))) hp

theorem join_eq (p : UInt64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : adv p 64 (join b0 b1 b2 b3 b4 b5 b6 b7) =
    adv p 64 b0.toUInt64 ^^^ adv p 56 b1.toUInt64 ^^^ adv p 48 b2.toUInt64 ^^^ adv p 40 b3.toUInt64 ^^^
      adv p 32 b4.toUInt64 ^^^ adv p 24 b5.toUInt64 ^^^ adv p 16 b6.toUInt64 ^^^ adv p 8 b7.toUInt64 := by
  have h0 : b0.toUInt64.toNat < 2 ^ 8 := by rw [UInt8.toNat_toUInt64]; exact b0.toNat_lt
  have h1 := or_shift _ b1 8 (by decide) h0
  have h2 := or_shift _ b2 16 (by decide) h1.2.1
  have h3 := or_shift _ b3 24 (by decide) h2.2.1
  have h4 := or_shift _ b4 32 (by decide) h3.2.1
  have h5 := or_shift _ b5 40 (by decide) h4.2.1
  have h6 := or_shift _ b6 48 (by decide) h5.2.1
  have h7 := or_shift _ b7 56 (by decide) h6.2.1
  have m (k n : Nat) (b : UInt8) (h : (b.toUInt64 <<< UInt64.ofNat k).toNat = b.toUInt64.toNat * 2 ^ k) :
      adv p (k + n) (b.toUInt64 <<< UInt64.ofNat k) = adv p n b.toUInt64 := by rw [adv_add, adv_shift p k _ _ h]
  refine (congrArg (adv p 64) h7.1).trans ?_
  rw [adv_xor, m 56 8 b7 h7.2.2, h6.1, adv_xor, m 48 16 b6 h6.2.2, h5.1, adv_xor, m 40 24 b5 h5.2.2, h4.1, adv_xor,
    m 32 32 b4 h4.2.2, h3.1, adv_xor, m 24 40 b3 h3.2.2, h2.1, adv_xor, m 16 48 b2 h2.2.2, h1.1, adv_xor, m 8 56 b1 h1.2.2]

theorem eight (p c : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (one p (one p (one p (one p (one p (one p (one p (one p c b0) b1) b2) b3) b4) b5) b6) b7).toUInt64 =
      adv p.toUInt64 64 (c.toUInt64 ^^^ join b0 b1 b2 b3 b4 b5 b6 b7) := by
  have e (x : UInt32) : x = Crc.adv p (8 * 0) x := rfl
  have w (b : UInt8) : b.toUInt32.toUInt64 = b.toUInt64 := by
    apply UInt64.toNat_inj.mp; rw [UInt32.toNat_toUInt64, UInt8.toNat_toUInt32, UInt8.toNat_toUInt64]
  conv => lhs; rw [e (one p _ _)]
  rw [adv_one p 0, adv_one p 1, adv_one p 2, adv_one p 3, adv_one p 4, adv_one p 5, adv_one p 6, adv_one p 7]
  simp only [UInt32.toUInt64_xor, adv_wide, w]
  rw [adv_xor, join_eq]
  simp only [UInt64.xor_assoc]

/-- The start word is the start value taken back by 64 steps. -/
theorem prefix_eq (p c₀ : UInt32) (a : ByteArray) (st : UInt64) (hst : adv p.toUInt64 64 st = c₀.toUInt64) (m : Nat)
    (h : 8 * m ≤ a.size) : R p.toUInt64 (msg a st) (112 + m) = (upto p a c₀ (8 * m) h).toUInt64 := by
  induction m with
  | zero =>
    rw [show 112 + 0 = 111 + 1 from rfl, R, R_zero _ _ 111 fun q hq => by unfold msg; rw [ite_eq_left hq], UInt64.zero_xor]
    exact hst
  | succ m ih =>
    rw [← Nat.add_assoc, R, ih (by omega)]
    have e : msg a st (112 + m) = raw a (8 * m) := by
      unfold msg; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [e, raw, dite_eq_left (by omega), ← eight]; rfl

/-! ## The code

The state holds the last 112 moved words. It is a structure of words and not an array, so that clang keeps it in place and
works on eight words at a time. -/

structure St where
  (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : UInt64)
  (s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 : UInt64)
  (s32 s33 s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47 : UInt64)
  (s48 s49 s50 s51 s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62 s63 : UInt64)
  (s64 s65 s66 s67 s68 s69 s70 s71 s72 s73 s74 s75 s76 s77 s78 s79 : UInt64)
  (s80 s81 s82 s83 s84 s85 s86 s87 s88 s89 s90 s91 s92 s93 s94 s95 : UInt64)
  (s96 s97 s98 s99 s100 s101 s102 s103 s104 s105 s106 s107 s108 s109 s110 s111 : UInt64)

structure Half where
  (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : UInt64)
  (z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 : UInt64)
  (z28 z29 z30 z31 z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 : UInt64)
  (z42 z43 z44 z45 z46 z47 z48 z49 z50 z51 z52 z53 z54 z55 : UInt64)

def St.of (f : Nat → UInt64) : St :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15,
    f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31,
    f 32, f 33, f 34, f 35, f 36, f 37, f 38, f 39, f 40, f 41, f 42, f 43, f 44, f 45, f 46, f 47,
    f 48, f 49, f 50, f 51, f 52, f 53, f 54, f 55, f 56, f 57, f 58, f 59, f 60, f 61, f 62, f 63,
    f 64, f 65, f 66, f 67, f 68, f 69, f 70, f 71, f 72, f 73, f 74, f 75, f 76, f 77, f 78, f 79,
    f 80, f 81, f 82, f 83, f 84, f 85, f 86, f 87, f 88, f 89, f 90, f 91, f 92, f 93, f 94, f 95,
    f 96, f 97, f 98, f 99, f 100, f 101, f 102, f 103, f 104, f 105, f 106, f 107, f 108, f 109, f 110, f 111⟩

def Half.of (f : Nat → UInt64) : Half :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13,
    f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27,
    f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37, f 38, f 39, f 40, f 41,
    f 42, f 43, f 44, f 45, f 46, f 47, f 48, f 49, f 50, f 51, f 52, f 53, f 54, f 55⟩

/-- The next 112 words of the input, with the moved words added. -/
@[inline] def step (a : ByteArray) (i : USize) (h : Fits a i 896) (s : St) : St :=
  let n0 := word a (i + USize.ofNat 0) (room h 0 (by decide)) ^^^ s.s92 ^^^ s.s86 ^^^ s.s54 ^^^ s.s50 ^^^ s.s40 ^^^ s.s20 ^^^ s.s12 ^^^ s.s8 ^^^ s.s2
  let n1 := word a (i + USize.ofNat 8) (room h 1 (by decide)) ^^^ s.s93 ^^^ s.s87 ^^^ s.s55 ^^^ s.s51 ^^^ s.s41 ^^^ s.s21 ^^^ s.s13 ^^^ s.s9 ^^^ s.s3
  let n2 := word a (i + USize.ofNat 16) (room h 2 (by decide)) ^^^ s.s94 ^^^ s.s88 ^^^ s.s56 ^^^ s.s52 ^^^ s.s42 ^^^ s.s22 ^^^ s.s14 ^^^ s.s10 ^^^ s.s4
  let n3 := word a (i + USize.ofNat 24) (room h 3 (by decide)) ^^^ s.s95 ^^^ s.s89 ^^^ s.s57 ^^^ s.s53 ^^^ s.s43 ^^^ s.s23 ^^^ s.s15 ^^^ s.s11 ^^^ s.s5
  let n4 := word a (i + USize.ofNat 32) (room h 4 (by decide)) ^^^ s.s96 ^^^ s.s90 ^^^ s.s58 ^^^ s.s54 ^^^ s.s44 ^^^ s.s24 ^^^ s.s16 ^^^ s.s12 ^^^ s.s6
  let n5 := word a (i + USize.ofNat 40) (room h 5 (by decide)) ^^^ s.s97 ^^^ s.s91 ^^^ s.s59 ^^^ s.s55 ^^^ s.s45 ^^^ s.s25 ^^^ s.s17 ^^^ s.s13 ^^^ s.s7
  let n6 := word a (i + USize.ofNat 48) (room h 6 (by decide)) ^^^ s.s98 ^^^ s.s92 ^^^ s.s60 ^^^ s.s56 ^^^ s.s46 ^^^ s.s26 ^^^ s.s18 ^^^ s.s14 ^^^ s.s8
  let n7 := word a (i + USize.ofNat 56) (room h 7 (by decide)) ^^^ s.s99 ^^^ s.s93 ^^^ s.s61 ^^^ s.s57 ^^^ s.s47 ^^^ s.s27 ^^^ s.s19 ^^^ s.s15 ^^^ s.s9
  let n8 := word a (i + USize.ofNat 64) (room h 8 (by decide)) ^^^ s.s100 ^^^ s.s94 ^^^ s.s62 ^^^ s.s58 ^^^ s.s48 ^^^ s.s28 ^^^ s.s20 ^^^ s.s16 ^^^ s.s10
  let n9 := word a (i + USize.ofNat 72) (room h 9 (by decide)) ^^^ s.s101 ^^^ s.s95 ^^^ s.s63 ^^^ s.s59 ^^^ s.s49 ^^^ s.s29 ^^^ s.s21 ^^^ s.s17 ^^^ s.s11
  let n10 := word a (i + USize.ofNat 80) (room h 10 (by decide)) ^^^ s.s102 ^^^ s.s96 ^^^ s.s64 ^^^ s.s60 ^^^ s.s50 ^^^ s.s30 ^^^ s.s22 ^^^ s.s18 ^^^ s.s12
  let n11 := word a (i + USize.ofNat 88) (room h 11 (by decide)) ^^^ s.s103 ^^^ s.s97 ^^^ s.s65 ^^^ s.s61 ^^^ s.s51 ^^^ s.s31 ^^^ s.s23 ^^^ s.s19 ^^^ s.s13
  let n12 := word a (i + USize.ofNat 96) (room h 12 (by decide)) ^^^ s.s104 ^^^ s.s98 ^^^ s.s66 ^^^ s.s62 ^^^ s.s52 ^^^ s.s32 ^^^ s.s24 ^^^ s.s20 ^^^ s.s14
  let n13 := word a (i + USize.ofNat 104) (room h 13 (by decide)) ^^^ s.s105 ^^^ s.s99 ^^^ s.s67 ^^^ s.s63 ^^^ s.s53 ^^^ s.s33 ^^^ s.s25 ^^^ s.s21 ^^^ s.s15
  let n14 := word a (i + USize.ofNat 112) (room h 14 (by decide)) ^^^ s.s106 ^^^ s.s100 ^^^ s.s68 ^^^ s.s64 ^^^ s.s54 ^^^ s.s34 ^^^ s.s26 ^^^ s.s22 ^^^ s.s16
  let n15 := word a (i + USize.ofNat 120) (room h 15 (by decide)) ^^^ s.s107 ^^^ s.s101 ^^^ s.s69 ^^^ s.s65 ^^^ s.s55 ^^^ s.s35 ^^^ s.s27 ^^^ s.s23 ^^^ s.s17
  let n16 := word a (i + USize.ofNat 128) (room h 16 (by decide)) ^^^ s.s108 ^^^ s.s102 ^^^ s.s70 ^^^ s.s66 ^^^ s.s56 ^^^ s.s36 ^^^ s.s28 ^^^ s.s24 ^^^ s.s18
  let n17 := word a (i + USize.ofNat 136) (room h 17 (by decide)) ^^^ s.s109 ^^^ s.s103 ^^^ s.s71 ^^^ s.s67 ^^^ s.s57 ^^^ s.s37 ^^^ s.s29 ^^^ s.s25 ^^^ s.s19
  let n18 := word a (i + USize.ofNat 144) (room h 18 (by decide)) ^^^ s.s110 ^^^ s.s104 ^^^ s.s72 ^^^ s.s68 ^^^ s.s58 ^^^ s.s38 ^^^ s.s30 ^^^ s.s26 ^^^ s.s20
  let n19 := word a (i + USize.ofNat 152) (room h 19 (by decide)) ^^^ s.s111 ^^^ s.s105 ^^^ s.s73 ^^^ s.s69 ^^^ s.s59 ^^^ s.s39 ^^^ s.s31 ^^^ s.s27 ^^^ s.s21
  let n20 := word a (i + USize.ofNat 160) (room h 20 (by decide)) ^^^ n0 ^^^ s.s106 ^^^ s.s74 ^^^ s.s70 ^^^ s.s60 ^^^ s.s40 ^^^ s.s32 ^^^ s.s28 ^^^ s.s22
  let n21 := word a (i + USize.ofNat 168) (room h 21 (by decide)) ^^^ n1 ^^^ s.s107 ^^^ s.s75 ^^^ s.s71 ^^^ s.s61 ^^^ s.s41 ^^^ s.s33 ^^^ s.s29 ^^^ s.s23
  let n22 := word a (i + USize.ofNat 176) (room h 22 (by decide)) ^^^ n2 ^^^ s.s108 ^^^ s.s76 ^^^ s.s72 ^^^ s.s62 ^^^ s.s42 ^^^ s.s34 ^^^ s.s30 ^^^ s.s24
  let n23 := word a (i + USize.ofNat 184) (room h 23 (by decide)) ^^^ n3 ^^^ s.s109 ^^^ s.s77 ^^^ s.s73 ^^^ s.s63 ^^^ s.s43 ^^^ s.s35 ^^^ s.s31 ^^^ s.s25
  let n24 := word a (i + USize.ofNat 192) (room h 24 (by decide)) ^^^ n4 ^^^ s.s110 ^^^ s.s78 ^^^ s.s74 ^^^ s.s64 ^^^ s.s44 ^^^ s.s36 ^^^ s.s32 ^^^ s.s26
  let n25 := word a (i + USize.ofNat 200) (room h 25 (by decide)) ^^^ n5 ^^^ s.s111 ^^^ s.s79 ^^^ s.s75 ^^^ s.s65 ^^^ s.s45 ^^^ s.s37 ^^^ s.s33 ^^^ s.s27
  let n26 := word a (i + USize.ofNat 208) (room h 26 (by decide)) ^^^ n6 ^^^ n0 ^^^ s.s80 ^^^ s.s76 ^^^ s.s66 ^^^ s.s46 ^^^ s.s38 ^^^ s.s34 ^^^ s.s28
  let n27 := word a (i + USize.ofNat 216) (room h 27 (by decide)) ^^^ n7 ^^^ n1 ^^^ s.s81 ^^^ s.s77 ^^^ s.s67 ^^^ s.s47 ^^^ s.s39 ^^^ s.s35 ^^^ s.s29
  let n28 := word a (i + USize.ofNat 224) (room h 28 (by decide)) ^^^ n8 ^^^ n2 ^^^ s.s82 ^^^ s.s78 ^^^ s.s68 ^^^ s.s48 ^^^ s.s40 ^^^ s.s36 ^^^ s.s30
  let n29 := word a (i + USize.ofNat 232) (room h 29 (by decide)) ^^^ n9 ^^^ n3 ^^^ s.s83 ^^^ s.s79 ^^^ s.s69 ^^^ s.s49 ^^^ s.s41 ^^^ s.s37 ^^^ s.s31
  let n30 := word a (i + USize.ofNat 240) (room h 30 (by decide)) ^^^ n10 ^^^ n4 ^^^ s.s84 ^^^ s.s80 ^^^ s.s70 ^^^ s.s50 ^^^ s.s42 ^^^ s.s38 ^^^ s.s32
  let n31 := word a (i + USize.ofNat 248) (room h 31 (by decide)) ^^^ n11 ^^^ n5 ^^^ s.s85 ^^^ s.s81 ^^^ s.s71 ^^^ s.s51 ^^^ s.s43 ^^^ s.s39 ^^^ s.s33
  let n32 := word a (i + USize.ofNat 256) (room h 32 (by decide)) ^^^ n12 ^^^ n6 ^^^ s.s86 ^^^ s.s82 ^^^ s.s72 ^^^ s.s52 ^^^ s.s44 ^^^ s.s40 ^^^ s.s34
  let n33 := word a (i + USize.ofNat 264) (room h 33 (by decide)) ^^^ n13 ^^^ n7 ^^^ s.s87 ^^^ s.s83 ^^^ s.s73 ^^^ s.s53 ^^^ s.s45 ^^^ s.s41 ^^^ s.s35
  let n34 := word a (i + USize.ofNat 272) (room h 34 (by decide)) ^^^ n14 ^^^ n8 ^^^ s.s88 ^^^ s.s84 ^^^ s.s74 ^^^ s.s54 ^^^ s.s46 ^^^ s.s42 ^^^ s.s36
  let n35 := word a (i + USize.ofNat 280) (room h 35 (by decide)) ^^^ n15 ^^^ n9 ^^^ s.s89 ^^^ s.s85 ^^^ s.s75 ^^^ s.s55 ^^^ s.s47 ^^^ s.s43 ^^^ s.s37
  let n36 := word a (i + USize.ofNat 288) (room h 36 (by decide)) ^^^ n16 ^^^ n10 ^^^ s.s90 ^^^ s.s86 ^^^ s.s76 ^^^ s.s56 ^^^ s.s48 ^^^ s.s44 ^^^ s.s38
  let n37 := word a (i + USize.ofNat 296) (room h 37 (by decide)) ^^^ n17 ^^^ n11 ^^^ s.s91 ^^^ s.s87 ^^^ s.s77 ^^^ s.s57 ^^^ s.s49 ^^^ s.s45 ^^^ s.s39
  let n38 := word a (i + USize.ofNat 304) (room h 38 (by decide)) ^^^ n18 ^^^ n12 ^^^ s.s92 ^^^ s.s88 ^^^ s.s78 ^^^ s.s58 ^^^ s.s50 ^^^ s.s46 ^^^ s.s40
  let n39 := word a (i + USize.ofNat 312) (room h 39 (by decide)) ^^^ n19 ^^^ n13 ^^^ s.s93 ^^^ s.s89 ^^^ s.s79 ^^^ s.s59 ^^^ s.s51 ^^^ s.s47 ^^^ s.s41
  let n40 := word a (i + USize.ofNat 320) (room h 40 (by decide)) ^^^ n20 ^^^ n14 ^^^ s.s94 ^^^ s.s90 ^^^ s.s80 ^^^ s.s60 ^^^ s.s52 ^^^ s.s48 ^^^ s.s42
  let n41 := word a (i + USize.ofNat 328) (room h 41 (by decide)) ^^^ n21 ^^^ n15 ^^^ s.s95 ^^^ s.s91 ^^^ s.s81 ^^^ s.s61 ^^^ s.s53 ^^^ s.s49 ^^^ s.s43
  let n42 := word a (i + USize.ofNat 336) (room h 42 (by decide)) ^^^ n22 ^^^ n16 ^^^ s.s96 ^^^ s.s92 ^^^ s.s82 ^^^ s.s62 ^^^ s.s54 ^^^ s.s50 ^^^ s.s44
  let n43 := word a (i + USize.ofNat 344) (room h 43 (by decide)) ^^^ n23 ^^^ n17 ^^^ s.s97 ^^^ s.s93 ^^^ s.s83 ^^^ s.s63 ^^^ s.s55 ^^^ s.s51 ^^^ s.s45
  let n44 := word a (i + USize.ofNat 352) (room h 44 (by decide)) ^^^ n24 ^^^ n18 ^^^ s.s98 ^^^ s.s94 ^^^ s.s84 ^^^ s.s64 ^^^ s.s56 ^^^ s.s52 ^^^ s.s46
  let n45 := word a (i + USize.ofNat 360) (room h 45 (by decide)) ^^^ n25 ^^^ n19 ^^^ s.s99 ^^^ s.s95 ^^^ s.s85 ^^^ s.s65 ^^^ s.s57 ^^^ s.s53 ^^^ s.s47
  let n46 := word a (i + USize.ofNat 368) (room h 46 (by decide)) ^^^ n26 ^^^ n20 ^^^ s.s100 ^^^ s.s96 ^^^ s.s86 ^^^ s.s66 ^^^ s.s58 ^^^ s.s54 ^^^ s.s48
  let n47 := word a (i + USize.ofNat 376) (room h 47 (by decide)) ^^^ n27 ^^^ n21 ^^^ s.s101 ^^^ s.s97 ^^^ s.s87 ^^^ s.s67 ^^^ s.s59 ^^^ s.s55 ^^^ s.s49
  let n48 := word a (i + USize.ofNat 384) (room h 48 (by decide)) ^^^ n28 ^^^ n22 ^^^ s.s102 ^^^ s.s98 ^^^ s.s88 ^^^ s.s68 ^^^ s.s60 ^^^ s.s56 ^^^ s.s50
  let n49 := word a (i + USize.ofNat 392) (room h 49 (by decide)) ^^^ n29 ^^^ n23 ^^^ s.s103 ^^^ s.s99 ^^^ s.s89 ^^^ s.s69 ^^^ s.s61 ^^^ s.s57 ^^^ s.s51
  let n50 := word a (i + USize.ofNat 400) (room h 50 (by decide)) ^^^ n30 ^^^ n24 ^^^ s.s104 ^^^ s.s100 ^^^ s.s90 ^^^ s.s70 ^^^ s.s62 ^^^ s.s58 ^^^ s.s52
  let n51 := word a (i + USize.ofNat 408) (room h 51 (by decide)) ^^^ n31 ^^^ n25 ^^^ s.s105 ^^^ s.s101 ^^^ s.s91 ^^^ s.s71 ^^^ s.s63 ^^^ s.s59 ^^^ s.s53
  let n52 := word a (i + USize.ofNat 416) (room h 52 (by decide)) ^^^ n32 ^^^ n26 ^^^ s.s106 ^^^ s.s102 ^^^ s.s92 ^^^ s.s72 ^^^ s.s64 ^^^ s.s60 ^^^ s.s54
  let n53 := word a (i + USize.ofNat 424) (room h 53 (by decide)) ^^^ n33 ^^^ n27 ^^^ s.s107 ^^^ s.s103 ^^^ s.s93 ^^^ s.s73 ^^^ s.s65 ^^^ s.s61 ^^^ s.s55
  let n54 := word a (i + USize.ofNat 432) (room h 54 (by decide)) ^^^ n34 ^^^ n28 ^^^ s.s108 ^^^ s.s104 ^^^ s.s94 ^^^ s.s74 ^^^ s.s66 ^^^ s.s62 ^^^ s.s56
  let n55 := word a (i + USize.ofNat 440) (room h 55 (by decide)) ^^^ n35 ^^^ n29 ^^^ s.s109 ^^^ s.s105 ^^^ s.s95 ^^^ s.s75 ^^^ s.s67 ^^^ s.s63 ^^^ s.s57
  let n56 := word a (i + USize.ofNat 448) (room h 56 (by decide)) ^^^ n36 ^^^ n30 ^^^ s.s110 ^^^ s.s106 ^^^ s.s96 ^^^ s.s76 ^^^ s.s68 ^^^ s.s64 ^^^ s.s58
  let n57 := word a (i + USize.ofNat 456) (room h 57 (by decide)) ^^^ n37 ^^^ n31 ^^^ s.s111 ^^^ s.s107 ^^^ s.s97 ^^^ s.s77 ^^^ s.s69 ^^^ s.s65 ^^^ s.s59
  let n58 := word a (i + USize.ofNat 464) (room h 58 (by decide)) ^^^ n38 ^^^ n32 ^^^ n0 ^^^ s.s108 ^^^ s.s98 ^^^ s.s78 ^^^ s.s70 ^^^ s.s66 ^^^ s.s60
  let n59 := word a (i + USize.ofNat 472) (room h 59 (by decide)) ^^^ n39 ^^^ n33 ^^^ n1 ^^^ s.s109 ^^^ s.s99 ^^^ s.s79 ^^^ s.s71 ^^^ s.s67 ^^^ s.s61
  let n60 := word a (i + USize.ofNat 480) (room h 60 (by decide)) ^^^ n40 ^^^ n34 ^^^ n2 ^^^ s.s110 ^^^ s.s100 ^^^ s.s80 ^^^ s.s72 ^^^ s.s68 ^^^ s.s62
  let n61 := word a (i + USize.ofNat 488) (room h 61 (by decide)) ^^^ n41 ^^^ n35 ^^^ n3 ^^^ s.s111 ^^^ s.s101 ^^^ s.s81 ^^^ s.s73 ^^^ s.s69 ^^^ s.s63
  let n62 := word a (i + USize.ofNat 496) (room h 62 (by decide)) ^^^ n42 ^^^ n36 ^^^ n4 ^^^ n0 ^^^ s.s102 ^^^ s.s82 ^^^ s.s74 ^^^ s.s70 ^^^ s.s64
  let n63 := word a (i + USize.ofNat 504) (room h 63 (by decide)) ^^^ n43 ^^^ n37 ^^^ n5 ^^^ n1 ^^^ s.s103 ^^^ s.s83 ^^^ s.s75 ^^^ s.s71 ^^^ s.s65
  let n64 := word a (i + USize.ofNat 512) (room h 64 (by decide)) ^^^ n44 ^^^ n38 ^^^ n6 ^^^ n2 ^^^ s.s104 ^^^ s.s84 ^^^ s.s76 ^^^ s.s72 ^^^ s.s66
  let n65 := word a (i + USize.ofNat 520) (room h 65 (by decide)) ^^^ n45 ^^^ n39 ^^^ n7 ^^^ n3 ^^^ s.s105 ^^^ s.s85 ^^^ s.s77 ^^^ s.s73 ^^^ s.s67
  let n66 := word a (i + USize.ofNat 528) (room h 66 (by decide)) ^^^ n46 ^^^ n40 ^^^ n8 ^^^ n4 ^^^ s.s106 ^^^ s.s86 ^^^ s.s78 ^^^ s.s74 ^^^ s.s68
  let n67 := word a (i + USize.ofNat 536) (room h 67 (by decide)) ^^^ n47 ^^^ n41 ^^^ n9 ^^^ n5 ^^^ s.s107 ^^^ s.s87 ^^^ s.s79 ^^^ s.s75 ^^^ s.s69
  let n68 := word a (i + USize.ofNat 544) (room h 68 (by decide)) ^^^ n48 ^^^ n42 ^^^ n10 ^^^ n6 ^^^ s.s108 ^^^ s.s88 ^^^ s.s80 ^^^ s.s76 ^^^ s.s70
  let n69 := word a (i + USize.ofNat 552) (room h 69 (by decide)) ^^^ n49 ^^^ n43 ^^^ n11 ^^^ n7 ^^^ s.s109 ^^^ s.s89 ^^^ s.s81 ^^^ s.s77 ^^^ s.s71
  let n70 := word a (i + USize.ofNat 560) (room h 70 (by decide)) ^^^ n50 ^^^ n44 ^^^ n12 ^^^ n8 ^^^ s.s110 ^^^ s.s90 ^^^ s.s82 ^^^ s.s78 ^^^ s.s72
  let n71 := word a (i + USize.ofNat 568) (room h 71 (by decide)) ^^^ n51 ^^^ n45 ^^^ n13 ^^^ n9 ^^^ s.s111 ^^^ s.s91 ^^^ s.s83 ^^^ s.s79 ^^^ s.s73
  let n72 := word a (i + USize.ofNat 576) (room h 72 (by decide)) ^^^ n52 ^^^ n46 ^^^ n14 ^^^ n10 ^^^ n0 ^^^ s.s92 ^^^ s.s84 ^^^ s.s80 ^^^ s.s74
  let n73 := word a (i + USize.ofNat 584) (room h 73 (by decide)) ^^^ n53 ^^^ n47 ^^^ n15 ^^^ n11 ^^^ n1 ^^^ s.s93 ^^^ s.s85 ^^^ s.s81 ^^^ s.s75
  let n74 := word a (i + USize.ofNat 592) (room h 74 (by decide)) ^^^ n54 ^^^ n48 ^^^ n16 ^^^ n12 ^^^ n2 ^^^ s.s94 ^^^ s.s86 ^^^ s.s82 ^^^ s.s76
  let n75 := word a (i + USize.ofNat 600) (room h 75 (by decide)) ^^^ n55 ^^^ n49 ^^^ n17 ^^^ n13 ^^^ n3 ^^^ s.s95 ^^^ s.s87 ^^^ s.s83 ^^^ s.s77
  let n76 := word a (i + USize.ofNat 608) (room h 76 (by decide)) ^^^ n56 ^^^ n50 ^^^ n18 ^^^ n14 ^^^ n4 ^^^ s.s96 ^^^ s.s88 ^^^ s.s84 ^^^ s.s78
  let n77 := word a (i + USize.ofNat 616) (room h 77 (by decide)) ^^^ n57 ^^^ n51 ^^^ n19 ^^^ n15 ^^^ n5 ^^^ s.s97 ^^^ s.s89 ^^^ s.s85 ^^^ s.s79
  let n78 := word a (i + USize.ofNat 624) (room h 78 (by decide)) ^^^ n58 ^^^ n52 ^^^ n20 ^^^ n16 ^^^ n6 ^^^ s.s98 ^^^ s.s90 ^^^ s.s86 ^^^ s.s80
  let n79 := word a (i + USize.ofNat 632) (room h 79 (by decide)) ^^^ n59 ^^^ n53 ^^^ n21 ^^^ n17 ^^^ n7 ^^^ s.s99 ^^^ s.s91 ^^^ s.s87 ^^^ s.s81
  let n80 := word a (i + USize.ofNat 640) (room h 80 (by decide)) ^^^ n60 ^^^ n54 ^^^ n22 ^^^ n18 ^^^ n8 ^^^ s.s100 ^^^ s.s92 ^^^ s.s88 ^^^ s.s82
  let n81 := word a (i + USize.ofNat 648) (room h 81 (by decide)) ^^^ n61 ^^^ n55 ^^^ n23 ^^^ n19 ^^^ n9 ^^^ s.s101 ^^^ s.s93 ^^^ s.s89 ^^^ s.s83
  let n82 := word a (i + USize.ofNat 656) (room h 82 (by decide)) ^^^ n62 ^^^ n56 ^^^ n24 ^^^ n20 ^^^ n10 ^^^ s.s102 ^^^ s.s94 ^^^ s.s90 ^^^ s.s84
  let n83 := word a (i + USize.ofNat 664) (room h 83 (by decide)) ^^^ n63 ^^^ n57 ^^^ n25 ^^^ n21 ^^^ n11 ^^^ s.s103 ^^^ s.s95 ^^^ s.s91 ^^^ s.s85
  let n84 := word a (i + USize.ofNat 672) (room h 84 (by decide)) ^^^ n64 ^^^ n58 ^^^ n26 ^^^ n22 ^^^ n12 ^^^ s.s104 ^^^ s.s96 ^^^ s.s92 ^^^ s.s86
  let n85 := word a (i + USize.ofNat 680) (room h 85 (by decide)) ^^^ n65 ^^^ n59 ^^^ n27 ^^^ n23 ^^^ n13 ^^^ s.s105 ^^^ s.s97 ^^^ s.s93 ^^^ s.s87
  let n86 := word a (i + USize.ofNat 688) (room h 86 (by decide)) ^^^ n66 ^^^ n60 ^^^ n28 ^^^ n24 ^^^ n14 ^^^ s.s106 ^^^ s.s98 ^^^ s.s94 ^^^ s.s88
  let n87 := word a (i + USize.ofNat 696) (room h 87 (by decide)) ^^^ n67 ^^^ n61 ^^^ n29 ^^^ n25 ^^^ n15 ^^^ s.s107 ^^^ s.s99 ^^^ s.s95 ^^^ s.s89
  let n88 := word a (i + USize.ofNat 704) (room h 88 (by decide)) ^^^ n68 ^^^ n62 ^^^ n30 ^^^ n26 ^^^ n16 ^^^ s.s108 ^^^ s.s100 ^^^ s.s96 ^^^ s.s90
  let n89 := word a (i + USize.ofNat 712) (room h 89 (by decide)) ^^^ n69 ^^^ n63 ^^^ n31 ^^^ n27 ^^^ n17 ^^^ s.s109 ^^^ s.s101 ^^^ s.s97 ^^^ s.s91
  let n90 := word a (i + USize.ofNat 720) (room h 90 (by decide)) ^^^ n70 ^^^ n64 ^^^ n32 ^^^ n28 ^^^ n18 ^^^ s.s110 ^^^ s.s102 ^^^ s.s98 ^^^ s.s92
  let n91 := word a (i + USize.ofNat 728) (room h 91 (by decide)) ^^^ n71 ^^^ n65 ^^^ n33 ^^^ n29 ^^^ n19 ^^^ s.s111 ^^^ s.s103 ^^^ s.s99 ^^^ s.s93
  let n92 := word a (i + USize.ofNat 736) (room h 92 (by decide)) ^^^ n72 ^^^ n66 ^^^ n34 ^^^ n30 ^^^ n20 ^^^ n0 ^^^ s.s104 ^^^ s.s100 ^^^ s.s94
  let n93 := word a (i + USize.ofNat 744) (room h 93 (by decide)) ^^^ n73 ^^^ n67 ^^^ n35 ^^^ n31 ^^^ n21 ^^^ n1 ^^^ s.s105 ^^^ s.s101 ^^^ s.s95
  let n94 := word a (i + USize.ofNat 752) (room h 94 (by decide)) ^^^ n74 ^^^ n68 ^^^ n36 ^^^ n32 ^^^ n22 ^^^ n2 ^^^ s.s106 ^^^ s.s102 ^^^ s.s96
  let n95 := word a (i + USize.ofNat 760) (room h 95 (by decide)) ^^^ n75 ^^^ n69 ^^^ n37 ^^^ n33 ^^^ n23 ^^^ n3 ^^^ s.s107 ^^^ s.s103 ^^^ s.s97
  let n96 := word a (i + USize.ofNat 768) (room h 96 (by decide)) ^^^ n76 ^^^ n70 ^^^ n38 ^^^ n34 ^^^ n24 ^^^ n4 ^^^ s.s108 ^^^ s.s104 ^^^ s.s98
  let n97 := word a (i + USize.ofNat 776) (room h 97 (by decide)) ^^^ n77 ^^^ n71 ^^^ n39 ^^^ n35 ^^^ n25 ^^^ n5 ^^^ s.s109 ^^^ s.s105 ^^^ s.s99
  let n98 := word a (i + USize.ofNat 784) (room h 98 (by decide)) ^^^ n78 ^^^ n72 ^^^ n40 ^^^ n36 ^^^ n26 ^^^ n6 ^^^ s.s110 ^^^ s.s106 ^^^ s.s100
  let n99 := word a (i + USize.ofNat 792) (room h 99 (by decide)) ^^^ n79 ^^^ n73 ^^^ n41 ^^^ n37 ^^^ n27 ^^^ n7 ^^^ s.s111 ^^^ s.s107 ^^^ s.s101
  let n100 := word a (i + USize.ofNat 800) (room h 100 (by decide)) ^^^ n80 ^^^ n74 ^^^ n42 ^^^ n38 ^^^ n28 ^^^ n8 ^^^ n0 ^^^ s.s108 ^^^ s.s102
  let n101 := word a (i + USize.ofNat 808) (room h 101 (by decide)) ^^^ n81 ^^^ n75 ^^^ n43 ^^^ n39 ^^^ n29 ^^^ n9 ^^^ n1 ^^^ s.s109 ^^^ s.s103
  let n102 := word a (i + USize.ofNat 816) (room h 102 (by decide)) ^^^ n82 ^^^ n76 ^^^ n44 ^^^ n40 ^^^ n30 ^^^ n10 ^^^ n2 ^^^ s.s110 ^^^ s.s104
  let n103 := word a (i + USize.ofNat 824) (room h 103 (by decide)) ^^^ n83 ^^^ n77 ^^^ n45 ^^^ n41 ^^^ n31 ^^^ n11 ^^^ n3 ^^^ s.s111 ^^^ s.s105
  let n104 := word a (i + USize.ofNat 832) (room h 104 (by decide)) ^^^ n84 ^^^ n78 ^^^ n46 ^^^ n42 ^^^ n32 ^^^ n12 ^^^ n4 ^^^ n0 ^^^ s.s106
  let n105 := word a (i + USize.ofNat 840) (room h 105 (by decide)) ^^^ n85 ^^^ n79 ^^^ n47 ^^^ n43 ^^^ n33 ^^^ n13 ^^^ n5 ^^^ n1 ^^^ s.s107
  let n106 := word a (i + USize.ofNat 848) (room h 106 (by decide)) ^^^ n86 ^^^ n80 ^^^ n48 ^^^ n44 ^^^ n34 ^^^ n14 ^^^ n6 ^^^ n2 ^^^ s.s108
  let n107 := word a (i + USize.ofNat 856) (room h 107 (by decide)) ^^^ n87 ^^^ n81 ^^^ n49 ^^^ n45 ^^^ n35 ^^^ n15 ^^^ n7 ^^^ n3 ^^^ s.s109
  let n108 := word a (i + USize.ofNat 864) (room h 108 (by decide)) ^^^ n88 ^^^ n82 ^^^ n50 ^^^ n46 ^^^ n36 ^^^ n16 ^^^ n8 ^^^ n4 ^^^ s.s110
  let n109 := word a (i + USize.ofNat 872) (room h 109 (by decide)) ^^^ n89 ^^^ n83 ^^^ n51 ^^^ n47 ^^^ n37 ^^^ n17 ^^^ n9 ^^^ n5 ^^^ s.s111
  let n110 := word a (i + USize.ofNat 880) (room h 110 (by decide)) ^^^ n90 ^^^ n84 ^^^ n52 ^^^ n48 ^^^ n38 ^^^ n18 ^^^ n10 ^^^ n6 ^^^ n0
  let n111 := word a (i + USize.ofNat 888) (room h 111 (by decide)) ^^^ n91 ^^^ n85 ^^^ n53 ^^^ n49 ^^^ n39 ^^^ n19 ^^^ n11 ^^^ n7 ^^^ n1
  ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15,
    n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31,
    n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47,
    n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59, n60, n61, n62, n63,
    n64, n65, n66, n67, n68, n69, n70, n71, n72, n73, n74, n75, n76, n77, n78, n79,
    n80, n81, n82, n83, n84, n85, n86, n87, n88, n89, n90, n91, n92, n93, n94, n95,
    n96, n97, n98, n99, n100, n101, n102, n103, n104, n105, n106, n107, n108, n109, n110, n111⟩

/-- The last 112 words of the input: only what comes from the words before them is added. -/
@[noinline] def apply (a : ByteArray) (i : USize) (h : Fits a i 896) (s : St) : St :=
  let x0 := word a (i + USize.ofNat 0) (room h 0 (by decide)) ^^^ s.s92 ^^^ s.s86 ^^^ s.s54 ^^^ s.s50 ^^^ s.s40 ^^^ s.s20 ^^^ s.s12 ^^^ s.s8 ^^^ s.s2
  let x1 := word a (i + USize.ofNat 8) (room h 1 (by decide)) ^^^ s.s93 ^^^ s.s87 ^^^ s.s55 ^^^ s.s51 ^^^ s.s41 ^^^ s.s21 ^^^ s.s13 ^^^ s.s9 ^^^ s.s3
  let x2 := word a (i + USize.ofNat 16) (room h 2 (by decide)) ^^^ s.s94 ^^^ s.s88 ^^^ s.s56 ^^^ s.s52 ^^^ s.s42 ^^^ s.s22 ^^^ s.s14 ^^^ s.s10 ^^^ s.s4
  let x3 := word a (i + USize.ofNat 24) (room h 3 (by decide)) ^^^ s.s95 ^^^ s.s89 ^^^ s.s57 ^^^ s.s53 ^^^ s.s43 ^^^ s.s23 ^^^ s.s15 ^^^ s.s11 ^^^ s.s5
  let x4 := word a (i + USize.ofNat 32) (room h 4 (by decide)) ^^^ s.s96 ^^^ s.s90 ^^^ s.s58 ^^^ s.s54 ^^^ s.s44 ^^^ s.s24 ^^^ s.s16 ^^^ s.s12 ^^^ s.s6
  let x5 := word a (i + USize.ofNat 40) (room h 5 (by decide)) ^^^ s.s97 ^^^ s.s91 ^^^ s.s59 ^^^ s.s55 ^^^ s.s45 ^^^ s.s25 ^^^ s.s17 ^^^ s.s13 ^^^ s.s7
  let x6 := word a (i + USize.ofNat 48) (room h 6 (by decide)) ^^^ s.s98 ^^^ s.s92 ^^^ s.s60 ^^^ s.s56 ^^^ s.s46 ^^^ s.s26 ^^^ s.s18 ^^^ s.s14 ^^^ s.s8
  let x7 := word a (i + USize.ofNat 56) (room h 7 (by decide)) ^^^ s.s99 ^^^ s.s93 ^^^ s.s61 ^^^ s.s57 ^^^ s.s47 ^^^ s.s27 ^^^ s.s19 ^^^ s.s15 ^^^ s.s9
  let x8 := word a (i + USize.ofNat 64) (room h 8 (by decide)) ^^^ s.s100 ^^^ s.s94 ^^^ s.s62 ^^^ s.s58 ^^^ s.s48 ^^^ s.s28 ^^^ s.s20 ^^^ s.s16 ^^^ s.s10
  let x9 := word a (i + USize.ofNat 72) (room h 9 (by decide)) ^^^ s.s101 ^^^ s.s95 ^^^ s.s63 ^^^ s.s59 ^^^ s.s49 ^^^ s.s29 ^^^ s.s21 ^^^ s.s17 ^^^ s.s11
  let x10 := word a (i + USize.ofNat 80) (room h 10 (by decide)) ^^^ s.s102 ^^^ s.s96 ^^^ s.s64 ^^^ s.s60 ^^^ s.s50 ^^^ s.s30 ^^^ s.s22 ^^^ s.s18 ^^^ s.s12
  let x11 := word a (i + USize.ofNat 88) (room h 11 (by decide)) ^^^ s.s103 ^^^ s.s97 ^^^ s.s65 ^^^ s.s61 ^^^ s.s51 ^^^ s.s31 ^^^ s.s23 ^^^ s.s19 ^^^ s.s13
  let x12 := word a (i + USize.ofNat 96) (room h 12 (by decide)) ^^^ s.s104 ^^^ s.s98 ^^^ s.s66 ^^^ s.s62 ^^^ s.s52 ^^^ s.s32 ^^^ s.s24 ^^^ s.s20 ^^^ s.s14
  let x13 := word a (i + USize.ofNat 104) (room h 13 (by decide)) ^^^ s.s105 ^^^ s.s99 ^^^ s.s67 ^^^ s.s63 ^^^ s.s53 ^^^ s.s33 ^^^ s.s25 ^^^ s.s21 ^^^ s.s15
  let x14 := word a (i + USize.ofNat 112) (room h 14 (by decide)) ^^^ s.s106 ^^^ s.s100 ^^^ s.s68 ^^^ s.s64 ^^^ s.s54 ^^^ s.s34 ^^^ s.s26 ^^^ s.s22 ^^^ s.s16
  let x15 := word a (i + USize.ofNat 120) (room h 15 (by decide)) ^^^ s.s107 ^^^ s.s101 ^^^ s.s69 ^^^ s.s65 ^^^ s.s55 ^^^ s.s35 ^^^ s.s27 ^^^ s.s23 ^^^ s.s17
  let x16 := word a (i + USize.ofNat 128) (room h 16 (by decide)) ^^^ s.s108 ^^^ s.s102 ^^^ s.s70 ^^^ s.s66 ^^^ s.s56 ^^^ s.s36 ^^^ s.s28 ^^^ s.s24 ^^^ s.s18
  let x17 := word a (i + USize.ofNat 136) (room h 17 (by decide)) ^^^ s.s109 ^^^ s.s103 ^^^ s.s71 ^^^ s.s67 ^^^ s.s57 ^^^ s.s37 ^^^ s.s29 ^^^ s.s25 ^^^ s.s19
  let x18 := word a (i + USize.ofNat 144) (room h 18 (by decide)) ^^^ s.s110 ^^^ s.s104 ^^^ s.s72 ^^^ s.s68 ^^^ s.s58 ^^^ s.s38 ^^^ s.s30 ^^^ s.s26 ^^^ s.s20
  let x19 := word a (i + USize.ofNat 152) (room h 19 (by decide)) ^^^ s.s111 ^^^ s.s105 ^^^ s.s73 ^^^ s.s69 ^^^ s.s59 ^^^ s.s39 ^^^ s.s31 ^^^ s.s27 ^^^ s.s21
  let x20 := word a (i + USize.ofNat 160) (room h 20 (by decide)) ^^^ s.s106 ^^^ s.s74 ^^^ s.s70 ^^^ s.s60 ^^^ s.s40 ^^^ s.s32 ^^^ s.s28 ^^^ s.s22
  let x21 := word a (i + USize.ofNat 168) (room h 21 (by decide)) ^^^ s.s107 ^^^ s.s75 ^^^ s.s71 ^^^ s.s61 ^^^ s.s41 ^^^ s.s33 ^^^ s.s29 ^^^ s.s23
  let x22 := word a (i + USize.ofNat 176) (room h 22 (by decide)) ^^^ s.s108 ^^^ s.s76 ^^^ s.s72 ^^^ s.s62 ^^^ s.s42 ^^^ s.s34 ^^^ s.s30 ^^^ s.s24
  let x23 := word a (i + USize.ofNat 184) (room h 23 (by decide)) ^^^ s.s109 ^^^ s.s77 ^^^ s.s73 ^^^ s.s63 ^^^ s.s43 ^^^ s.s35 ^^^ s.s31 ^^^ s.s25
  let x24 := word a (i + USize.ofNat 192) (room h 24 (by decide)) ^^^ s.s110 ^^^ s.s78 ^^^ s.s74 ^^^ s.s64 ^^^ s.s44 ^^^ s.s36 ^^^ s.s32 ^^^ s.s26
  let x25 := word a (i + USize.ofNat 200) (room h 25 (by decide)) ^^^ s.s111 ^^^ s.s79 ^^^ s.s75 ^^^ s.s65 ^^^ s.s45 ^^^ s.s37 ^^^ s.s33 ^^^ s.s27
  let x26 := word a (i + USize.ofNat 208) (room h 26 (by decide)) ^^^ s.s80 ^^^ s.s76 ^^^ s.s66 ^^^ s.s46 ^^^ s.s38 ^^^ s.s34 ^^^ s.s28
  let x27 := word a (i + USize.ofNat 216) (room h 27 (by decide)) ^^^ s.s81 ^^^ s.s77 ^^^ s.s67 ^^^ s.s47 ^^^ s.s39 ^^^ s.s35 ^^^ s.s29
  let x28 := word a (i + USize.ofNat 224) (room h 28 (by decide)) ^^^ s.s82 ^^^ s.s78 ^^^ s.s68 ^^^ s.s48 ^^^ s.s40 ^^^ s.s36 ^^^ s.s30
  let x29 := word a (i + USize.ofNat 232) (room h 29 (by decide)) ^^^ s.s83 ^^^ s.s79 ^^^ s.s69 ^^^ s.s49 ^^^ s.s41 ^^^ s.s37 ^^^ s.s31
  let x30 := word a (i + USize.ofNat 240) (room h 30 (by decide)) ^^^ s.s84 ^^^ s.s80 ^^^ s.s70 ^^^ s.s50 ^^^ s.s42 ^^^ s.s38 ^^^ s.s32
  let x31 := word a (i + USize.ofNat 248) (room h 31 (by decide)) ^^^ s.s85 ^^^ s.s81 ^^^ s.s71 ^^^ s.s51 ^^^ s.s43 ^^^ s.s39 ^^^ s.s33
  let x32 := word a (i + USize.ofNat 256) (room h 32 (by decide)) ^^^ s.s86 ^^^ s.s82 ^^^ s.s72 ^^^ s.s52 ^^^ s.s44 ^^^ s.s40 ^^^ s.s34
  let x33 := word a (i + USize.ofNat 264) (room h 33 (by decide)) ^^^ s.s87 ^^^ s.s83 ^^^ s.s73 ^^^ s.s53 ^^^ s.s45 ^^^ s.s41 ^^^ s.s35
  let x34 := word a (i + USize.ofNat 272) (room h 34 (by decide)) ^^^ s.s88 ^^^ s.s84 ^^^ s.s74 ^^^ s.s54 ^^^ s.s46 ^^^ s.s42 ^^^ s.s36
  let x35 := word a (i + USize.ofNat 280) (room h 35 (by decide)) ^^^ s.s89 ^^^ s.s85 ^^^ s.s75 ^^^ s.s55 ^^^ s.s47 ^^^ s.s43 ^^^ s.s37
  let x36 := word a (i + USize.ofNat 288) (room h 36 (by decide)) ^^^ s.s90 ^^^ s.s86 ^^^ s.s76 ^^^ s.s56 ^^^ s.s48 ^^^ s.s44 ^^^ s.s38
  let x37 := word a (i + USize.ofNat 296) (room h 37 (by decide)) ^^^ s.s91 ^^^ s.s87 ^^^ s.s77 ^^^ s.s57 ^^^ s.s49 ^^^ s.s45 ^^^ s.s39
  let x38 := word a (i + USize.ofNat 304) (room h 38 (by decide)) ^^^ s.s92 ^^^ s.s88 ^^^ s.s78 ^^^ s.s58 ^^^ s.s50 ^^^ s.s46 ^^^ s.s40
  let x39 := word a (i + USize.ofNat 312) (room h 39 (by decide)) ^^^ s.s93 ^^^ s.s89 ^^^ s.s79 ^^^ s.s59 ^^^ s.s51 ^^^ s.s47 ^^^ s.s41
  let x40 := word a (i + USize.ofNat 320) (room h 40 (by decide)) ^^^ s.s94 ^^^ s.s90 ^^^ s.s80 ^^^ s.s60 ^^^ s.s52 ^^^ s.s48 ^^^ s.s42
  let x41 := word a (i + USize.ofNat 328) (room h 41 (by decide)) ^^^ s.s95 ^^^ s.s91 ^^^ s.s81 ^^^ s.s61 ^^^ s.s53 ^^^ s.s49 ^^^ s.s43
  let x42 := word a (i + USize.ofNat 336) (room h 42 (by decide)) ^^^ s.s96 ^^^ s.s92 ^^^ s.s82 ^^^ s.s62 ^^^ s.s54 ^^^ s.s50 ^^^ s.s44
  let x43 := word a (i + USize.ofNat 344) (room h 43 (by decide)) ^^^ s.s97 ^^^ s.s93 ^^^ s.s83 ^^^ s.s63 ^^^ s.s55 ^^^ s.s51 ^^^ s.s45
  let x44 := word a (i + USize.ofNat 352) (room h 44 (by decide)) ^^^ s.s98 ^^^ s.s94 ^^^ s.s84 ^^^ s.s64 ^^^ s.s56 ^^^ s.s52 ^^^ s.s46
  let x45 := word a (i + USize.ofNat 360) (room h 45 (by decide)) ^^^ s.s99 ^^^ s.s95 ^^^ s.s85 ^^^ s.s65 ^^^ s.s57 ^^^ s.s53 ^^^ s.s47
  let x46 := word a (i + USize.ofNat 368) (room h 46 (by decide)) ^^^ s.s100 ^^^ s.s96 ^^^ s.s86 ^^^ s.s66 ^^^ s.s58 ^^^ s.s54 ^^^ s.s48
  let x47 := word a (i + USize.ofNat 376) (room h 47 (by decide)) ^^^ s.s101 ^^^ s.s97 ^^^ s.s87 ^^^ s.s67 ^^^ s.s59 ^^^ s.s55 ^^^ s.s49
  let x48 := word a (i + USize.ofNat 384) (room h 48 (by decide)) ^^^ s.s102 ^^^ s.s98 ^^^ s.s88 ^^^ s.s68 ^^^ s.s60 ^^^ s.s56 ^^^ s.s50
  let x49 := word a (i + USize.ofNat 392) (room h 49 (by decide)) ^^^ s.s103 ^^^ s.s99 ^^^ s.s89 ^^^ s.s69 ^^^ s.s61 ^^^ s.s57 ^^^ s.s51
  let x50 := word a (i + USize.ofNat 400) (room h 50 (by decide)) ^^^ s.s104 ^^^ s.s100 ^^^ s.s90 ^^^ s.s70 ^^^ s.s62 ^^^ s.s58 ^^^ s.s52
  let x51 := word a (i + USize.ofNat 408) (room h 51 (by decide)) ^^^ s.s105 ^^^ s.s101 ^^^ s.s91 ^^^ s.s71 ^^^ s.s63 ^^^ s.s59 ^^^ s.s53
  let x52 := word a (i + USize.ofNat 416) (room h 52 (by decide)) ^^^ s.s106 ^^^ s.s102 ^^^ s.s92 ^^^ s.s72 ^^^ s.s64 ^^^ s.s60 ^^^ s.s54
  let x53 := word a (i + USize.ofNat 424) (room h 53 (by decide)) ^^^ s.s107 ^^^ s.s103 ^^^ s.s93 ^^^ s.s73 ^^^ s.s65 ^^^ s.s61 ^^^ s.s55
  let x54 := word a (i + USize.ofNat 432) (room h 54 (by decide)) ^^^ s.s108 ^^^ s.s104 ^^^ s.s94 ^^^ s.s74 ^^^ s.s66 ^^^ s.s62 ^^^ s.s56
  let x55 := word a (i + USize.ofNat 440) (room h 55 (by decide)) ^^^ s.s109 ^^^ s.s105 ^^^ s.s95 ^^^ s.s75 ^^^ s.s67 ^^^ s.s63 ^^^ s.s57
  let x56 := word a (i + USize.ofNat 448) (room h 56 (by decide)) ^^^ s.s110 ^^^ s.s106 ^^^ s.s96 ^^^ s.s76 ^^^ s.s68 ^^^ s.s64 ^^^ s.s58
  let x57 := word a (i + USize.ofNat 456) (room h 57 (by decide)) ^^^ s.s111 ^^^ s.s107 ^^^ s.s97 ^^^ s.s77 ^^^ s.s69 ^^^ s.s65 ^^^ s.s59
  let x58 := word a (i + USize.ofNat 464) (room h 58 (by decide)) ^^^ s.s108 ^^^ s.s98 ^^^ s.s78 ^^^ s.s70 ^^^ s.s66 ^^^ s.s60
  let x59 := word a (i + USize.ofNat 472) (room h 59 (by decide)) ^^^ s.s109 ^^^ s.s99 ^^^ s.s79 ^^^ s.s71 ^^^ s.s67 ^^^ s.s61
  let x60 := word a (i + USize.ofNat 480) (room h 60 (by decide)) ^^^ s.s110 ^^^ s.s100 ^^^ s.s80 ^^^ s.s72 ^^^ s.s68 ^^^ s.s62
  let x61 := word a (i + USize.ofNat 488) (room h 61 (by decide)) ^^^ s.s111 ^^^ s.s101 ^^^ s.s81 ^^^ s.s73 ^^^ s.s69 ^^^ s.s63
  let x62 := word a (i + USize.ofNat 496) (room h 62 (by decide)) ^^^ s.s102 ^^^ s.s82 ^^^ s.s74 ^^^ s.s70 ^^^ s.s64
  let x63 := word a (i + USize.ofNat 504) (room h 63 (by decide)) ^^^ s.s103 ^^^ s.s83 ^^^ s.s75 ^^^ s.s71 ^^^ s.s65
  let x64 := word a (i + USize.ofNat 512) (room h 64 (by decide)) ^^^ s.s104 ^^^ s.s84 ^^^ s.s76 ^^^ s.s72 ^^^ s.s66
  let x65 := word a (i + USize.ofNat 520) (room h 65 (by decide)) ^^^ s.s105 ^^^ s.s85 ^^^ s.s77 ^^^ s.s73 ^^^ s.s67
  let x66 := word a (i + USize.ofNat 528) (room h 66 (by decide)) ^^^ s.s106 ^^^ s.s86 ^^^ s.s78 ^^^ s.s74 ^^^ s.s68
  let x67 := word a (i + USize.ofNat 536) (room h 67 (by decide)) ^^^ s.s107 ^^^ s.s87 ^^^ s.s79 ^^^ s.s75 ^^^ s.s69
  let x68 := word a (i + USize.ofNat 544) (room h 68 (by decide)) ^^^ s.s108 ^^^ s.s88 ^^^ s.s80 ^^^ s.s76 ^^^ s.s70
  let x69 := word a (i + USize.ofNat 552) (room h 69 (by decide)) ^^^ s.s109 ^^^ s.s89 ^^^ s.s81 ^^^ s.s77 ^^^ s.s71
  let x70 := word a (i + USize.ofNat 560) (room h 70 (by decide)) ^^^ s.s110 ^^^ s.s90 ^^^ s.s82 ^^^ s.s78 ^^^ s.s72
  let x71 := word a (i + USize.ofNat 568) (room h 71 (by decide)) ^^^ s.s111 ^^^ s.s91 ^^^ s.s83 ^^^ s.s79 ^^^ s.s73
  let x72 := word a (i + USize.ofNat 576) (room h 72 (by decide)) ^^^ s.s92 ^^^ s.s84 ^^^ s.s80 ^^^ s.s74
  let x73 := word a (i + USize.ofNat 584) (room h 73 (by decide)) ^^^ s.s93 ^^^ s.s85 ^^^ s.s81 ^^^ s.s75
  let x74 := word a (i + USize.ofNat 592) (room h 74 (by decide)) ^^^ s.s94 ^^^ s.s86 ^^^ s.s82 ^^^ s.s76
  let x75 := word a (i + USize.ofNat 600) (room h 75 (by decide)) ^^^ s.s95 ^^^ s.s87 ^^^ s.s83 ^^^ s.s77
  let x76 := word a (i + USize.ofNat 608) (room h 76 (by decide)) ^^^ s.s96 ^^^ s.s88 ^^^ s.s84 ^^^ s.s78
  let x77 := word a (i + USize.ofNat 616) (room h 77 (by decide)) ^^^ s.s97 ^^^ s.s89 ^^^ s.s85 ^^^ s.s79
  let x78 := word a (i + USize.ofNat 624) (room h 78 (by decide)) ^^^ s.s98 ^^^ s.s90 ^^^ s.s86 ^^^ s.s80
  let x79 := word a (i + USize.ofNat 632) (room h 79 (by decide)) ^^^ s.s99 ^^^ s.s91 ^^^ s.s87 ^^^ s.s81
  let x80 := word a (i + USize.ofNat 640) (room h 80 (by decide)) ^^^ s.s100 ^^^ s.s92 ^^^ s.s88 ^^^ s.s82
  let x81 := word a (i + USize.ofNat 648) (room h 81 (by decide)) ^^^ s.s101 ^^^ s.s93 ^^^ s.s89 ^^^ s.s83
  let x82 := word a (i + USize.ofNat 656) (room h 82 (by decide)) ^^^ s.s102 ^^^ s.s94 ^^^ s.s90 ^^^ s.s84
  let x83 := word a (i + USize.ofNat 664) (room h 83 (by decide)) ^^^ s.s103 ^^^ s.s95 ^^^ s.s91 ^^^ s.s85
  let x84 := word a (i + USize.ofNat 672) (room h 84 (by decide)) ^^^ s.s104 ^^^ s.s96 ^^^ s.s92 ^^^ s.s86
  let x85 := word a (i + USize.ofNat 680) (room h 85 (by decide)) ^^^ s.s105 ^^^ s.s97 ^^^ s.s93 ^^^ s.s87
  let x86 := word a (i + USize.ofNat 688) (room h 86 (by decide)) ^^^ s.s106 ^^^ s.s98 ^^^ s.s94 ^^^ s.s88
  let x87 := word a (i + USize.ofNat 696) (room h 87 (by decide)) ^^^ s.s107 ^^^ s.s99 ^^^ s.s95 ^^^ s.s89
  let x88 := word a (i + USize.ofNat 704) (room h 88 (by decide)) ^^^ s.s108 ^^^ s.s100 ^^^ s.s96 ^^^ s.s90
  let x89 := word a (i + USize.ofNat 712) (room h 89 (by decide)) ^^^ s.s109 ^^^ s.s101 ^^^ s.s97 ^^^ s.s91
  let x90 := word a (i + USize.ofNat 720) (room h 90 (by decide)) ^^^ s.s110 ^^^ s.s102 ^^^ s.s98 ^^^ s.s92
  let x91 := word a (i + USize.ofNat 728) (room h 91 (by decide)) ^^^ s.s111 ^^^ s.s103 ^^^ s.s99 ^^^ s.s93
  let x92 := word a (i + USize.ofNat 736) (room h 92 (by decide)) ^^^ s.s104 ^^^ s.s100 ^^^ s.s94
  let x93 := word a (i + USize.ofNat 744) (room h 93 (by decide)) ^^^ s.s105 ^^^ s.s101 ^^^ s.s95
  let x94 := word a (i + USize.ofNat 752) (room h 94 (by decide)) ^^^ s.s106 ^^^ s.s102 ^^^ s.s96
  let x95 := word a (i + USize.ofNat 760) (room h 95 (by decide)) ^^^ s.s107 ^^^ s.s103 ^^^ s.s97
  let x96 := word a (i + USize.ofNat 768) (room h 96 (by decide)) ^^^ s.s108 ^^^ s.s104 ^^^ s.s98
  let x97 := word a (i + USize.ofNat 776) (room h 97 (by decide)) ^^^ s.s109 ^^^ s.s105 ^^^ s.s99
  let x98 := word a (i + USize.ofNat 784) (room h 98 (by decide)) ^^^ s.s110 ^^^ s.s106 ^^^ s.s100
  let x99 := word a (i + USize.ofNat 792) (room h 99 (by decide)) ^^^ s.s111 ^^^ s.s107 ^^^ s.s101
  let x100 := word a (i + USize.ofNat 800) (room h 100 (by decide)) ^^^ s.s108 ^^^ s.s102
  let x101 := word a (i + USize.ofNat 808) (room h 101 (by decide)) ^^^ s.s109 ^^^ s.s103
  let x102 := word a (i + USize.ofNat 816) (room h 102 (by decide)) ^^^ s.s110 ^^^ s.s104
  let x103 := word a (i + USize.ofNat 824) (room h 103 (by decide)) ^^^ s.s111 ^^^ s.s105
  let x104 := word a (i + USize.ofNat 832) (room h 104 (by decide)) ^^^ s.s106
  let x105 := word a (i + USize.ofNat 840) (room h 105 (by decide)) ^^^ s.s107
  let x106 := word a (i + USize.ofNat 848) (room h 106 (by decide)) ^^^ s.s108
  let x107 := word a (i + USize.ofNat 856) (room h 107 (by decide)) ^^^ s.s109
  let x108 := word a (i + USize.ofNat 864) (room h 108 (by decide)) ^^^ s.s110
  let x109 := word a (i + USize.ofNat 872) (room h 109 (by decide)) ^^^ s.s111
  let x110 := word a (i + USize.ofNat 880) (room h 110 (by decide))
  let x111 := word a (i + USize.ofNat 888) (room h 111 (by decide))
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31,
    x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47,
    x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63,
    x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79,
    x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95,
    x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111⟩

/-- 112 words become 56, with half the distances. -/
@[noinline] def squeeze (s : St) : Half :=
  let y0 := s.s0
  let y1 := s.s1
  let y2 := s.s2
  let y3 := s.s3
  let y4 := s.s4
  let y5 := s.s5
  let y6 := s.s6
  let y7 := s.s7
  let y8 := s.s8
  let y9 := s.s9
  let y10 := s.s10 ^^^ y0
  let y11 := s.s11 ^^^ y1
  let y12 := s.s12 ^^^ y2
  let y13 := s.s13 ^^^ y3 ^^^ y0
  let y14 := s.s14 ^^^ y4 ^^^ y1
  let y15 := s.s15 ^^^ y5 ^^^ y2
  let y16 := s.s16 ^^^ y6 ^^^ y3
  let y17 := s.s17 ^^^ y7 ^^^ y4
  let y18 := s.s18 ^^^ y8 ^^^ y5
  let y19 := s.s19 ^^^ y9 ^^^ y6
  let y20 := s.s20 ^^^ y10 ^^^ y7
  let y21 := s.s21 ^^^ y11 ^^^ y8
  let y22 := s.s22 ^^^ y12 ^^^ y9
  let y23 := s.s23 ^^^ y13 ^^^ y10
  let y24 := s.s24 ^^^ y14 ^^^ y11
  let y25 := s.s25 ^^^ y15 ^^^ y12
  let y26 := s.s26 ^^^ y16 ^^^ y13
  let y27 := s.s27 ^^^ y17 ^^^ y14
  let y28 := s.s28 ^^^ y18 ^^^ y15
  let y29 := s.s29 ^^^ y19 ^^^ y16 ^^^ y0
  let y30 := s.s30 ^^^ y20 ^^^ y17 ^^^ y1
  let y31 := s.s31 ^^^ y21 ^^^ y18 ^^^ y2 ^^^ y0
  let y32 := s.s32 ^^^ y22 ^^^ y19 ^^^ y3 ^^^ y1
  let y33 := s.s33 ^^^ y23 ^^^ y20 ^^^ y4 ^^^ y2
  let y34 := s.s34 ^^^ y24 ^^^ y21 ^^^ y5 ^^^ y3
  let y35 := s.s35 ^^^ y25 ^^^ y22 ^^^ y6 ^^^ y4
  let y36 := s.s36 ^^^ y26 ^^^ y23 ^^^ y7 ^^^ y5 ^^^ y0
  let y37 := s.s37 ^^^ y27 ^^^ y24 ^^^ y8 ^^^ y6 ^^^ y1
  let y38 := s.s38 ^^^ y28 ^^^ y25 ^^^ y9 ^^^ y7 ^^^ y2
  let y39 := s.s39 ^^^ y29 ^^^ y26 ^^^ y10 ^^^ y8 ^^^ y3
  let y40 := s.s40 ^^^ y30 ^^^ y27 ^^^ y11 ^^^ y9 ^^^ y4
  let y41 := s.s41 ^^^ y31 ^^^ y28 ^^^ y12 ^^^ y10 ^^^ y5
  let y42 := s.s42 ^^^ y32 ^^^ y29 ^^^ y13 ^^^ y11 ^^^ y6
  let y43 := s.s43 ^^^ y33 ^^^ y30 ^^^ y14 ^^^ y12 ^^^ y7
  let y44 := s.s44 ^^^ y34 ^^^ y31 ^^^ y15 ^^^ y13 ^^^ y8
  let y45 := s.s45 ^^^ y35 ^^^ y32 ^^^ y16 ^^^ y14 ^^^ y9
  let y46 := s.s46 ^^^ y36 ^^^ y33 ^^^ y17 ^^^ y15 ^^^ y10 ^^^ y0
  let y47 := s.s47 ^^^ y37 ^^^ y34 ^^^ y18 ^^^ y16 ^^^ y11 ^^^ y1
  let y48 := s.s48 ^^^ y38 ^^^ y35 ^^^ y19 ^^^ y17 ^^^ y12 ^^^ y2
  let y49 := s.s49 ^^^ y39 ^^^ y36 ^^^ y20 ^^^ y18 ^^^ y13 ^^^ y3
  let y50 := s.s50 ^^^ y40 ^^^ y37 ^^^ y21 ^^^ y19 ^^^ y14 ^^^ y4 ^^^ y0
  let y51 := s.s51 ^^^ y41 ^^^ y38 ^^^ y22 ^^^ y20 ^^^ y15 ^^^ y5 ^^^ y1
  let y52 := s.s52 ^^^ y42 ^^^ y39 ^^^ y23 ^^^ y21 ^^^ y16 ^^^ y6 ^^^ y2 ^^^ y0
  let y53 := s.s53 ^^^ y43 ^^^ y40 ^^^ y24 ^^^ y22 ^^^ y17 ^^^ y7 ^^^ y3 ^^^ y1
  let y54 := s.s54 ^^^ y44 ^^^ y41 ^^^ y25 ^^^ y23 ^^^ y18 ^^^ y8 ^^^ y4 ^^^ y2
  let y55 := s.s55 ^^^ y45 ^^^ y42 ^^^ y26 ^^^ y24 ^^^ y19 ^^^ y9 ^^^ y5 ^^^ y3 ^^^ y0
  let z0 := s.s56 ^^^ y46 ^^^ y43 ^^^ y27 ^^^ y25 ^^^ y20 ^^^ y10 ^^^ y6 ^^^ y4 ^^^ y1
  let z1 := s.s57 ^^^ y47 ^^^ y44 ^^^ y28 ^^^ y26 ^^^ y21 ^^^ y11 ^^^ y7 ^^^ y5 ^^^ y2
  let z2 := s.s58 ^^^ y48 ^^^ y45 ^^^ y29 ^^^ y27 ^^^ y22 ^^^ y12 ^^^ y8 ^^^ y6 ^^^ y3
  let z3 := s.s59 ^^^ y49 ^^^ y46 ^^^ y30 ^^^ y28 ^^^ y23 ^^^ y13 ^^^ y9 ^^^ y7 ^^^ y4
  let z4 := s.s60 ^^^ y50 ^^^ y47 ^^^ y31 ^^^ y29 ^^^ y24 ^^^ y14 ^^^ y10 ^^^ y8 ^^^ y5
  let z5 := s.s61 ^^^ y51 ^^^ y48 ^^^ y32 ^^^ y30 ^^^ y25 ^^^ y15 ^^^ y11 ^^^ y9 ^^^ y6
  let z6 := s.s62 ^^^ y52 ^^^ y49 ^^^ y33 ^^^ y31 ^^^ y26 ^^^ y16 ^^^ y12 ^^^ y10 ^^^ y7
  let z7 := s.s63 ^^^ y53 ^^^ y50 ^^^ y34 ^^^ y32 ^^^ y27 ^^^ y17 ^^^ y13 ^^^ y11 ^^^ y8
  let z8 := s.s64 ^^^ y54 ^^^ y51 ^^^ y35 ^^^ y33 ^^^ y28 ^^^ y18 ^^^ y14 ^^^ y12 ^^^ y9
  let z9 := s.s65 ^^^ y55 ^^^ y52 ^^^ y36 ^^^ y34 ^^^ y29 ^^^ y19 ^^^ y15 ^^^ y13 ^^^ y10
  let z10 := s.s66 ^^^ y53 ^^^ y37 ^^^ y35 ^^^ y30 ^^^ y20 ^^^ y16 ^^^ y14 ^^^ y11
  let z11 := s.s67 ^^^ y54 ^^^ y38 ^^^ y36 ^^^ y31 ^^^ y21 ^^^ y17 ^^^ y15 ^^^ y12
  let z12 := s.s68 ^^^ y55 ^^^ y39 ^^^ y37 ^^^ y32 ^^^ y22 ^^^ y18 ^^^ y16 ^^^ y13
  let z13 := s.s69 ^^^ y40 ^^^ y38 ^^^ y33 ^^^ y23 ^^^ y19 ^^^ y17 ^^^ y14
  let z14 := s.s70 ^^^ y41 ^^^ y39 ^^^ y34 ^^^ y24 ^^^ y20 ^^^ y18 ^^^ y15
  let z15 := s.s71 ^^^ y42 ^^^ y40 ^^^ y35 ^^^ y25 ^^^ y21 ^^^ y19 ^^^ y16
  let z16 := s.s72 ^^^ y43 ^^^ y41 ^^^ y36 ^^^ y26 ^^^ y22 ^^^ y20 ^^^ y17
  let z17 := s.s73 ^^^ y44 ^^^ y42 ^^^ y37 ^^^ y27 ^^^ y23 ^^^ y21 ^^^ y18
  let z18 := s.s74 ^^^ y45 ^^^ y43 ^^^ y38 ^^^ y28 ^^^ y24 ^^^ y22 ^^^ y19
  let z19 := s.s75 ^^^ y46 ^^^ y44 ^^^ y39 ^^^ y29 ^^^ y25 ^^^ y23 ^^^ y20
  let z20 := s.s76 ^^^ y47 ^^^ y45 ^^^ y40 ^^^ y30 ^^^ y26 ^^^ y24 ^^^ y21
  let z21 := s.s77 ^^^ y48 ^^^ y46 ^^^ y41 ^^^ y31 ^^^ y27 ^^^ y25 ^^^ y22
  let z22 := s.s78 ^^^ y49 ^^^ y47 ^^^ y42 ^^^ y32 ^^^ y28 ^^^ y26 ^^^ y23
  let z23 := s.s79 ^^^ y50 ^^^ y48 ^^^ y43 ^^^ y33 ^^^ y29 ^^^ y27 ^^^ y24
  let z24 := s.s80 ^^^ y51 ^^^ y49 ^^^ y44 ^^^ y34 ^^^ y30 ^^^ y28 ^^^ y25
  let z25 := s.s81 ^^^ y52 ^^^ y50 ^^^ y45 ^^^ y35 ^^^ y31 ^^^ y29 ^^^ y26
  let z26 := s.s82 ^^^ y53 ^^^ y51 ^^^ y46 ^^^ y36 ^^^ y32 ^^^ y30 ^^^ y27
  let z27 := s.s83 ^^^ y54 ^^^ y52 ^^^ y47 ^^^ y37 ^^^ y33 ^^^ y31 ^^^ y28
  let z28 := s.s84 ^^^ y55 ^^^ y53 ^^^ y48 ^^^ y38 ^^^ y34 ^^^ y32 ^^^ y29
  let z29 := s.s85 ^^^ y54 ^^^ y49 ^^^ y39 ^^^ y35 ^^^ y33 ^^^ y30
  let z30 := s.s86 ^^^ y55 ^^^ y50 ^^^ y40 ^^^ y36 ^^^ y34 ^^^ y31
  let z31 := s.s87 ^^^ y51 ^^^ y41 ^^^ y37 ^^^ y35 ^^^ y32
  let z32 := s.s88 ^^^ y52 ^^^ y42 ^^^ y38 ^^^ y36 ^^^ y33
  let z33 := s.s89 ^^^ y53 ^^^ y43 ^^^ y39 ^^^ y37 ^^^ y34
  let z34 := s.s90 ^^^ y54 ^^^ y44 ^^^ y40 ^^^ y38 ^^^ y35
  let z35 := s.s91 ^^^ y55 ^^^ y45 ^^^ y41 ^^^ y39 ^^^ y36
  let z36 := s.s92 ^^^ y46 ^^^ y42 ^^^ y40 ^^^ y37
  let z37 := s.s93 ^^^ y47 ^^^ y43 ^^^ y41 ^^^ y38
  let z38 := s.s94 ^^^ y48 ^^^ y44 ^^^ y42 ^^^ y39
  let z39 := s.s95 ^^^ y49 ^^^ y45 ^^^ y43 ^^^ y40
  let z40 := s.s96 ^^^ y50 ^^^ y46 ^^^ y44 ^^^ y41
  let z41 := s.s97 ^^^ y51 ^^^ y47 ^^^ y45 ^^^ y42
  let z42 := s.s98 ^^^ y52 ^^^ y48 ^^^ y46 ^^^ y43
  let z43 := s.s99 ^^^ y53 ^^^ y49 ^^^ y47 ^^^ y44
  let z44 := s.s100 ^^^ y54 ^^^ y50 ^^^ y48 ^^^ y45
  let z45 := s.s101 ^^^ y55 ^^^ y51 ^^^ y49 ^^^ y46
  let z46 := s.s102 ^^^ y52 ^^^ y50 ^^^ y47
  let z47 := s.s103 ^^^ y53 ^^^ y51 ^^^ y48
  let z48 := s.s104 ^^^ y54 ^^^ y52 ^^^ y49
  let z49 := s.s105 ^^^ y55 ^^^ y53 ^^^ y50
  let z50 := s.s106 ^^^ y54 ^^^ y51
  let z51 := s.s107 ^^^ y55 ^^^ y52
  let z52 := s.s108 ^^^ y53
  let z53 := s.s109 ^^^ y54
  let z54 := s.s110 ^^^ y55
  let z55 := s.s111
  ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13,
    z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27,
    z28, z29, z30, z31, z32, z33, z34, z35, z36, z37, z38, z39, z40, z41,
    z42, z43, z44, z45, z46, z47, z48, z49, z50, z51, z52, z53, z54, z55⟩

/-- The remainder of 56 words, by look-ups. -/
@[noinline] def chain {p : UInt32} (t : Table p) (z : Half) : UInt64 :=
  let c := slice t z.z0
  let c := slice t (c ^^^ z.z1)
  let c := slice t (c ^^^ z.z2)
  let c := slice t (c ^^^ z.z3)
  let c := slice t (c ^^^ z.z4)
  let c := slice t (c ^^^ z.z5)
  let c := slice t (c ^^^ z.z6)
  let c := slice t (c ^^^ z.z7)
  let c := slice t (c ^^^ z.z8)
  let c := slice t (c ^^^ z.z9)
  let c := slice t (c ^^^ z.z10)
  let c := slice t (c ^^^ z.z11)
  let c := slice t (c ^^^ z.z12)
  let c := slice t (c ^^^ z.z13)
  let c := slice t (c ^^^ z.z14)
  let c := slice t (c ^^^ z.z15)
  let c := slice t (c ^^^ z.z16)
  let c := slice t (c ^^^ z.z17)
  let c := slice t (c ^^^ z.z18)
  let c := slice t (c ^^^ z.z19)
  let c := slice t (c ^^^ z.z20)
  let c := slice t (c ^^^ z.z21)
  let c := slice t (c ^^^ z.z22)
  let c := slice t (c ^^^ z.z23)
  let c := slice t (c ^^^ z.z24)
  let c := slice t (c ^^^ z.z25)
  let c := slice t (c ^^^ z.z26)
  let c := slice t (c ^^^ z.z27)
  let c := slice t (c ^^^ z.z28)
  let c := slice t (c ^^^ z.z29)
  let c := slice t (c ^^^ z.z30)
  let c := slice t (c ^^^ z.z31)
  let c := slice t (c ^^^ z.z32)
  let c := slice t (c ^^^ z.z33)
  let c := slice t (c ^^^ z.z34)
  let c := slice t (c ^^^ z.z35)
  let c := slice t (c ^^^ z.z36)
  let c := slice t (c ^^^ z.z37)
  let c := slice t (c ^^^ z.z38)
  let c := slice t (c ^^^ z.z39)
  let c := slice t (c ^^^ z.z40)
  let c := slice t (c ^^^ z.z41)
  let c := slice t (c ^^^ z.z42)
  let c := slice t (c ^^^ z.z43)
  let c := slice t (c ^^^ z.z44)
  let c := slice t (c ^^^ z.z45)
  let c := slice t (c ^^^ z.z46)
  let c := slice t (c ^^^ z.z47)
  let c := slice t (c ^^^ z.z48)
  let c := slice t (c ^^^ z.z49)
  let c := slice t (c ^^^ z.z50)
  let c := slice t (c ^^^ z.z51)
  let c := slice t (c ^^^ z.z52)
  let c := slice t (c ^^^ z.z53)
  let c := slice t (c ^^^ z.z54)
  slice t (c ^^^ z.z55)

/-! ## The code moves words -/

/-- The distances, in words. Halving them gives distances again: squaring a polynomial doubles its exponents. -/
def far : List Nat := [20, 26, 58, 62, 72, 92, 100, 104, 110]
def near : List Nat := [10, 13, 29, 31, 36, 46, 50, 52, 55]

theorem far_le : ∀ e ∈ far, 0 < e ∧ e ≤ 111 := by decide
theorem near_le : ∀ e ∈ near, 0 < e ∧ e ≤ 56 := by decide

theorem acc_filter (E : List Nat) (c : Nat → Bool) (m : UInt64) (f : Nat → UInt64) :
    acc E m (fun e => cond (c e) (f e) 0) = acc (E.filter c) m f := by
  induction E generalizing m with
  | nil => rfl
  | cons e E ih =>
    rw [acc_cons, ih, List.filter_cons]
    cases c e
    · show acc _ (m ^^^ 0) f = _; rw [UInt64.xor_zero]; rfl
    · rfl

theorem V_eq (E : List Nat) (hE : ∀ e ∈ E, 0 < e) (M : Nat → UInt64) (q : Nat) :
    V E M q = acc (E.filter (Nat.ble · q)) (M q) (fun e => V E M (q - e)) := by
  rw [← acc_filter]
  refine (X_above E hE M q q (Nat.le_refl _)).trans (acc_congr _ _ _ _ fun e he => ?_)
  have := hE e he
  rw [show Nat.blt q (q + e) = true by simp only [Nat.blt, Nat.ble_eq]; omega, Bool.and_true]

theorem X_eq (E : List Nat) (hE : ∀ e ∈ E, 0 < e) (M : Nat → UInt64) (s j : Nat) (h : ∀ e ∈ E, e ≤ s) :
    X E M s (s + j) = acc (E.filter (Nat.blt j)) (M (s + j)) (fun e => V E M (s + j - e)) := by
  rw [← acc_filter]
  refine (X_above E hE M s (s + j) (Nat.le_add_right _ _)).trans (acc_congr _ _ _ _ fun e he => ?_)
  have := h e he
  have : (Nat.ble e (s + j) && Nat.blt (s + j) (s + e)) = Nat.blt j e := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true]; simp only [Nat.blt, Nat.ble_eq]; omega
  rw [this]

theorem next {M : Nat → UInt64} (b k : Nat) (hk : 111 ≤ k) {w x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt64} (hw : w = M (b + k))
    (h1 : x1 = V far M (b + (k - 20))) (h2 : x2 = V far M (b + (k - 26))) (h3 : x3 = V far M (b + (k - 58)))
    (h4 : x4 = V far M (b + (k - 62))) (h5 : x5 = V far M (b + (k - 72))) (h6 : x6 = V far M (b + (k - 92)))
    (h7 : x7 = V far M (b + (k - 100))) (h8 : x8 = V far M (b + (k - 104))) (h9 : x9 = V far M (b + (k - 110))) :
    w ^^^ x1 ^^^ x2 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x6 ^^^ x7 ^^^ x8 ^^^ x9 = V far M (b + k) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  show acc far w (fun e => V far M (b + (k - e))) = _
  rw [V_eq far (fun e he => (far_le e he).1), hw,
    List.filter_eq_self.mpr fun e he => by have := far_le e he; simp only [Nat.ble_eq]; omega]
  exact acc_congr _ _ _ _ fun e he => by have := far_le e he; rw [show b + (k - e) = b + k - e by omega]

theorem last {M : Nat → UInt64} (b j : Nat) (D : List Nat) (hD : far.filter (Nat.blt j) = D) {w : UInt64} (hw : w = M (b + (112 + j))) :
    acc D w (fun e => V far M (b + (112 + j - e))) = X far M (b + 112) (b + (112 + j)) := by
  subst hD
  rw [← Nat.add_assoc, X_eq far (fun e he => (far_le e he).1) M (b + 112) j fun e he => by have := far_le e he; omega, hw,
    ← Nat.add_assoc]
  exact acc_congr _ _ _ _ fun e he => by
    have := far_le e (List.mem_filter.mp he).1; rw [show b + (112 + j - e) = b + 112 + j - e by omega]

theorem near_low (f : Nat → UInt64) (j : Nat) (D : List Nat) (hD : near.filter (Nat.ble · j) = D) :
    acc D (f j) (fun e => V near f (j - e)) = V near f j :=
  hD ▸ (V_eq near (fun e he => (near_le e he).1) f j).symm

theorem xor_congr {x x' y y' : UInt64} (h : x = x') (k : y = y') : x ^^^ y = x' ^^^ y' := by rw [h, k]

theorem near_high (f : Nat → UInt64) (j : Nat) (D : List Nat) (hD : near.filter (Nat.blt j) = D) :
    acc D (f (56 + j)) (fun e => V near f (56 + j - e)) = X near f 56 (56 + j) :=
  hD ▸ (X_eq near (fun e he => (near_le e he).1) f 56 j fun e he => by have := near_le e he; omega).symm

theorem slice_next {p : UInt32} (t : Table p) (f : Nat → UInt64) (j : Nat) :
    slice t (R p.toUInt64 f j ^^^ f j) = R p.toUInt64 f (j + 1) := slice_eq t _

theorem slice_first {p : UInt32} (t : Table p) (f : Nat → UInt64) : slice t (f 0) = R p.toUInt64 f 1 := by
  rw [slice_eq, R, R, UInt64.zero_xor]

theorem St.congr {f : Nat → UInt64}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
    s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
    s32 s33 s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47
    s48 s49 s50 s51 s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62 s63
    s64 s65 s66 s67 s68 s69 s70 s71 s72 s73 s74 s75 s76 s77 s78 s79
    s80 s81 s82 s83 s84 s85 s86 s87 s88 s89 s90 s91 s92 s93 s94 s95
    s96 s97 s98 s99 s100 s101 s102 s103 s104 s105 s106 s107 s108 s109 s110 s111 : UInt64}
    (h0 : s0 = f 0) (h1 : s1 = f 1) (h2 : s2 = f 2) (h3 : s3 = f 3) (h4 : s4 = f 4) (h5 : s5 = f 5) (h6 : s6 = f 6) (h7 : s7 = f 7)
    (h8 : s8 = f 8) (h9 : s9 = f 9) (h10 : s10 = f 10) (h11 : s11 = f 11) (h12 : s12 = f 12) (h13 : s13 = f 13) (h14 : s14 = f 14) (h15 : s15 = f 15)
    (h16 : s16 = f 16) (h17 : s17 = f 17) (h18 : s18 = f 18) (h19 : s19 = f 19) (h20 : s20 = f 20) (h21 : s21 = f 21) (h22 : s22 = f 22) (h23 : s23 = f 23)
    (h24 : s24 = f 24) (h25 : s25 = f 25) (h26 : s26 = f 26) (h27 : s27 = f 27) (h28 : s28 = f 28) (h29 : s29 = f 29) (h30 : s30 = f 30) (h31 : s31 = f 31)
    (h32 : s32 = f 32) (h33 : s33 = f 33) (h34 : s34 = f 34) (h35 : s35 = f 35) (h36 : s36 = f 36) (h37 : s37 = f 37) (h38 : s38 = f 38) (h39 : s39 = f 39)
    (h40 : s40 = f 40) (h41 : s41 = f 41) (h42 : s42 = f 42) (h43 : s43 = f 43) (h44 : s44 = f 44) (h45 : s45 = f 45) (h46 : s46 = f 46) (h47 : s47 = f 47)
    (h48 : s48 = f 48) (h49 : s49 = f 49) (h50 : s50 = f 50) (h51 : s51 = f 51) (h52 : s52 = f 52) (h53 : s53 = f 53) (h54 : s54 = f 54) (h55 : s55 = f 55)
    (h56 : s56 = f 56) (h57 : s57 = f 57) (h58 : s58 = f 58) (h59 : s59 = f 59) (h60 : s60 = f 60) (h61 : s61 = f 61) (h62 : s62 = f 62) (h63 : s63 = f 63)
    (h64 : s64 = f 64) (h65 : s65 = f 65) (h66 : s66 = f 66) (h67 : s67 = f 67) (h68 : s68 = f 68) (h69 : s69 = f 69) (h70 : s70 = f 70) (h71 : s71 = f 71)
    (h72 : s72 = f 72) (h73 : s73 = f 73) (h74 : s74 = f 74) (h75 : s75 = f 75) (h76 : s76 = f 76) (h77 : s77 = f 77) (h78 : s78 = f 78) (h79 : s79 = f 79)
    (h80 : s80 = f 80) (h81 : s81 = f 81) (h82 : s82 = f 82) (h83 : s83 = f 83) (h84 : s84 = f 84) (h85 : s85 = f 85) (h86 : s86 = f 86) (h87 : s87 = f 87)
    (h88 : s88 = f 88) (h89 : s89 = f 89) (h90 : s90 = f 90) (h91 : s91 = f 91) (h92 : s92 = f 92) (h93 : s93 = f 93) (h94 : s94 = f 94) (h95 : s95 = f 95)
    (h96 : s96 = f 96) (h97 : s97 = f 97) (h98 : s98 = f 98) (h99 : s99 = f 99) (h100 : s100 = f 100) (h101 : s101 = f 101) (h102 : s102 = f 102) (h103 : s103 = f 103)
    (h104 : s104 = f 104) (h105 : s105 = f 105) (h106 : s106 = f 106) (h107 : s107 = f 107) (h108 : s108 = f 108) (h109 : s109 = f 109) (h110 : s110 = f 110) (h111 : s111 = f 111) :
    St.mk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
    s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
    s32 s33 s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47
    s48 s49 s50 s51 s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62 s63
    s64 s65 s66 s67 s68 s69 s70 s71 s72 s73 s74 s75 s76 s77 s78 s79
    s80 s81 s82 s83 s84 s85 s86 s87 s88 s89 s90 s91 s92 s93 s94 s95
    s96 s97 s98 s99 s100 s101 s102 s103 s104 s105 s106 s107 s108 s109 s110 s111 = St.of f := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  subst h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
  subst h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
  subst h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79
  subst h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95
  subst h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111
  rfl

theorem Half.congr {f : Nat → UInt64}
    {z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15
    z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31
    z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 z42 z43 z44 z45 z46 z47
    z48 z49 z50 z51 z52 z53 z54 z55 : UInt64}
    (h0 : z0 = f 0) (h1 : z1 = f 1) (h2 : z2 = f 2) (h3 : z3 = f 3) (h4 : z4 = f 4) (h5 : z5 = f 5) (h6 : z6 = f 6) (h7 : z7 = f 7)
    (h8 : z8 = f 8) (h9 : z9 = f 9) (h10 : z10 = f 10) (h11 : z11 = f 11) (h12 : z12 = f 12) (h13 : z13 = f 13) (h14 : z14 = f 14) (h15 : z15 = f 15)
    (h16 : z16 = f 16) (h17 : z17 = f 17) (h18 : z18 = f 18) (h19 : z19 = f 19) (h20 : z20 = f 20) (h21 : z21 = f 21) (h22 : z22 = f 22) (h23 : z23 = f 23)
    (h24 : z24 = f 24) (h25 : z25 = f 25) (h26 : z26 = f 26) (h27 : z27 = f 27) (h28 : z28 = f 28) (h29 : z29 = f 29) (h30 : z30 = f 30) (h31 : z31 = f 31)
    (h32 : z32 = f 32) (h33 : z33 = f 33) (h34 : z34 = f 34) (h35 : z35 = f 35) (h36 : z36 = f 36) (h37 : z37 = f 37) (h38 : z38 = f 38) (h39 : z39 = f 39)
    (h40 : z40 = f 40) (h41 : z41 = f 41) (h42 : z42 = f 42) (h43 : z43 = f 43) (h44 : z44 = f 44) (h45 : z45 = f 45) (h46 : z46 = f 46) (h47 : z47 = f 47)
    (h48 : z48 = f 48) (h49 : z49 = f 49) (h50 : z50 = f 50) (h51 : z51 = f 51) (h52 : z52 = f 52) (h53 : z53 = f 53) (h54 : z54 = f 54) (h55 : z55 = f 55) :
    Half.mk z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15
    z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31
    z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 z42 z43 z44 z45 z46 z47
    z48 z49 z50 z51 z52 z53 z54 z55 = Half.of f := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  subst h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
  subst h48 h49 h50 h51 h52 h53 h54 h55
  rfl

theorem step_eq (st : UInt64) {a : ByteArray} {i : USize} (h : Fits a i 896) (b : Nat) (hb : i.toNat = 8 * b) :
    step a i h (St.of fun j => V far (msg a st) (b + j)) = St.of fun j => V far (msg a st) (b + (112 + j)) := by
  unfold step
  extract_lets n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15
    n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30 n31
    n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45 n46 n47
    n48 n49 n50 n51 n52 n53 n54 n55 n56 n57 n58 n59 n60 n61 n62 n63
    n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79
    n80 n81 n82 n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95
    n96 n97 n98 n99 n100 n101 n102 n103 n104 n105 n106 n107 n108 n109 n110 n111
  have h0 : n0 = V far (msg a st) (b + 112) := next b 112 (by decide) (word_msg st h b hb 0 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 : n1 = V far (msg a st) (b + 113) := next b 113 (by decide) (word_msg st h b hb 1 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 : n2 = V far (msg a st) (b + 114) := next b 114 (by decide) (word_msg st h b hb 2 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h3 : n3 = V far (msg a st) (b + 115) := next b 115 (by decide) (word_msg st h b hb 3 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h4 : n4 = V far (msg a st) (b + 116) := next b 116 (by decide) (word_msg st h b hb 4 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h5 : n5 = V far (msg a st) (b + 117) := next b 117 (by decide) (word_msg st h b hb 5 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h6 : n6 = V far (msg a st) (b + 118) := next b 118 (by decide) (word_msg st h b hb 6 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h7 : n7 = V far (msg a st) (b + 119) := next b 119 (by decide) (word_msg st h b hb 7 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h8 : n8 = V far (msg a st) (b + 120) := next b 120 (by decide) (word_msg st h b hb 8 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h9 : n9 = V far (msg a st) (b + 121) := next b 121 (by decide) (word_msg st h b hb 9 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h10 : n10 = V far (msg a st) (b + 122) := next b 122 (by decide) (word_msg st h b hb 10 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h11 : n11 = V far (msg a st) (b + 123) := next b 123 (by decide) (word_msg st h b hb 11 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h12 : n12 = V far (msg a st) (b + 124) := next b 124 (by decide) (word_msg st h b hb 12 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h13 : n13 = V far (msg a st) (b + 125) := next b 125 (by decide) (word_msg st h b hb 13 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h14 : n14 = V far (msg a st) (b + 126) := next b 126 (by decide) (word_msg st h b hb 14 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h15 : n15 = V far (msg a st) (b + 127) := next b 127 (by decide) (word_msg st h b hb 15 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h16 : n16 = V far (msg a st) (b + 128) := next b 128 (by decide) (word_msg st h b hb 16 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h17 : n17 = V far (msg a st) (b + 129) := next b 129 (by decide) (word_msg st h b hb 17 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h18 : n18 = V far (msg a st) (b + 130) := next b 130 (by decide) (word_msg st h b hb 18 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h19 : n19 = V far (msg a st) (b + 131) := next b 131 (by decide) (word_msg st h b hb 19 (by decide)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h20 : n20 = V far (msg a st) (b + 132) := next b 132 (by decide) (word_msg st h b hb 20 (by decide)) h0 rfl rfl rfl rfl rfl rfl rfl rfl
  have h21 : n21 = V far (msg a st) (b + 133) := next b 133 (by decide) (word_msg st h b hb 21 (by decide)) h1 rfl rfl rfl rfl rfl rfl rfl rfl
  have h22 : n22 = V far (msg a st) (b + 134) := next b 134 (by decide) (word_msg st h b hb 22 (by decide)) h2 rfl rfl rfl rfl rfl rfl rfl rfl
  have h23 : n23 = V far (msg a st) (b + 135) := next b 135 (by decide) (word_msg st h b hb 23 (by decide)) h3 rfl rfl rfl rfl rfl rfl rfl rfl
  have h24 : n24 = V far (msg a st) (b + 136) := next b 136 (by decide) (word_msg st h b hb 24 (by decide)) h4 rfl rfl rfl rfl rfl rfl rfl rfl
  have h25 : n25 = V far (msg a st) (b + 137) := next b 137 (by decide) (word_msg st h b hb 25 (by decide)) h5 rfl rfl rfl rfl rfl rfl rfl rfl
  have h26 : n26 = V far (msg a st) (b + 138) := next b 138 (by decide) (word_msg st h b hb 26 (by decide)) h6 h0 rfl rfl rfl rfl rfl rfl rfl
  have h27 : n27 = V far (msg a st) (b + 139) := next b 139 (by decide) (word_msg st h b hb 27 (by decide)) h7 h1 rfl rfl rfl rfl rfl rfl rfl
  have h28 : n28 = V far (msg a st) (b + 140) := next b 140 (by decide) (word_msg st h b hb 28 (by decide)) h8 h2 rfl rfl rfl rfl rfl rfl rfl
  have h29 : n29 = V far (msg a st) (b + 141) := next b 141 (by decide) (word_msg st h b hb 29 (by decide)) h9 h3 rfl rfl rfl rfl rfl rfl rfl
  have h30 : n30 = V far (msg a st) (b + 142) := next b 142 (by decide) (word_msg st h b hb 30 (by decide)) h10 h4 rfl rfl rfl rfl rfl rfl rfl
  have h31 : n31 = V far (msg a st) (b + 143) := next b 143 (by decide) (word_msg st h b hb 31 (by decide)) h11 h5 rfl rfl rfl rfl rfl rfl rfl
  have h32 : n32 = V far (msg a st) (b + 144) := next b 144 (by decide) (word_msg st h b hb 32 (by decide)) h12 h6 rfl rfl rfl rfl rfl rfl rfl
  have h33 : n33 = V far (msg a st) (b + 145) := next b 145 (by decide) (word_msg st h b hb 33 (by decide)) h13 h7 rfl rfl rfl rfl rfl rfl rfl
  have h34 : n34 = V far (msg a st) (b + 146) := next b 146 (by decide) (word_msg st h b hb 34 (by decide)) h14 h8 rfl rfl rfl rfl rfl rfl rfl
  have h35 : n35 = V far (msg a st) (b + 147) := next b 147 (by decide) (word_msg st h b hb 35 (by decide)) h15 h9 rfl rfl rfl rfl rfl rfl rfl
  have h36 : n36 = V far (msg a st) (b + 148) := next b 148 (by decide) (word_msg st h b hb 36 (by decide)) h16 h10 rfl rfl rfl rfl rfl rfl rfl
  have h37 : n37 = V far (msg a st) (b + 149) := next b 149 (by decide) (word_msg st h b hb 37 (by decide)) h17 h11 rfl rfl rfl rfl rfl rfl rfl
  have h38 : n38 = V far (msg a st) (b + 150) := next b 150 (by decide) (word_msg st h b hb 38 (by decide)) h18 h12 rfl rfl rfl rfl rfl rfl rfl
  have h39 : n39 = V far (msg a st) (b + 151) := next b 151 (by decide) (word_msg st h b hb 39 (by decide)) h19 h13 rfl rfl rfl rfl rfl rfl rfl
  have h40 : n40 = V far (msg a st) (b + 152) := next b 152 (by decide) (word_msg st h b hb 40 (by decide)) h20 h14 rfl rfl rfl rfl rfl rfl rfl
  have h41 : n41 = V far (msg a st) (b + 153) := next b 153 (by decide) (word_msg st h b hb 41 (by decide)) h21 h15 rfl rfl rfl rfl rfl rfl rfl
  have h42 : n42 = V far (msg a st) (b + 154) := next b 154 (by decide) (word_msg st h b hb 42 (by decide)) h22 h16 rfl rfl rfl rfl rfl rfl rfl
  have h43 : n43 = V far (msg a st) (b + 155) := next b 155 (by decide) (word_msg st h b hb 43 (by decide)) h23 h17 rfl rfl rfl rfl rfl rfl rfl
  have h44 : n44 = V far (msg a st) (b + 156) := next b 156 (by decide) (word_msg st h b hb 44 (by decide)) h24 h18 rfl rfl rfl rfl rfl rfl rfl
  have h45 : n45 = V far (msg a st) (b + 157) := next b 157 (by decide) (word_msg st h b hb 45 (by decide)) h25 h19 rfl rfl rfl rfl rfl rfl rfl
  have h46 : n46 = V far (msg a st) (b + 158) := next b 158 (by decide) (word_msg st h b hb 46 (by decide)) h26 h20 rfl rfl rfl rfl rfl rfl rfl
  have h47 : n47 = V far (msg a st) (b + 159) := next b 159 (by decide) (word_msg st h b hb 47 (by decide)) h27 h21 rfl rfl rfl rfl rfl rfl rfl
  have h48 : n48 = V far (msg a st) (b + 160) := next b 160 (by decide) (word_msg st h b hb 48 (by decide)) h28 h22 rfl rfl rfl rfl rfl rfl rfl
  have h49 : n49 = V far (msg a st) (b + 161) := next b 161 (by decide) (word_msg st h b hb 49 (by decide)) h29 h23 rfl rfl rfl rfl rfl rfl rfl
  have h50 : n50 = V far (msg a st) (b + 162) := next b 162 (by decide) (word_msg st h b hb 50 (by decide)) h30 h24 rfl rfl rfl rfl rfl rfl rfl
  have h51 : n51 = V far (msg a st) (b + 163) := next b 163 (by decide) (word_msg st h b hb 51 (by decide)) h31 h25 rfl rfl rfl rfl rfl rfl rfl
  have h52 : n52 = V far (msg a st) (b + 164) := next b 164 (by decide) (word_msg st h b hb 52 (by decide)) h32 h26 rfl rfl rfl rfl rfl rfl rfl
  have h53 : n53 = V far (msg a st) (b + 165) := next b 165 (by decide) (word_msg st h b hb 53 (by decide)) h33 h27 rfl rfl rfl rfl rfl rfl rfl
  have h54 : n54 = V far (msg a st) (b + 166) := next b 166 (by decide) (word_msg st h b hb 54 (by decide)) h34 h28 rfl rfl rfl rfl rfl rfl rfl
  have h55 : n55 = V far (msg a st) (b + 167) := next b 167 (by decide) (word_msg st h b hb 55 (by decide)) h35 h29 rfl rfl rfl rfl rfl rfl rfl
  have h56 : n56 = V far (msg a st) (b + 168) := next b 168 (by decide) (word_msg st h b hb 56 (by decide)) h36 h30 rfl rfl rfl rfl rfl rfl rfl
  have h57 : n57 = V far (msg a st) (b + 169) := next b 169 (by decide) (word_msg st h b hb 57 (by decide)) h37 h31 rfl rfl rfl rfl rfl rfl rfl
  have h58 : n58 = V far (msg a st) (b + 170) := next b 170 (by decide) (word_msg st h b hb 58 (by decide)) h38 h32 h0 rfl rfl rfl rfl rfl rfl
  have h59 : n59 = V far (msg a st) (b + 171) := next b 171 (by decide) (word_msg st h b hb 59 (by decide)) h39 h33 h1 rfl rfl rfl rfl rfl rfl
  have h60 : n60 = V far (msg a st) (b + 172) := next b 172 (by decide) (word_msg st h b hb 60 (by decide)) h40 h34 h2 rfl rfl rfl rfl rfl rfl
  have h61 : n61 = V far (msg a st) (b + 173) := next b 173 (by decide) (word_msg st h b hb 61 (by decide)) h41 h35 h3 rfl rfl rfl rfl rfl rfl
  have h62 : n62 = V far (msg a st) (b + 174) := next b 174 (by decide) (word_msg st h b hb 62 (by decide)) h42 h36 h4 h0 rfl rfl rfl rfl rfl
  have h63 : n63 = V far (msg a st) (b + 175) := next b 175 (by decide) (word_msg st h b hb 63 (by decide)) h43 h37 h5 h1 rfl rfl rfl rfl rfl
  have h64 : n64 = V far (msg a st) (b + 176) := next b 176 (by decide) (word_msg st h b hb 64 (by decide)) h44 h38 h6 h2 rfl rfl rfl rfl rfl
  have h65 : n65 = V far (msg a st) (b + 177) := next b 177 (by decide) (word_msg st h b hb 65 (by decide)) h45 h39 h7 h3 rfl rfl rfl rfl rfl
  have h66 : n66 = V far (msg a st) (b + 178) := next b 178 (by decide) (word_msg st h b hb 66 (by decide)) h46 h40 h8 h4 rfl rfl rfl rfl rfl
  have h67 : n67 = V far (msg a st) (b + 179) := next b 179 (by decide) (word_msg st h b hb 67 (by decide)) h47 h41 h9 h5 rfl rfl rfl rfl rfl
  have h68 : n68 = V far (msg a st) (b + 180) := next b 180 (by decide) (word_msg st h b hb 68 (by decide)) h48 h42 h10 h6 rfl rfl rfl rfl rfl
  have h69 : n69 = V far (msg a st) (b + 181) := next b 181 (by decide) (word_msg st h b hb 69 (by decide)) h49 h43 h11 h7 rfl rfl rfl rfl rfl
  have h70 : n70 = V far (msg a st) (b + 182) := next b 182 (by decide) (word_msg st h b hb 70 (by decide)) h50 h44 h12 h8 rfl rfl rfl rfl rfl
  have h71 : n71 = V far (msg a st) (b + 183) := next b 183 (by decide) (word_msg st h b hb 71 (by decide)) h51 h45 h13 h9 rfl rfl rfl rfl rfl
  have h72 : n72 = V far (msg a st) (b + 184) := next b 184 (by decide) (word_msg st h b hb 72 (by decide)) h52 h46 h14 h10 h0 rfl rfl rfl rfl
  have h73 : n73 = V far (msg a st) (b + 185) := next b 185 (by decide) (word_msg st h b hb 73 (by decide)) h53 h47 h15 h11 h1 rfl rfl rfl rfl
  have h74 : n74 = V far (msg a st) (b + 186) := next b 186 (by decide) (word_msg st h b hb 74 (by decide)) h54 h48 h16 h12 h2 rfl rfl rfl rfl
  have h75 : n75 = V far (msg a st) (b + 187) := next b 187 (by decide) (word_msg st h b hb 75 (by decide)) h55 h49 h17 h13 h3 rfl rfl rfl rfl
  have h76 : n76 = V far (msg a st) (b + 188) := next b 188 (by decide) (word_msg st h b hb 76 (by decide)) h56 h50 h18 h14 h4 rfl rfl rfl rfl
  have h77 : n77 = V far (msg a st) (b + 189) := next b 189 (by decide) (word_msg st h b hb 77 (by decide)) h57 h51 h19 h15 h5 rfl rfl rfl rfl
  have h78 : n78 = V far (msg a st) (b + 190) := next b 190 (by decide) (word_msg st h b hb 78 (by decide)) h58 h52 h20 h16 h6 rfl rfl rfl rfl
  have h79 : n79 = V far (msg a st) (b + 191) := next b 191 (by decide) (word_msg st h b hb 79 (by decide)) h59 h53 h21 h17 h7 rfl rfl rfl rfl
  have h80 : n80 = V far (msg a st) (b + 192) := next b 192 (by decide) (word_msg st h b hb 80 (by decide)) h60 h54 h22 h18 h8 rfl rfl rfl rfl
  have h81 : n81 = V far (msg a st) (b + 193) := next b 193 (by decide) (word_msg st h b hb 81 (by decide)) h61 h55 h23 h19 h9 rfl rfl rfl rfl
  have h82 : n82 = V far (msg a st) (b + 194) := next b 194 (by decide) (word_msg st h b hb 82 (by decide)) h62 h56 h24 h20 h10 rfl rfl rfl rfl
  have h83 : n83 = V far (msg a st) (b + 195) := next b 195 (by decide) (word_msg st h b hb 83 (by decide)) h63 h57 h25 h21 h11 rfl rfl rfl rfl
  have h84 : n84 = V far (msg a st) (b + 196) := next b 196 (by decide) (word_msg st h b hb 84 (by decide)) h64 h58 h26 h22 h12 rfl rfl rfl rfl
  have h85 : n85 = V far (msg a st) (b + 197) := next b 197 (by decide) (word_msg st h b hb 85 (by decide)) h65 h59 h27 h23 h13 rfl rfl rfl rfl
  have h86 : n86 = V far (msg a st) (b + 198) := next b 198 (by decide) (word_msg st h b hb 86 (by decide)) h66 h60 h28 h24 h14 rfl rfl rfl rfl
  have h87 : n87 = V far (msg a st) (b + 199) := next b 199 (by decide) (word_msg st h b hb 87 (by decide)) h67 h61 h29 h25 h15 rfl rfl rfl rfl
  have h88 : n88 = V far (msg a st) (b + 200) := next b 200 (by decide) (word_msg st h b hb 88 (by decide)) h68 h62 h30 h26 h16 rfl rfl rfl rfl
  have h89 : n89 = V far (msg a st) (b + 201) := next b 201 (by decide) (word_msg st h b hb 89 (by decide)) h69 h63 h31 h27 h17 rfl rfl rfl rfl
  have h90 : n90 = V far (msg a st) (b + 202) := next b 202 (by decide) (word_msg st h b hb 90 (by decide)) h70 h64 h32 h28 h18 rfl rfl rfl rfl
  have h91 : n91 = V far (msg a st) (b + 203) := next b 203 (by decide) (word_msg st h b hb 91 (by decide)) h71 h65 h33 h29 h19 rfl rfl rfl rfl
  have h92 : n92 = V far (msg a st) (b + 204) := next b 204 (by decide) (word_msg st h b hb 92 (by decide)) h72 h66 h34 h30 h20 h0 rfl rfl rfl
  have h93 : n93 = V far (msg a st) (b + 205) := next b 205 (by decide) (word_msg st h b hb 93 (by decide)) h73 h67 h35 h31 h21 h1 rfl rfl rfl
  have h94 : n94 = V far (msg a st) (b + 206) := next b 206 (by decide) (word_msg st h b hb 94 (by decide)) h74 h68 h36 h32 h22 h2 rfl rfl rfl
  have h95 : n95 = V far (msg a st) (b + 207) := next b 207 (by decide) (word_msg st h b hb 95 (by decide)) h75 h69 h37 h33 h23 h3 rfl rfl rfl
  have h96 : n96 = V far (msg a st) (b + 208) := next b 208 (by decide) (word_msg st h b hb 96 (by decide)) h76 h70 h38 h34 h24 h4 rfl rfl rfl
  have h97 : n97 = V far (msg a st) (b + 209) := next b 209 (by decide) (word_msg st h b hb 97 (by decide)) h77 h71 h39 h35 h25 h5 rfl rfl rfl
  have h98 : n98 = V far (msg a st) (b + 210) := next b 210 (by decide) (word_msg st h b hb 98 (by decide)) h78 h72 h40 h36 h26 h6 rfl rfl rfl
  have h99 : n99 = V far (msg a st) (b + 211) := next b 211 (by decide) (word_msg st h b hb 99 (by decide)) h79 h73 h41 h37 h27 h7 rfl rfl rfl
  have h100 : n100 = V far (msg a st) (b + 212) := next b 212 (by decide) (word_msg st h b hb 100 (by decide)) h80 h74 h42 h38 h28 h8 h0 rfl rfl
  have h101 : n101 = V far (msg a st) (b + 213) := next b 213 (by decide) (word_msg st h b hb 101 (by decide)) h81 h75 h43 h39 h29 h9 h1 rfl rfl
  have h102 : n102 = V far (msg a st) (b + 214) := next b 214 (by decide) (word_msg st h b hb 102 (by decide)) h82 h76 h44 h40 h30 h10 h2 rfl rfl
  have h103 : n103 = V far (msg a st) (b + 215) := next b 215 (by decide) (word_msg st h b hb 103 (by decide)) h83 h77 h45 h41 h31 h11 h3 rfl rfl
  have h104 : n104 = V far (msg a st) (b + 216) := next b 216 (by decide) (word_msg st h b hb 104 (by decide)) h84 h78 h46 h42 h32 h12 h4 h0 rfl
  have h105 : n105 = V far (msg a st) (b + 217) := next b 217 (by decide) (word_msg st h b hb 105 (by decide)) h85 h79 h47 h43 h33 h13 h5 h1 rfl
  have h106 : n106 = V far (msg a st) (b + 218) := next b 218 (by decide) (word_msg st h b hb 106 (by decide)) h86 h80 h48 h44 h34 h14 h6 h2 rfl
  have h107 : n107 = V far (msg a st) (b + 219) := next b 219 (by decide) (word_msg st h b hb 107 (by decide)) h87 h81 h49 h45 h35 h15 h7 h3 rfl
  have h108 : n108 = V far (msg a st) (b + 220) := next b 220 (by decide) (word_msg st h b hb 108 (by decide)) h88 h82 h50 h46 h36 h16 h8 h4 rfl
  have h109 : n109 = V far (msg a st) (b + 221) := next b 221 (by decide) (word_msg st h b hb 109 (by decide)) h89 h83 h51 h47 h37 h17 h9 h5 rfl
  have h110 : n110 = V far (msg a st) (b + 222) := next b 222 (by decide) (word_msg st h b hb 110 (by decide)) h90 h84 h52 h48 h38 h18 h10 h6 h0
  have h111 : n111 = V far (msg a st) (b + 223) := next b 223 (by decide) (word_msg st h b hb 111 (by decide)) h91 h85 h53 h49 h39 h19 h11 h7 h1
  exact St.congr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79
    h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95
    h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111

theorem apply_eq (st : UInt64) {a : ByteArray} {i : USize} (h : Fits a i 896) (b : Nat) (hb : i.toNat = 8 * b) :
    apply a i h (St.of fun j => V far (msg a st) (b + j)) = St.of fun j => X far (msg a st) (b + 112) (b + (112 + j)) := by
  unfold apply
  extract_lets x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47
    x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63
    x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79
    x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95
    x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111
  have h0 : x0 = X far (msg a st) (b + 112) (b + 112) := last b 0 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 0 (by decide))
  have h1 : x1 = X far (msg a st) (b + 112) (b + 113) := last b 1 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 1 (by decide))
  have h2 : x2 = X far (msg a st) (b + 112) (b + 114) := last b 2 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 2 (by decide))
  have h3 : x3 = X far (msg a st) (b + 112) (b + 115) := last b 3 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 3 (by decide))
  have h4 : x4 = X far (msg a st) (b + 112) (b + 116) := last b 4 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 4 (by decide))
  have h5 : x5 = X far (msg a st) (b + 112) (b + 117) := last b 5 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 5 (by decide))
  have h6 : x6 = X far (msg a st) (b + 112) (b + 118) := last b 6 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 6 (by decide))
  have h7 : x7 = X far (msg a st) (b + 112) (b + 119) := last b 7 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 7 (by decide))
  have h8 : x8 = X far (msg a st) (b + 112) (b + 120) := last b 8 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 8 (by decide))
  have h9 : x9 = X far (msg a st) (b + 112) (b + 121) := last b 9 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 9 (by decide))
  have h10 : x10 = X far (msg a st) (b + 112) (b + 122) := last b 10 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 10 (by decide))
  have h11 : x11 = X far (msg a st) (b + 112) (b + 123) := last b 11 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 11 (by decide))
  have h12 : x12 = X far (msg a st) (b + 112) (b + 124) := last b 12 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 12 (by decide))
  have h13 : x13 = X far (msg a st) (b + 112) (b + 125) := last b 13 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 13 (by decide))
  have h14 : x14 = X far (msg a st) (b + 112) (b + 126) := last b 14 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 14 (by decide))
  have h15 : x15 = X far (msg a st) (b + 112) (b + 127) := last b 15 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 15 (by decide))
  have h16 : x16 = X far (msg a st) (b + 112) (b + 128) := last b 16 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 16 (by decide))
  have h17 : x17 = X far (msg a st) (b + 112) (b + 129) := last b 17 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 17 (by decide))
  have h18 : x18 = X far (msg a st) (b + 112) (b + 130) := last b 18 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 18 (by decide))
  have h19 : x19 = X far (msg a st) (b + 112) (b + 131) := last b 19 [20, 26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 19 (by decide))
  have h20 : x20 = X far (msg a st) (b + 112) (b + 132) := last b 20 [26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 20 (by decide))
  have h21 : x21 = X far (msg a st) (b + 112) (b + 133) := last b 21 [26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 21 (by decide))
  have h22 : x22 = X far (msg a st) (b + 112) (b + 134) := last b 22 [26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 22 (by decide))
  have h23 : x23 = X far (msg a st) (b + 112) (b + 135) := last b 23 [26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 23 (by decide))
  have h24 : x24 = X far (msg a st) (b + 112) (b + 136) := last b 24 [26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 24 (by decide))
  have h25 : x25 = X far (msg a st) (b + 112) (b + 137) := last b 25 [26, 58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 25 (by decide))
  have h26 : x26 = X far (msg a st) (b + 112) (b + 138) := last b 26 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 26 (by decide))
  have h27 : x27 = X far (msg a st) (b + 112) (b + 139) := last b 27 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 27 (by decide))
  have h28 : x28 = X far (msg a st) (b + 112) (b + 140) := last b 28 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 28 (by decide))
  have h29 : x29 = X far (msg a st) (b + 112) (b + 141) := last b 29 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 29 (by decide))
  have h30 : x30 = X far (msg a st) (b + 112) (b + 142) := last b 30 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 30 (by decide))
  have h31 : x31 = X far (msg a st) (b + 112) (b + 143) := last b 31 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 31 (by decide))
  have h32 : x32 = X far (msg a st) (b + 112) (b + 144) := last b 32 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 32 (by decide))
  have h33 : x33 = X far (msg a st) (b + 112) (b + 145) := last b 33 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 33 (by decide))
  have h34 : x34 = X far (msg a st) (b + 112) (b + 146) := last b 34 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 34 (by decide))
  have h35 : x35 = X far (msg a st) (b + 112) (b + 147) := last b 35 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 35 (by decide))
  have h36 : x36 = X far (msg a st) (b + 112) (b + 148) := last b 36 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 36 (by decide))
  have h37 : x37 = X far (msg a st) (b + 112) (b + 149) := last b 37 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 37 (by decide))
  have h38 : x38 = X far (msg a st) (b + 112) (b + 150) := last b 38 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 38 (by decide))
  have h39 : x39 = X far (msg a st) (b + 112) (b + 151) := last b 39 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 39 (by decide))
  have h40 : x40 = X far (msg a st) (b + 112) (b + 152) := last b 40 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 40 (by decide))
  have h41 : x41 = X far (msg a st) (b + 112) (b + 153) := last b 41 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 41 (by decide))
  have h42 : x42 = X far (msg a st) (b + 112) (b + 154) := last b 42 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 42 (by decide))
  have h43 : x43 = X far (msg a st) (b + 112) (b + 155) := last b 43 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 43 (by decide))
  have h44 : x44 = X far (msg a st) (b + 112) (b + 156) := last b 44 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 44 (by decide))
  have h45 : x45 = X far (msg a st) (b + 112) (b + 157) := last b 45 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 45 (by decide))
  have h46 : x46 = X far (msg a st) (b + 112) (b + 158) := last b 46 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 46 (by decide))
  have h47 : x47 = X far (msg a st) (b + 112) (b + 159) := last b 47 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 47 (by decide))
  have h48 : x48 = X far (msg a st) (b + 112) (b + 160) := last b 48 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 48 (by decide))
  have h49 : x49 = X far (msg a st) (b + 112) (b + 161) := last b 49 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 49 (by decide))
  have h50 : x50 = X far (msg a st) (b + 112) (b + 162) := last b 50 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 50 (by decide))
  have h51 : x51 = X far (msg a st) (b + 112) (b + 163) := last b 51 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 51 (by decide))
  have h52 : x52 = X far (msg a st) (b + 112) (b + 164) := last b 52 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 52 (by decide))
  have h53 : x53 = X far (msg a st) (b + 112) (b + 165) := last b 53 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 53 (by decide))
  have h54 : x54 = X far (msg a st) (b + 112) (b + 166) := last b 54 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 54 (by decide))
  have h55 : x55 = X far (msg a st) (b + 112) (b + 167) := last b 55 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 55 (by decide))
  have h56 : x56 = X far (msg a st) (b + 112) (b + 168) := last b 56 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 56 (by decide))
  have h57 : x57 = X far (msg a st) (b + 112) (b + 169) := last b 57 [58, 62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 57 (by decide))
  have h58 : x58 = X far (msg a st) (b + 112) (b + 170) := last b 58 [62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 58 (by decide))
  have h59 : x59 = X far (msg a st) (b + 112) (b + 171) := last b 59 [62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 59 (by decide))
  have h60 : x60 = X far (msg a st) (b + 112) (b + 172) := last b 60 [62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 60 (by decide))
  have h61 : x61 = X far (msg a st) (b + 112) (b + 173) := last b 61 [62, 72, 92, 100, 104, 110] rfl (word_msg st h b hb 61 (by decide))
  have h62 : x62 = X far (msg a st) (b + 112) (b + 174) := last b 62 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 62 (by decide))
  have h63 : x63 = X far (msg a st) (b + 112) (b + 175) := last b 63 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 63 (by decide))
  have h64 : x64 = X far (msg a st) (b + 112) (b + 176) := last b 64 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 64 (by decide))
  have h65 : x65 = X far (msg a st) (b + 112) (b + 177) := last b 65 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 65 (by decide))
  have h66 : x66 = X far (msg a st) (b + 112) (b + 178) := last b 66 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 66 (by decide))
  have h67 : x67 = X far (msg a st) (b + 112) (b + 179) := last b 67 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 67 (by decide))
  have h68 : x68 = X far (msg a st) (b + 112) (b + 180) := last b 68 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 68 (by decide))
  have h69 : x69 = X far (msg a st) (b + 112) (b + 181) := last b 69 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 69 (by decide))
  have h70 : x70 = X far (msg a st) (b + 112) (b + 182) := last b 70 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 70 (by decide))
  have h71 : x71 = X far (msg a st) (b + 112) (b + 183) := last b 71 [72, 92, 100, 104, 110] rfl (word_msg st h b hb 71 (by decide))
  have h72 : x72 = X far (msg a st) (b + 112) (b + 184) := last b 72 [92, 100, 104, 110] rfl (word_msg st h b hb 72 (by decide))
  have h73 : x73 = X far (msg a st) (b + 112) (b + 185) := last b 73 [92, 100, 104, 110] rfl (word_msg st h b hb 73 (by decide))
  have h74 : x74 = X far (msg a st) (b + 112) (b + 186) := last b 74 [92, 100, 104, 110] rfl (word_msg st h b hb 74 (by decide))
  have h75 : x75 = X far (msg a st) (b + 112) (b + 187) := last b 75 [92, 100, 104, 110] rfl (word_msg st h b hb 75 (by decide))
  have h76 : x76 = X far (msg a st) (b + 112) (b + 188) := last b 76 [92, 100, 104, 110] rfl (word_msg st h b hb 76 (by decide))
  have h77 : x77 = X far (msg a st) (b + 112) (b + 189) := last b 77 [92, 100, 104, 110] rfl (word_msg st h b hb 77 (by decide))
  have h78 : x78 = X far (msg a st) (b + 112) (b + 190) := last b 78 [92, 100, 104, 110] rfl (word_msg st h b hb 78 (by decide))
  have h79 : x79 = X far (msg a st) (b + 112) (b + 191) := last b 79 [92, 100, 104, 110] rfl (word_msg st h b hb 79 (by decide))
  have h80 : x80 = X far (msg a st) (b + 112) (b + 192) := last b 80 [92, 100, 104, 110] rfl (word_msg st h b hb 80 (by decide))
  have h81 : x81 = X far (msg a st) (b + 112) (b + 193) := last b 81 [92, 100, 104, 110] rfl (word_msg st h b hb 81 (by decide))
  have h82 : x82 = X far (msg a st) (b + 112) (b + 194) := last b 82 [92, 100, 104, 110] rfl (word_msg st h b hb 82 (by decide))
  have h83 : x83 = X far (msg a st) (b + 112) (b + 195) := last b 83 [92, 100, 104, 110] rfl (word_msg st h b hb 83 (by decide))
  have h84 : x84 = X far (msg a st) (b + 112) (b + 196) := last b 84 [92, 100, 104, 110] rfl (word_msg st h b hb 84 (by decide))
  have h85 : x85 = X far (msg a st) (b + 112) (b + 197) := last b 85 [92, 100, 104, 110] rfl (word_msg st h b hb 85 (by decide))
  have h86 : x86 = X far (msg a st) (b + 112) (b + 198) := last b 86 [92, 100, 104, 110] rfl (word_msg st h b hb 86 (by decide))
  have h87 : x87 = X far (msg a st) (b + 112) (b + 199) := last b 87 [92, 100, 104, 110] rfl (word_msg st h b hb 87 (by decide))
  have h88 : x88 = X far (msg a st) (b + 112) (b + 200) := last b 88 [92, 100, 104, 110] rfl (word_msg st h b hb 88 (by decide))
  have h89 : x89 = X far (msg a st) (b + 112) (b + 201) := last b 89 [92, 100, 104, 110] rfl (word_msg st h b hb 89 (by decide))
  have h90 : x90 = X far (msg a st) (b + 112) (b + 202) := last b 90 [92, 100, 104, 110] rfl (word_msg st h b hb 90 (by decide))
  have h91 : x91 = X far (msg a st) (b + 112) (b + 203) := last b 91 [92, 100, 104, 110] rfl (word_msg st h b hb 91 (by decide))
  have h92 : x92 = X far (msg a st) (b + 112) (b + 204) := last b 92 [100, 104, 110] rfl (word_msg st h b hb 92 (by decide))
  have h93 : x93 = X far (msg a st) (b + 112) (b + 205) := last b 93 [100, 104, 110] rfl (word_msg st h b hb 93 (by decide))
  have h94 : x94 = X far (msg a st) (b + 112) (b + 206) := last b 94 [100, 104, 110] rfl (word_msg st h b hb 94 (by decide))
  have h95 : x95 = X far (msg a st) (b + 112) (b + 207) := last b 95 [100, 104, 110] rfl (word_msg st h b hb 95 (by decide))
  have h96 : x96 = X far (msg a st) (b + 112) (b + 208) := last b 96 [100, 104, 110] rfl (word_msg st h b hb 96 (by decide))
  have h97 : x97 = X far (msg a st) (b + 112) (b + 209) := last b 97 [100, 104, 110] rfl (word_msg st h b hb 97 (by decide))
  have h98 : x98 = X far (msg a st) (b + 112) (b + 210) := last b 98 [100, 104, 110] rfl (word_msg st h b hb 98 (by decide))
  have h99 : x99 = X far (msg a st) (b + 112) (b + 211) := last b 99 [100, 104, 110] rfl (word_msg st h b hb 99 (by decide))
  have h100 : x100 = X far (msg a st) (b + 112) (b + 212) := last b 100 [104, 110] rfl (word_msg st h b hb 100 (by decide))
  have h101 : x101 = X far (msg a st) (b + 112) (b + 213) := last b 101 [104, 110] rfl (word_msg st h b hb 101 (by decide))
  have h102 : x102 = X far (msg a st) (b + 112) (b + 214) := last b 102 [104, 110] rfl (word_msg st h b hb 102 (by decide))
  have h103 : x103 = X far (msg a st) (b + 112) (b + 215) := last b 103 [104, 110] rfl (word_msg st h b hb 103 (by decide))
  have h104 : x104 = X far (msg a st) (b + 112) (b + 216) := last b 104 [110] rfl (word_msg st h b hb 104 (by decide))
  have h105 : x105 = X far (msg a st) (b + 112) (b + 217) := last b 105 [110] rfl (word_msg st h b hb 105 (by decide))
  have h106 : x106 = X far (msg a st) (b + 112) (b + 218) := last b 106 [110] rfl (word_msg st h b hb 106 (by decide))
  have h107 : x107 = X far (msg a st) (b + 112) (b + 219) := last b 107 [110] rfl (word_msg st h b hb 107 (by decide))
  have h108 : x108 = X far (msg a st) (b + 112) (b + 220) := last b 108 [110] rfl (word_msg st h b hb 108 (by decide))
  have h109 : x109 = X far (msg a st) (b + 112) (b + 221) := last b 109 [110] rfl (word_msg st h b hb 109 (by decide))
  have h110 : x110 = X far (msg a st) (b + 112) (b + 222) := last b 110 [] rfl (word_msg st h b hb 110 (by decide))
  have h111 : x111 = X far (msg a st) (b + 112) (b + 223) := last b 111 [] rfl (word_msg st h b hb 111 (by decide))
  exact St.congr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47
    h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79
    h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95
    h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111

theorem squeeze_eq (f : Nat → UInt64) : squeeze (St.of f) = Half.of fun j => X near f 56 (56 + j) := by
  unfold squeeze
  extract_lets y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15
    y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47
    y48 y49 y50 y51 y52 y53 y54 y55 z0 z1 z2 z3 z4 z5 z6 z7
    z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23
    z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 z35 z36 z37 z38 z39
    z40 z41 z42 z43 z44 z45 z46 z47 z48 z49 z50 z51 z52 z53 z54 z55
  have h0 : y0 = V near f 0 := Eq.trans rfl (near_low f 0 [] rfl)
  have h1 : y1 = V near f 1 := Eq.trans rfl (near_low f 1 [] rfl)
  have h2 : y2 = V near f 2 := Eq.trans rfl (near_low f 2 [] rfl)
  have h3 : y3 = V near f 3 := Eq.trans rfl (near_low f 3 [] rfl)
  have h4 : y4 = V near f 4 := Eq.trans rfl (near_low f 4 [] rfl)
  have h5 : y5 = V near f 5 := Eq.trans rfl (near_low f 5 [] rfl)
  have h6 : y6 = V near f 6 := Eq.trans rfl (near_low f 6 [] rfl)
  have h7 : y7 = V near f 7 := Eq.trans rfl (near_low f 7 [] rfl)
  have h8 : y8 = V near f 8 := Eq.trans rfl (near_low f 8 [] rfl)
  have h9 : y9 = V near f 9 := Eq.trans rfl (near_low f 9 [] rfl)
  have h10 : y10 = V near f 10 := Eq.trans (xor_congr rfl h0) (near_low f 10 [10] rfl)
  have h11 : y11 = V near f 11 := Eq.trans (xor_congr rfl h1) (near_low f 11 [10] rfl)
  have h12 : y12 = V near f 12 := Eq.trans (xor_congr rfl h2) (near_low f 12 [10] rfl)
  have h13 : y13 = V near f 13 := Eq.trans (xor_congr (xor_congr rfl h3) h0) (near_low f 13 [10, 13] rfl)
  have h14 : y14 = V near f 14 := Eq.trans (xor_congr (xor_congr rfl h4) h1) (near_low f 14 [10, 13] rfl)
  have h15 : y15 = V near f 15 := Eq.trans (xor_congr (xor_congr rfl h5) h2) (near_low f 15 [10, 13] rfl)
  have h16 : y16 = V near f 16 := Eq.trans (xor_congr (xor_congr rfl h6) h3) (near_low f 16 [10, 13] rfl)
  have h17 : y17 = V near f 17 := Eq.trans (xor_congr (xor_congr rfl h7) h4) (near_low f 17 [10, 13] rfl)
  have h18 : y18 = V near f 18 := Eq.trans (xor_congr (xor_congr rfl h8) h5) (near_low f 18 [10, 13] rfl)
  have h19 : y19 = V near f 19 := Eq.trans (xor_congr (xor_congr rfl h9) h6) (near_low f 19 [10, 13] rfl)
  have h20 : y20 = V near f 20 := Eq.trans (xor_congr (xor_congr rfl h10) h7) (near_low f 20 [10, 13] rfl)
  have h21 : y21 = V near f 21 := Eq.trans (xor_congr (xor_congr rfl h11) h8) (near_low f 21 [10, 13] rfl)
  have h22 : y22 = V near f 22 := Eq.trans (xor_congr (xor_congr rfl h12) h9) (near_low f 22 [10, 13] rfl)
  have h23 : y23 = V near f 23 := Eq.trans (xor_congr (xor_congr rfl h13) h10) (near_low f 23 [10, 13] rfl)
  have h24 : y24 = V near f 24 := Eq.trans (xor_congr (xor_congr rfl h14) h11) (near_low f 24 [10, 13] rfl)
  have h25 : y25 = V near f 25 := Eq.trans (xor_congr (xor_congr rfl h15) h12) (near_low f 25 [10, 13] rfl)
  have h26 : y26 = V near f 26 := Eq.trans (xor_congr (xor_congr rfl h16) h13) (near_low f 26 [10, 13] rfl)
  have h27 : y27 = V near f 27 := Eq.trans (xor_congr (xor_congr rfl h17) h14) (near_low f 27 [10, 13] rfl)
  have h28 : y28 = V near f 28 := Eq.trans (xor_congr (xor_congr rfl h18) h15) (near_low f 28 [10, 13] rfl)
  have h29 : y29 = V near f 29 := Eq.trans (xor_congr (xor_congr (xor_congr rfl h19) h16) h0) (near_low f 29 [10, 13, 29] rfl)
  have h30 : y30 = V near f 30 := Eq.trans (xor_congr (xor_congr (xor_congr rfl h20) h17) h1) (near_low f 30 [10, 13, 29] rfl)
  have h31 : y31 = V near f 31 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h21) h18) h2) h0) (near_low f 31 [10, 13, 29, 31] rfl)
  have h32 : y32 = V near f 32 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h22) h19) h3) h1) (near_low f 32 [10, 13, 29, 31] rfl)
  have h33 : y33 = V near f 33 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h23) h20) h4) h2) (near_low f 33 [10, 13, 29, 31] rfl)
  have h34 : y34 = V near f 34 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h24) h21) h5) h3) (near_low f 34 [10, 13, 29, 31] rfl)
  have h35 : y35 = V near f 35 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h25) h22) h6) h4) (near_low f 35 [10, 13, 29, 31] rfl)
  have h36 : y36 = V near f 36 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h26) h23) h7) h5) h0) (near_low f 36 [10, 13, 29, 31, 36] rfl)
  have h37 : y37 = V near f 37 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h27) h24) h8) h6) h1) (near_low f 37 [10, 13, 29, 31, 36] rfl)
  have h38 : y38 = V near f 38 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h28) h25) h9) h7) h2) (near_low f 38 [10, 13, 29, 31, 36] rfl)
  have h39 : y39 = V near f 39 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h29) h26) h10) h8) h3) (near_low f 39 [10, 13, 29, 31, 36] rfl)
  have h40 : y40 = V near f 40 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h30) h27) h11) h9) h4) (near_low f 40 [10, 13, 29, 31, 36] rfl)
  have h41 : y41 = V near f 41 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h31) h28) h12) h10) h5) (near_low f 41 [10, 13, 29, 31, 36] rfl)
  have h42 : y42 = V near f 42 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h32) h29) h13) h11) h6) (near_low f 42 [10, 13, 29, 31, 36] rfl)
  have h43 : y43 = V near f 43 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h33) h30) h14) h12) h7) (near_low f 43 [10, 13, 29, 31, 36] rfl)
  have h44 : y44 = V near f 44 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h34) h31) h15) h13) h8) (near_low f 44 [10, 13, 29, 31, 36] rfl)
  have h45 : y45 = V near f 45 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h35) h32) h16) h14) h9) (near_low f 45 [10, 13, 29, 31, 36] rfl)
  have h46 : y46 = V near f 46 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h36) h33) h17) h15) h10) h0) (near_low f 46 [10, 13, 29, 31, 36, 46] rfl)
  have h47 : y47 = V near f 47 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h37) h34) h18) h16) h11) h1) (near_low f 47 [10, 13, 29, 31, 36, 46] rfl)
  have h48 : y48 = V near f 48 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h38) h35) h19) h17) h12) h2) (near_low f 48 [10, 13, 29, 31, 36, 46] rfl)
  have h49 : y49 = V near f 49 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h39) h36) h20) h18) h13) h3) (near_low f 49 [10, 13, 29, 31, 36, 46] rfl)
  have h50 : y50 = V near f 50 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h40) h37) h21) h19) h14) h4) h0) (near_low f 50 [10, 13, 29, 31, 36, 46, 50] rfl)
  have h51 : y51 = V near f 51 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h41) h38) h22) h20) h15) h5) h1) (near_low f 51 [10, 13, 29, 31, 36, 46, 50] rfl)
  have h52 : y52 = V near f 52 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h42) h39) h23) h21) h16) h6) h2) h0) (near_low f 52 [10, 13, 29, 31, 36, 46, 50, 52] rfl)
  have h53 : y53 = V near f 53 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h43) h40) h24) h22) h17) h7) h3) h1) (near_low f 53 [10, 13, 29, 31, 36, 46, 50, 52] rfl)
  have h54 : y54 = V near f 54 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h44) h41) h25) h23) h18) h8) h4) h2) (near_low f 54 [10, 13, 29, 31, 36, 46, 50, 52] rfl)
  have h55 : y55 = V near f 55 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h45) h42) h26) h24) h19) h9) h5) h3) h0) (near_low f 55 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k0 : z0 = X near f 56 56 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h46) h43) h27) h25) h20) h10) h6) h4) h1) (near_high f 0 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k1 : z1 = X near f 56 57 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h47) h44) h28) h26) h21) h11) h7) h5) h2) (near_high f 1 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k2 : z2 = X near f 56 58 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h48) h45) h29) h27) h22) h12) h8) h6) h3) (near_high f 2 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k3 : z3 = X near f 56 59 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h49) h46) h30) h28) h23) h13) h9) h7) h4) (near_high f 3 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k4 : z4 = X near f 56 60 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h50) h47) h31) h29) h24) h14) h10) h8) h5) (near_high f 4 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k5 : z5 = X near f 56 61 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h51) h48) h32) h30) h25) h15) h11) h9) h6) (near_high f 5 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k6 : z6 = X near f 56 62 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h52) h49) h33) h31) h26) h16) h12) h10) h7) (near_high f 6 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k7 : z7 = X near f 56 63 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h53) h50) h34) h32) h27) h17) h13) h11) h8) (near_high f 7 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k8 : z8 = X near f 56 64 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h54) h51) h35) h33) h28) h18) h14) h12) h9) (near_high f 8 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k9 : z9 = X near f 56 65 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h55) h52) h36) h34) h29) h19) h15) h13) h10) (near_high f 9 [10, 13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k10 : z10 = X near f 56 66 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h53) h37) h35) h30) h20) h16) h14) h11) (near_high f 10 [13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k11 : z11 = X near f 56 67 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h54) h38) h36) h31) h21) h17) h15) h12) (near_high f 11 [13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k12 : z12 = X near f 56 68 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h55) h39) h37) h32) h22) h18) h16) h13) (near_high f 12 [13, 29, 31, 36, 46, 50, 52, 55] rfl)
  have k13 : z13 = X near f 56 69 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h40) h38) h33) h23) h19) h17) h14) (near_high f 13 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k14 : z14 = X near f 56 70 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h41) h39) h34) h24) h20) h18) h15) (near_high f 14 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k15 : z15 = X near f 56 71 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h42) h40) h35) h25) h21) h19) h16) (near_high f 15 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k16 : z16 = X near f 56 72 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h43) h41) h36) h26) h22) h20) h17) (near_high f 16 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k17 : z17 = X near f 56 73 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h44) h42) h37) h27) h23) h21) h18) (near_high f 17 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k18 : z18 = X near f 56 74 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h45) h43) h38) h28) h24) h22) h19) (near_high f 18 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k19 : z19 = X near f 56 75 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h46) h44) h39) h29) h25) h23) h20) (near_high f 19 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k20 : z20 = X near f 56 76 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h47) h45) h40) h30) h26) h24) h21) (near_high f 20 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k21 : z21 = X near f 56 77 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h48) h46) h41) h31) h27) h25) h22) (near_high f 21 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k22 : z22 = X near f 56 78 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h49) h47) h42) h32) h28) h26) h23) (near_high f 22 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k23 : z23 = X near f 56 79 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h50) h48) h43) h33) h29) h27) h24) (near_high f 23 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k24 : z24 = X near f 56 80 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h51) h49) h44) h34) h30) h28) h25) (near_high f 24 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k25 : z25 = X near f 56 81 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h52) h50) h45) h35) h31) h29) h26) (near_high f 25 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k26 : z26 = X near f 56 82 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h53) h51) h46) h36) h32) h30) h27) (near_high f 26 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k27 : z27 = X near f 56 83 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h54) h52) h47) h37) h33) h31) h28) (near_high f 27 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k28 : z28 = X near f 56 84 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h55) h53) h48) h38) h34) h32) h29) (near_high f 28 [29, 31, 36, 46, 50, 52, 55] rfl)
  have k29 : z29 = X near f 56 85 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h54) h49) h39) h35) h33) h30) (near_high f 29 [31, 36, 46, 50, 52, 55] rfl)
  have k30 : z30 = X near f 56 86 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h55) h50) h40) h36) h34) h31) (near_high f 30 [31, 36, 46, 50, 52, 55] rfl)
  have k31 : z31 = X near f 56 87 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h51) h41) h37) h35) h32) (near_high f 31 [36, 46, 50, 52, 55] rfl)
  have k32 : z32 = X near f 56 88 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h52) h42) h38) h36) h33) (near_high f 32 [36, 46, 50, 52, 55] rfl)
  have k33 : z33 = X near f 56 89 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h53) h43) h39) h37) h34) (near_high f 33 [36, 46, 50, 52, 55] rfl)
  have k34 : z34 = X near f 56 90 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h54) h44) h40) h38) h35) (near_high f 34 [36, 46, 50, 52, 55] rfl)
  have k35 : z35 = X near f 56 91 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr (xor_congr rfl h55) h45) h41) h39) h36) (near_high f 35 [36, 46, 50, 52, 55] rfl)
  have k36 : z36 = X near f 56 92 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h46) h42) h40) h37) (near_high f 36 [46, 50, 52, 55] rfl)
  have k37 : z37 = X near f 56 93 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h47) h43) h41) h38) (near_high f 37 [46, 50, 52, 55] rfl)
  have k38 : z38 = X near f 56 94 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h48) h44) h42) h39) (near_high f 38 [46, 50, 52, 55] rfl)
  have k39 : z39 = X near f 56 95 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h49) h45) h43) h40) (near_high f 39 [46, 50, 52, 55] rfl)
  have k40 : z40 = X near f 56 96 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h50) h46) h44) h41) (near_high f 40 [46, 50, 52, 55] rfl)
  have k41 : z41 = X near f 56 97 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h51) h47) h45) h42) (near_high f 41 [46, 50, 52, 55] rfl)
  have k42 : z42 = X near f 56 98 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h52) h48) h46) h43) (near_high f 42 [46, 50, 52, 55] rfl)
  have k43 : z43 = X near f 56 99 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h53) h49) h47) h44) (near_high f 43 [46, 50, 52, 55] rfl)
  have k44 : z44 = X near f 56 100 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h54) h50) h48) h45) (near_high f 44 [46, 50, 52, 55] rfl)
  have k45 : z45 = X near f 56 101 := Eq.trans (xor_congr (xor_congr (xor_congr (xor_congr rfl h55) h51) h49) h46) (near_high f 45 [46, 50, 52, 55] rfl)
  have k46 : z46 = X near f 56 102 := Eq.trans (xor_congr (xor_congr (xor_congr rfl h52) h50) h47) (near_high f 46 [50, 52, 55] rfl)
  have k47 : z47 = X near f 56 103 := Eq.trans (xor_congr (xor_congr (xor_congr rfl h53) h51) h48) (near_high f 47 [50, 52, 55] rfl)
  have k48 : z48 = X near f 56 104 := Eq.trans (xor_congr (xor_congr (xor_congr rfl h54) h52) h49) (near_high f 48 [50, 52, 55] rfl)
  have k49 : z49 = X near f 56 105 := Eq.trans (xor_congr (xor_congr (xor_congr rfl h55) h53) h50) (near_high f 49 [50, 52, 55] rfl)
  have k50 : z50 = X near f 56 106 := Eq.trans (xor_congr (xor_congr rfl h54) h51) (near_high f 50 [52, 55] rfl)
  have k51 : z51 = X near f 56 107 := Eq.trans (xor_congr (xor_congr rfl h55) h52) (near_high f 51 [52, 55] rfl)
  have k52 : z52 = X near f 56 108 := Eq.trans (xor_congr rfl h53) (near_high f 52 [55] rfl)
  have k53 : z53 = X near f 56 109 := Eq.trans (xor_congr rfl h54) (near_high f 53 [55] rfl)
  have k54 : z54 = X near f 56 110 := Eq.trans (xor_congr rfl h55) (near_high f 54 [55] rfl)
  have k55 : z55 = X near f 56 111 := Eq.trans rfl (near_high f 55 [] rfl)
  exact Half.congr k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
    k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26 k27 k28 k29 k30 k31
    k32 k33 k34 k35 k36 k37 k38 k39 k40 k41 k42 k43 k44 k45 k46 k47
    k48 k49 k50 k51 k52 k53 k54 k55

theorem chain_eq {p : UInt32} (t : Table p) (f : Nat → UInt64) : chain t (Half.of f) = R p.toUInt64 f 56 := by
  unfold chain
  have more (j : Nat) {c : UInt64} (h : c = R p.toUInt64 f j) : slice t (c ^^^ f j) = R p.toUInt64 f (j + 1) := by
    rw [h]; exact slice_next t f j
  extract_lets c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31
    c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47
    c48 c49 c50 c51 c52 c53 c54
  have h0 : c0 = R p.toUInt64 f 1 := slice_first t f
  have h1 : c1 = R p.toUInt64 f 2 := more 1 h0
  have h2 : c2 = R p.toUInt64 f 3 := more 2 h1
  have h3 : c3 = R p.toUInt64 f 4 := more 3 h2
  have h4 : c4 = R p.toUInt64 f 5 := more 4 h3
  have h5 : c5 = R p.toUInt64 f 6 := more 5 h4
  have h6 : c6 = R p.toUInt64 f 7 := more 6 h5
  have h7 : c7 = R p.toUInt64 f 8 := more 7 h6
  have h8 : c8 = R p.toUInt64 f 9 := more 8 h7
  have h9 : c9 = R p.toUInt64 f 10 := more 9 h8
  have h10 : c10 = R p.toUInt64 f 11 := more 10 h9
  have h11 : c11 = R p.toUInt64 f 12 := more 11 h10
  have h12 : c12 = R p.toUInt64 f 13 := more 12 h11
  have h13 : c13 = R p.toUInt64 f 14 := more 13 h12
  have h14 : c14 = R p.toUInt64 f 15 := more 14 h13
  have h15 : c15 = R p.toUInt64 f 16 := more 15 h14
  have h16 : c16 = R p.toUInt64 f 17 := more 16 h15
  have h17 : c17 = R p.toUInt64 f 18 := more 17 h16
  have h18 : c18 = R p.toUInt64 f 19 := more 18 h17
  have h19 : c19 = R p.toUInt64 f 20 := more 19 h18
  have h20 : c20 = R p.toUInt64 f 21 := more 20 h19
  have h21 : c21 = R p.toUInt64 f 22 := more 21 h20
  have h22 : c22 = R p.toUInt64 f 23 := more 22 h21
  have h23 : c23 = R p.toUInt64 f 24 := more 23 h22
  have h24 : c24 = R p.toUInt64 f 25 := more 24 h23
  have h25 : c25 = R p.toUInt64 f 26 := more 25 h24
  have h26 : c26 = R p.toUInt64 f 27 := more 26 h25
  have h27 : c27 = R p.toUInt64 f 28 := more 27 h26
  have h28 : c28 = R p.toUInt64 f 29 := more 28 h27
  have h29 : c29 = R p.toUInt64 f 30 := more 29 h28
  have h30 : c30 = R p.toUInt64 f 31 := more 30 h29
  have h31 : c31 = R p.toUInt64 f 32 := more 31 h30
  have h32 : c32 = R p.toUInt64 f 33 := more 32 h31
  have h33 : c33 = R p.toUInt64 f 34 := more 33 h32
  have h34 : c34 = R p.toUInt64 f 35 := more 34 h33
  have h35 : c35 = R p.toUInt64 f 36 := more 35 h34
  have h36 : c36 = R p.toUInt64 f 37 := more 36 h35
  have h37 : c37 = R p.toUInt64 f 38 := more 37 h36
  have h38 : c38 = R p.toUInt64 f 39 := more 38 h37
  have h39 : c39 = R p.toUInt64 f 40 := more 39 h38
  have h40 : c40 = R p.toUInt64 f 41 := more 40 h39
  have h41 : c41 = R p.toUInt64 f 42 := more 41 h40
  have h42 : c42 = R p.toUInt64 f 43 := more 42 h41
  have h43 : c43 = R p.toUInt64 f 44 := more 43 h42
  have h44 : c44 = R p.toUInt64 f 45 := more 44 h43
  have h45 : c45 = R p.toUInt64 f 46 := more 45 h44
  have h46 : c46 = R p.toUInt64 f 47 := more 46 h45
  have h47 : c47 = R p.toUInt64 f 48 := more 47 h46
  have h48 : c48 = R p.toUInt64 f 49 := more 48 h47
  have h49 : c49 = R p.toUInt64 f 50 := more 49 h48
  have h50 : c50 = R p.toUInt64 f 51 := more 50 h49
  have h51 : c51 = R p.toUInt64 f 52 := more 51 h50
  have h52 : c52 = R p.toUInt64 f 53 := more 52 h51
  have h53 : c53 = R p.toUInt64 f 54 := more 53 h52
  have h54 : c54 = R p.toUInt64 f 55 := more 54 h53
  exact more 55 h54

/-! ## The loop -/

/-- `m` is where the last block starts. -/
def Last (a : ByteArray) (m : USize) : Prop := Fits a m 896 ∧ m.toNat % 896 = 0

theorem here {a : ByteArray} {m i : USize} (hm : Last a m) (hi : i.toNat % 896 = 0) (h : i < m) :
    Fits a i 896 ∧ i.toNat + 896 ≤ m.toNat ∧ (i + USize.ofNat 896).toNat = i.toNat + 896 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := hm.1.1
  have h3 := hm.2
  have h4 : Fits a i 896 := ⟨by omega, hm.1.2⟩
  exact ⟨h4, by omega, inside h4 896 (Nat.le_refl _) (by decide)⟩

def blocks (a : ByteArray) (m : USize) (hm : Last a m) (i : USize) (hi : i.toNat % 896 = 0) (s : St) : St :=
  if h : i < m then
    blocks a m hm (i + USize.ofNat 896) (by rw [(here hm hi h).2.2]; omega) (step a i (here hm hi h).1 s)
  else s
termination_by m.toNat - i.toNat
decreasing_by have := here hm hi h; omega

theorem blocks_eq (st : UInt64) (a : ByteArray) (m : USize) (hm : Last a m) (i : USize) (hi : i.toNat % 896 = 0) (s : St) (b : Nat)
    (hb : i.toNat = 8 * b) (hle : i.toNat ≤ m.toNat) (hs : s = St.of fun j => V far (msg a st) (b + j)) :
    blocks a m hm i hi s = St.of fun j => V far (msg a st) (m.toNat / 8 + j) := by
  fun_induction blocks a m hm i hi s generalizing b with
  | case1 i hi s h ih =>
    have := here hm hi h
    refine ih (b + 112) (by omega) (by omega) ?_
    rw [hs, step_eq st _ b hb]
    simp only [Nat.add_assoc]
  | case2 i hi s h =>
    have : ¬ i.toNat < m.toNat := fun c => h (USize.lt_iff_toNat_lt.mpr c)
    rw [hs, show m.toNat / 8 = b by omega]

/-- Before the first block only the start word is there. -/
def first (st : UInt64) : St :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, st⟩

theorem of_congr (f g : Nat → UInt64) (h : ∀ j, j < 112 → f j = g j) : St.of f = St.of g := by
  have e (f : Nat → UInt64) : St.of f = St.of fun j => if j < 112 then f j else 0 := rfl
  rw [e f, e g]; congr 1; funext j; split
  · exact h j ‹_›
  · rfl

theorem first_eq (a : ByteArray) (st : UInt64) : first st = St.of fun j => V far (msg a st) (0 + j) := by
  have pos : ∀ e ∈ far, 0 < e := fun e he => (far_le e he).1
  have z (q : Nat) : q < 111 → V far (msg a st) q = 0 := by
    induction q using Nat.strongRecOn with
    | ind q ih =>
      intro hq
      rw [V_eq far pos, acc_zero _ _ _ fun e he => by
        have h1 := List.mem_filter.mp he
        have h2 := pos e h1.1
        have h3 := Nat.ble_eq.mp h1.2
        exact ih (q - e) (by omega) (by omega)]
      unfold msg; rw [ite_eq_left hq]
  refine (show first st = St.of fun j => if j = 111 then st else 0 from rfl).trans (of_congr _ _ fun j hj => ?_)
  rw [Nat.zero_add]
  split
  · rename_i h; subst h
    rw [V_eq far pos, acc_zero _ _ _ fun e he => by
      have h1 := List.mem_filter.mp he
      have h2 := pos e h1.1
      exact z (111 - e) (by omega)]
    rfl
  · exact (z j (by omega)).symm

/-- The remainder after `896 * (k + 1)` bytes. -/
def long {p : UInt32} (t : Table p) (a : ByteArray) (st : UInt64) (m : USize) (hm : Last a m) : UInt32 :=
  (chain t (squeeze (apply a m hm.1 (blocks a m hm 0 rfl (first st))))).toUInt32

theorem long_eq {p : UInt32} (t : Table p) (a : ByteArray) (st : UInt64) (m : USize) (hm : Last a m) (c₀ : UInt32)
    (hf : Valid p.toUInt64 far 111) (hn : Valid p.toUInt64 near 56) (hst : adv p.toUInt64 64 st = c₀.toUInt64) (n : Nat)
    (hq : n = m.toNat + 896) (h : n ≤ a.size) : long t a st m hm = upto p a c₀ n h := by
  have h0 := hm.2
  obtain ⟨b, hb⟩ : ∃ b, m.toNat = 8 * b := ⟨m.toNat / 8, by omega⟩
  obtain rfl : n = 8 * (b + 112) := by omega
  unfold long
  rw [blocks_eq st a m hm 0 rfl _ 0 rfl (Nat.zero_le _) (first_eq a st), show m.toNat / 8 = b by omega,
    apply_eq st hm.1 b hb, squeeze_eq, chain_eq]
  rw [← R_skip p.toUInt64 (X near _ 56) 56 56 fun q hq => X_below near (fun e he => (near_le e he).1) _ 56 q hq,
    X_same p.toUInt64 near 56 near_le hn _ 56 (56 + 56) (by decide)]
  have e : (fun j => X far (msg a st) (b + 112) (b + (112 + j))) = fun j => X far (msg a st) (b + 112) (b + 112 + j) := by
    funext j; rw [Nat.add_assoc]
  rw [e, ← R_skip p.toUInt64 (X far (msg a st) (b + 112)) (b + 112) (56 + 56) fun q hq =>
      X_below far (fun e he => (far_le e he).1) _ (b + 112) q hq,
    X_same p.toUInt64 far 111 far_le hf _ (b + 112) (b + 112 + (56 + 56)) (by omega),
    show b + 112 + (56 + 56) = 112 + (b + 112) by omega, prefix_eq p c₀ a st hst (b + 112) h]
  exact UInt32.toUInt32_toUInt64 _

/-! ## Choosing the method -/

/-- Do the distances belong to this polynomial? Computed once per program. -/
@[noinline] def good (p : UInt32) : Bool := test p.toUInt64 near 56 && test p.toUInt64 far 111

/-- `n` steps back, for polynomials whose highest bit is set. Not trusted: `begins` tests the result. -/
def back (p : UInt64) : Nat → UInt64 → UInt64
  | 0, c => c
  | n + 1, c => back p n (if c &&& 0x80000000 == 0 then c <<< 1 else ((c ^^^ p) <<< 1) ||| 1)

@[noinline] def start (p c₀ : UInt32) : UInt64 := back p.toUInt64 64 c₀.toUInt64

@[noinline] def begins (p c₀ : UInt32) : Bool := adv p.toUInt64 64 (start p c₀) == c₀.toUInt64

theorem lastBlock {a : ByteArray} (hn : a.usize.toNat = a.size) (h : 896 ≤ a.size) :
    Last a (USize.ofNat (896 * (a.size / 896 - 1))) ∧
      (USize.ofNat (896 * (a.size / 896 - 1))).toNat = 896 * (a.size / 896 - 1) ∧
      (USize.ofNat (896 * (a.size / 896))).toNat = (USize.ofNat (896 * (a.size / 896 - 1))).toNat + 896 := by
  have hs : a.size < USize.size := by rw [← hn]; exact a.usize.toNat_lt_size
  have e (k : Nat) (hk : k ≤ a.size) : (USize.ofNat k).toNat = k := by
    rw [USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk hs)
  have e1 := e (896 * (a.size / 896 - 1)) (by omega)
  have e2 := e (896 * (a.size / 896)) (by omega)
  refine ⟨⟨⟨by omega, hs⟩, by omega⟩, e1, by omega⟩

/-- Whole blocks by folding, the rest by look-ups. -/
def folded {p : UInt32} (t : Table p) (a : ByteArray) (hn : a.usize.toNat = a.size) (h : 896 ≤ a.size) (st : UInt64) : UInt32 :=
  Crc.loop t a a.usize hn (USize.ofNat (896 * (a.size / 896))) (long t a st _ (lastBlock hn h).1)

theorem folded_eq {p : UInt32} (t : Table p) (a : ByteArray) (hn : a.usize.toNat = a.size) (h : 896 ≤ a.size) (c₀ : UInt32)
    (hg : good p = true) (hb : begins p c₀ = true) :
    folded t a hn h (start p c₀) = upto p a c₀ a.size (Nat.le_refl _) := by
  have hg' := Bool.and_eq_true_iff.mp hg
  have hl := lastBlock hn h
  have hm := hl.1.1.1
  exact Crc.loop_eq t a a.usize hn c₀ _ _ _ (Nat.le_refl _) (by omega)
    (long_eq t a _ _ hl.1 c₀ (test_valid _ _ _ hg'.2) (test_valid _ _ _ hg'.1) (eq_of_beq hb) _ hl.2.2 (by omega))

end LeanNative.Rules.Crc.Fold

namespace LeanNative.Rules.Crc

/-- The table is a constant of the program: `p` is one. The size test succeeds on every real array.
Long inputs are folded if the distances belong to the polynomial. -/
@[inline] def fast (p c₀ : UInt32) (a : ByteArray) : UInt32 :=
  if h : a.usize.toNat = a.size then
    if g : 2688 ≤ a.size ∧ Fold.good p = true ∧ Fold.begins p c₀ = true then
      Fold.folded (table p) a h (Nat.le_trans (by decide) g.1) (Fold.start p c₀)
    else loop (table p) a a.usize h 0 c₀
  else a.size.fold (fun i h c => one p c (a[i]'h)) c₀

/-- A bitwise cyclic redundancy check over bytes. The polynomial has to be a literal: then the table is built once, not
once per call. -/
theorem rule {n : Nat} {lit : OfNat UInt32 n} {c₀ : UInt32} {a : ByteArray} {g : UInt32 → UInt8 → UInt32}
    (unfold₁ : ∀ c b, g c b = Nat.fold 8 (fun _ _ (c : UInt32) => if c &&& 1 == 1 then (c >>> 1) ^^^ OfNat.ofNat n else c >>> 1) (c ^^^ b.toUInt32)) :
    a.size.fold (fun i h c => g c (a[i]'h)) c₀ = fast (OfNat.ofNat n) c₀ a := by
  have hg : g = one (OfNat.ofNat n) := by funext c b; rw [unfold₁]; rfl
  subst hg
  unfold fast
  split
  · rw [fold_upto]
    split
    · rename_i g; exact (Fold.folded_eq (table _) a _ _ c₀ g.2.1 g.2.2).symm
    · exact (loop_eq (table _) a a.usize _ c₀ _ 0 c₀ (Nat.le_refl _) (by simp) rfl).symm
  · rfl

end LeanNative.Rules.Crc
