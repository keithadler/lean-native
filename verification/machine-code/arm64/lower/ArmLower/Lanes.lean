import ArmLower.Bits

/-!
# The lane loops of the model

NEON operations on lanes are `vec`, `CNT` and `ADDV` count bits.
-/

namespace ArmLower

open Arm64 AsmCore LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-! ## Loops over lanes -/

/-- The low `k` bits. -/
def low (k : Nat) : BitVec 128 := (1#128 <<< k) - 1#128

theorem low_bit {k : Nat} (h : k = 8 ∨ k = 32 ∨ k = 64) (j : Nat) : (low k).getLsbD j = decide (j < k) := by
  have : low k = (BitVec.allOnes k).setWidth 128 := by rcases h with rfl | rfl | rfl <;> decide
  rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases e : j < k
  · have : j < 128 := by omega
    simp [e, this]
  · simp [e]

/-- A `for` loop of the model as a fold. -/
theorem loop_range {β : Type} (n : Nat) (init : β) (f : Nat → β → β) :
    (do let r ← forIn (m := Id) [0:n] init fun i acc => pure (ForInStep.yield (f i acc))
        pure r : Id β).run = (List.range n).foldl (fun a i => f i a) init := by
  simp [Std.Legacy.Range.size, List.range_eq_range']

theorem lane_fold {k : Nat} (h : k = 8 ∨ k = 32 ∨ k = 64) (g : Nat → BitVec 128) (n j : Nat) (hj : j < 128) :
    ((List.range n).foldl (fun acc i => acc ||| ((g i &&& low k) <<< (i * k))) 0#128).getLsbD j =
      (decide (j < n * k) && (g (j / k)).getLsbD (j % k)) := by
  have hk : 0 < k := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, low_bit h, Nat.succ_mul]
    have hd := Nat.div_add_mod j k
    have hm := Nat.mod_lt j hk
    by_cases h1 : j < n * k
    · simp [h1, show j < n * k + k by omega]
    · by_cases h2 : j < n * k + k
      · have e : j / k = n := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
        have e' : j % k = j - n * k := by rw [e, Nat.mul_comm] at hd; omega
        simp [h1, h2, e, e', hj, show j - n * k < k by omega]
      · simp [h1, h2, show ¬ j - n * k < k by omega]

theorem laneAt_wide {k : Nat} (h : k = 32 ∨ k = 64) (v : BitVec 128) (i : Nat) :
    (v >>> (i * k)) &&& low k = (laneAt k v i).setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, low_bit (.inr h), BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, laneAt,
    BitVec.getLsbD_extractLsb']
  simp [hj, Bool.and_comm]

theorem zip_eq {k : Nat} (h : k = 32 ∨ k = 64) (a b : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true k a b f =
      vec k fun i => (f ((laneAt k a i).setWidth 128) ((laneAt k b i).setWidth 128)).setWidth k := by
  have e : zipSimdLanes true k a b f = (List.range (128 / k)).foldl
      (fun acc i => acc ||| ((f ((laneAt k a i).setWidth 128) ((laneAt k b i).setWidth 128) &&& low k) <<< (i * k))) 0 := by
    simp only [← laneAt_wide h]
    exact loop_range (128 / k) 0#128 fun i acc => acc |||
      ((f (a >>> (i * k) &&& low k) (b >>> (i * k) &&& low k) &&& low k) <<< (i * k))
  have hk : 0 < k := by omega
  have hn : 128 / k * k = 128 := by rcases h with rfl | rfl <;> rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [show (0 : BitVec 128) = 0#128 from rfl, lane_fold (.inr h) _ _ _ hj, vec_bit, BitVec.getLsbD_setWidth, hn]
  simp [Nat.mod_lt j hk]

theorem dup_eq {k : Nat} (h : k = 32 ∨ k = 64) (c : BitVec 128) :
    mapSimdLanes true k 0#128 (fun _ => c) = vec k fun _ => c.setWidth k := by
  have e : mapSimdLanes true k 0#128 (fun _ => c) = zipSimdLanes true k 0#128 0#128 (fun _ _ => c) := by
    simp only [mapSimdLanes, zipSimdLanes]
  rw [e, zip_eq h]

/-! ## Comparison -/

theorem widen_ult {k : Nat} (h : k ≤ 128) (a b : BitVec k) : (a.setWidth 128).ult (b.setWidth 128) = a.ult b := by
  have h2 : 2 ^ k ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) h
  have := a.isLt; have := b.isLt
  simp only [BitVec.ult, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem flip_slt {k : Nat} (h : k = 32 ∨ k = 64) (a b : BitVec k) :
    (a.setWidth 128 ^^^ 1#128 <<< (k - 1)).ult (b.setWidth 128 ^^^ 1#128 <<< (k - 1)) = a.slt b := by
  have e : ∀ c : BitVec k, c.setWidth 128 ^^^ 1#128 <<< (k - 1) = (c ^^^ BitVec.intMin k).setWidth 128 := by
    intro c
    rw [BitVec.setWidth_xor]
    congr 1
    rcases h with rfl | rfl <;> decide
  rw [e, e, widen_ult (by omega)]
  have q : (BitVec.intMin k).toNat = 2 ^ (k - 1) := by rcases h with rfl | rfl <;> rfl
  have q' : (BitVec.intMin k).msb = true := by rcases h with rfl | rfl <;> rfl
  have z : 2 ^ k = 2 * 2 ^ (k - 1) := by rcases h with rfl | rfl <;> rfl
  have o : ∀ c : BitVec k, c.msb = false → (c ^^^ BitVec.intMin k).toNat = c.toNat + 2 ^ (k - 1) := by
    intro c hc
    have hc' : c.toNat < 2 ^ (k - 1) := by have := BitVec.msb_eq_false_iff_two_mul_lt.1 hc; omega
    rw [← Nat.or_two_pow_eq_add_of_lt hc', BitVec.toNat_xor, q]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases e : k - 1 = j
    · subst e; simp [Nat.testBit_lt_two_pow hc']
    · simp [e]
  have o' : ∀ c : BitVec k, c.msb = true → c.toNat = (c ^^^ BitVec.intMin k).toNat + 2 ^ (k - 1) := by
    intro c hc
    rw [← o _ (by simp [hc, q']), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have s : ∀ c : BitVec k, (c ^^^ BitVec.intMin k).toNat = c.toInt + (2 ^ (k - 1) : Nat) := by
    intro c
    rw [BitVec.toInt_eq_msb_cond]
    cases hc : c.msb
    · have := o c hc
      rw [ite_eq_right (by simp)]; omega
    · have := o' c hc
      have z' : ((2 ^ k : Nat) : Int) = 2 * ((2 ^ (k - 1) : Nat) : Int) := by omega
      rw [ite_eq_left rfl]; omega
  have := s a; have := s b
  simp only [BitVec.ult, BitVec.slt]
  rw [decide_eq_decide]
  omega

/-! ## Counting bits -/

/-- The one bits of byte `i`. -/
def byteOnes (x : BitVec 128) (i : Nat) : Nat := (List.range 8).countP fun j => x.getLsbD (i * 8 + j)

theorem byteOnes_le (x : BitVec 128) (i : Nat) : byteOnes x i ≤ 8 := by
  simpa [byteOnes] using List.countP_le_length (p := fun j => x.getLsbD (i * 8 + j)) (l := List.range 8)

/-- What `CNT` computes on the low 8 bytes. -/
def cnt (x : BitVec 128) : BitVec 128 :=
  mapSimdLanes false 8 x fun a => BitVec.ofNat 128 ((List.range 8).countP fun i => a.getLsbD i)

theorem cnt_byte (x : BitVec 128) {i : Nat} (hi : i < 8) :
    (cnt x >>> (i * 8)) &&& low 8 = BitVec.ofNat 128 (byteOnes x i) := by
  have e : cnt x = (List.range 8).foldl (fun acc i => acc ||| ((BitVec.ofNat 128
      ((List.range 8).countP fun j => ((x >>> (i * 8)) &&& low 8).getLsbD j) &&& low 8) <<< (i * 8))) 0#128 :=
    loop_range 8 0#128 fun i acc => acc ||| ((BitVec.ofNat 128
      ((List.range 8).countP fun j => ((x >>> (i * 8)) &&& low 8).getLsbD j) &&& low 8) <<< (i * 8))
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, low_bit (.inl rfl), BitVec.getLsbD_ofNat]
  have hb := byteOnes_le x i
  by_cases h : j < 8
  · have hc : ((List.range 8).countP fun j => ((x >>> (i * 8)) &&& low 8).getLsbD j) = byteOnes x i := by
      refine List.countP_congr fun j hj => ?_
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, low_bit (.inl rfl)]
      simp [List.mem_range.1 hj]
    rw [e, lane_fold (.inl rfl) _ _ _ (by omega), show (i * 8 + j) / 8 = i by omega,
      show (i * 8 + j) % 8 = j by omega, hc, BitVec.getLsbD_ofNat]
    simp [h, show i * 8 + j < 64 by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show byteOnes x i < 2 ^ 8 by omega)
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [h]

theorem bytes_sum (x : BitVec 128) (n : Nat) :
    (List.range (n * 8)).countP x.getLsbD = ((List.range n).map (byteOnes x)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.countP_append, ih, List.range_succ (n := n), List.map_append, List.sum_append,
      List.countP_map]
    simp [byteOnes, Function.comp_def]

/-- What `ADDV` computes on the low 8 bytes. -/
theorem addv_eq (y : BitVec 128) (f : Nat → Nat) (h : ∀ i, i < 8 → (y >>> (i * 8)) &&& low 8 = BitVec.ofNat 128 (f i)) :
    (List.range 8).foldl (fun acc i => acc + ((y >>> (i * 8)) &&& low 8)) 0#128 =
      BitVec.ofNat 128 ((List.range 8).map f).sum := by
  have go : ∀ n, n ≤ 8 → (List.range n).foldl (fun acc i => acc + ((y >>> (i * 8)) &&& low 8)) 0#128 =
      BitVec.ofNat 128 ((List.range n).map f).sum := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, h n (by omega)]
      simp [BitVec.ofNat_add]
  exact go 8 (Nat.le_refl _)

theorem ones_le (x : BitVec 64) : ones x ≤ 64 := by
  simpa [ones] using List.countP_le_length (p := x.getLsbD) (l := List.range 64)

theorem pop_eq (x : BitVec 64) :
    (List.range 8).foldl (fun acc i => acc + ((cnt (x.setWidth 128) >>> (i * 8)) &&& low 8)) 0#128 &&& low 8 =
      BitVec.ofNat 128 (ones x) := by
  have e : ones x = (List.range (8 * 8)).countP (x.setWidth 128).getLsbD := by
    refine List.countP_congr fun j hj => ?_
    have := List.mem_range.1 hj
    rw [BitVec.getLsbD_setWidth]
    simp [show j < 128 by omega]
  rw [addv_eq _ _ fun i hi => cnt_byte _ hi, ← bytes_sum, ← e]
  have := ones_le x
  have h8 : low 8 = 255#128 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [h8, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 255 % 2 ^ 128 = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

end ArmLower
