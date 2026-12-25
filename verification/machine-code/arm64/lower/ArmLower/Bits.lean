import ArmLower.Straight

/-!
# Facts about bits

What the model computes for bitfields, flags, wide moves and memory words, in the terms of `Code`.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

/-! ## Bitfields -/

theorem uu : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
theorem us : (BitfieldOp.UBFM == BitfieldOp.SBFM) = false := rfl
theorem su : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
theorem ss : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl

theorem bf_lsl (a b : BitVec 64) (k : Nat) (h : k < 64) :
    evalBitfield .W64 .UBFM a b ((64 - k) % 64) (63 - k) = b <<< k := by
  by_cases h0 : k = 0
  · subst h0; simp [evalBitfield, uu]
  · have e1 : (64 - k) % 64 = 64 - k := by omega
    have e2 : (63 - k) % 64 = 63 - k := by omega
    have e3 : ¬ 63 - k + 1 = 64 := by omega
    have e4 : 63 - k + 1 = 64 - k := by omega
    have e5 : 63 - k < 64 - k := by omega
    have e6 : 64 - (64 - k) = k := by omega
    have e7 : ¬ 64 - k = 64 := by omega
    simp [evalBitfield, uu, us, e1, e2, e4, e5, e6, e7]

theorem bf_lsr (a b : BitVec 64) (k : Nat) (h : k < 64) :
    evalBitfield .W64 .UBFM a b k 63 = b >>> k := by
  simp [evalBitfield, uu, Nat.mod_eq_of_lt h]

theorem bf_asr (a b : BitVec 64) (k : Nat) (h : k < 64) :
    evalBitfield .W64 .SBFM a b k 63 = b.sshiftRight k := by
  simp [evalBitfield, su, ss, Nat.mod_eq_of_lt h]

theorem mask_bit (n i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (Nat.shiftLeft 1 n - 1)).getLsbD i = decide (i < n) := by
  rw [BitVec.getLsbD_ofNat, show Nat.shiftLeft 1 n = 2 ^ n from Nat.one_shiftLeft n,
    Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem bf_ext (sg : Bool) (a b : BitVec 64) (n : Nat) (h0 : 0 < n) (hn : n ≤ 64) :
    evalBitfield .W64 (if sg then .SBFM else .UBFM) a b 0 (n - 1) = extend sg n b := by
  by_cases h : n = 64
  · subst h; cases sg <;> simp [evalBitfield, extend, uu, su, ss]
  have e1 : (n - 1) % 64 = n - 1 := by omega
  have e2 : n - 1 + 1 = n := by omega
  cases sg
  · simp only [evalBitfield, extend, e1, e2]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_mod, h, uu, us, beq_iff_eq, Bool.and_eq_true, ge_iff_le,
      Nat.zero_le, ite_true, Nat.sub_zero, e2, and_false, BitVec.ushiftRight_zero, show ¬ n = 0 by omega]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, mask_bit _ _ hi]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Bool.and_comm]
  · simp only [evalBitfield, extend, e1, e2]
    simp only [ite_true, Nat.zero_mod, h, su, ss, beq_iff_eq, Bool.and_eq_true, ge_iff_le, Nat.zero_le,
      Nat.sub_zero, e2, and_false, BitVec.ushiftRight_zero, ite_false, show ¬ n = 0 by omega]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit _ _ hi]
    simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last, hi, decide_true,
      Bool.true_and]
    by_cases hl : i < n
    · simp [hl]
    · have : n - 1 < n := by omega
      have ones : (0xffffffffffffffff#64).getLsbD i = true := by
        rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]
        exact decide_eq_true hi
      cases hb : b.getLsbD (n - 1) <;>
        simp only [hl, this, ones, ite_true, ite_false, decide_true, decide_false, Bool.and_false, Bool.and_true,
          Bool.not_false, Bool.and_self, Bool.false_or, BitVec.getLsbD_zero, Bool.false_eq_true]

/-! ## Flags -/

/-- The flags after `cmp a b`. -/
def flags (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem awc_sub (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, ite_true, BitVec.toNat_ofNat]
  omega

theorem awc_add (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    ite_false, BitVec.toNat_ofNat, Bool.false_eq_true]
  omega

theorem flags_z (a b : BitVec 64) : (flags a b).z = (a == b) := by
  have h := awc_sub a b
  have : (flags a b).z = ((AddWithCarry64 a (~~~b) true).1 == 0#64) := rfl
  rw [this, h, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e; exact (BitVec.sub_eq_iff_eq_add.1 e).trans (BitVec.zero_add _)
  · rintro rfl; exact BitVec.sub_self _

theorem flags_c (a b : BitVec 64) : (flags a b).c = b.ule a := by
  have : (flags a b).c = (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).msb := rfl
  rw [this, Bool.eq_iff_iff, BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.ule, decide_eq_true_eq]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

theorem flags_nv (a b : BitVec 64) : ((flags a b).n != (flags a b).v) = a.slt b := by
  have : ((flags a b).n != (flags a b).v) =
      (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb := by
    have : ∀ p q : Bool, (q != (p != q)) = p := by decide
    exact this _ _
  rw [this, BitVec.msb_eq_toInt, BitVec.slt, decide_eq_decide]
  have ha := a.toInt_lt; have ha' := a.le_toInt
  have hnot : (~~~b).toInt = -1 - b.toInt := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]; omega
  have hb := b.toInt_lt; have hb' := b.le_toInt
  rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), hnot]
  simp only [BitVec.toInt_one (show 1 < 65 by omega)]
  simp only [Int.add_bmod_bmod]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem code_holds (op : CmpOp) (a b : BitVec 64) :
    ConditionHolds (code op).1 (flags a b) = op.eval a b ∧
      ConditionHolds (code op).2 (flags a b) = !op.eval a b := by
  have hz := flags_z a b
  have hc := flags_c a b
  have hn := flags_nv a b
  have hle : a.ule b = !(b.ule a && !(a == b)) := by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.ule, Bool.not_and, Bool.not_not, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    omega
  have hsle : a.sle b = (a.slt b || (a == b)) := by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.sle, BitVec.slt, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toInt_inj]
    omega
  have hlt : a.ult b = !b.ule a := by
    rw [Bool.eq_iff_iff]
    simp only [BitVec.ule, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have hv : ((flags a b).n == (flags a b).v) = !a.slt b := by rw [← hn]; simp [bne]
  cases op <;>
    simp only [code, ConditionHolds, CmpOp.eval, hz, hc, hv, hle, hsle, hlt, bne, Bool.not_not, and_self] <;>
    cases a == b <;> cases a.slt b <;> simp

/-! ## Constants -/

/-- The low `16 * i` bits. -/
def lo (v : BitVec 64) (i : Nat) : BitVec 64 := (v.setWidth (16 * i)).setWidth 64

theorem lo_bit (v : BitVec 64) (i j : Nat) : (lo v i).getLsbD j = (decide (j < 16 * i) && v.getLsbD j) := by
  simp only [lo, BitVec.getLsbD_setWidth]
  by_cases h : j < 64
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem part_bit (v : BitVec 64) (i j : Nat) :
    (((part v i).setWidth 64) <<< (16 * i)).getLsbD j =
      (decide (j < 64) && (decide (16 * i ≤ j) && decide (j < 16 * (i + 1)) && v.getLsbD j)) := by
  simp only [part, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : j < 64
  · by_cases h1 : 16 * i ≤ j
    · have : 16 * i + (j - 16 * i) = j := by omega
      have e : (j - 16 * i < 16) = (j < 16 * (i + 1)) := by apply propext; omega
      have e2 : j - 16 * i < 64 := by omega
      have e3 : ¬ j < 16 * i := by omega
      simp [h, h1, this, e, e2, e3]
    · have e3 : j < 16 * i := by omega
      simp [h1, e3]
  · simp [h]

theorem lo_succ (v : BitVec 64) (i : Nat) :
    (lo v i &&& ~~~(0xffff#64 <<< (16 * i))) ||| ((part v i).setWidth 64) <<< (16 * i) = lo v (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, part_bit, lo_bit, lo_bit]
  by_cases h1 : j < 16 * i
  · have : ¬ 16 * i ≤ j := by omega
    have h2 : j < 16 * (i + 1) := by omega
    simp [h1, hj, h2]
  · have : 16 * i ≤ j := by omega
    simp [h1, hj, this]

theorem lo_skip (v : BitVec 64) (i : Nat) (h : part v i = 0) : lo v i = lo v (i + 1) := by
  rw [← lo_succ, h]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, lo_bit]
  by_cases h1 : j < 16 * i <;> simp [h1, hj]

theorem lo_one (v : BitVec 64) : ((part v 0).setWidth 64) <<< 0 = lo v 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := part_bit v 0 j
  rw [Nat.mul_zero] at this
  rw [this, lo_bit]; simp [hj]

theorem lo_four (v : BitVec 64) : lo v 4 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [lo_bit]; simp [hj]

/-! ## Memory words -/

theorem read8_upd (m : Mem) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 = upd m.read8 a v := by
  funext b; rw [read8_write8]; rfl

theorem plus (a : BitVec 64) (i j : Nat) (h : i + 1 = j) : a + BitVec.ofNat 64 i + 1 = a + BitVec.ofNat 64 j := by
  subst h; exact Feas.add_ofNat a i 1

theorem read_word (m : Mem) (a : BitVec 64) (w : IntWidth) (h : okW w = true) :
    m.readSized (memSize w) false a = BitVec.ofNat 64 (rdN m.read8 a w.byteSize) := by
  have e0 : a + 0#64 = a := BitVec.add_zero a
  have e1 : a + 1 = a + 1#64 := rfl
  have e2 := plus a 1 2 rfl; have e3 := plus a 2 3 rfl; have e4 := plus a 3 4 rfl
  have e5 := plus a 4 5 rfl; have e6 := plus a 5 6 rfl; have e7 := plus a 6 7 rfl
  cases w <;> first | exact absurd h (by decide) | skip
  all_goals
    simp only [memSize, IntWidth.byteSize, Mem.readSized, Mem.read16, Mem.read32, Mem.read64, rdN, e0, e1, e2, e3,
      e4, e5, e6, e7, Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat]
  · omega
  · have := (m.read8 a).isLt
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  · have := (m.read8 a).isLt; have := (m.read8 (a + 1#64)).isLt; have := (m.read8 (a + 2#64)).isLt
    repeat rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    omega
  · have := (m.read8 a).isLt; have := (m.read8 (a + 1#64)).isLt; have := (m.read8 (a + 2#64)).isLt
    have := (m.read8 (a + 3#64)).isLt; have := (m.read8 (a + 4#64)).isLt; have := (m.read8 (a + 5#64)).isLt
    have := (m.read8 (a + 6#64)).isLt
    repeat rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    omega

theorem byte (v : BitVec 64) (i : Nat) (k : Nat) (h : k = 2 ^ i) :
    v.extractLsb' i 8 = BitVec.ofNat 8 (v.toNat / k) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem byteT (n : Nat) (v : BitVec 64) (i : Nat) (h : i + 8 ≤ n) :
    (v.setWidth n).extractLsb' i 8 = v.extractLsb' i 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : i + j < n := by omega
  simp [this]

theorem write_word (m : Mem) (a : BitVec 64) (w : IntWidth) (h : okW w = true) (v : BitVec 64) :
    (m.writeSized (memSize w) a v).read8 = wrN m.read8 a w.byteSize v.toNat := by
  have e0 : a + 0#64 = a := BitVec.add_zero a
  have e1 : a + 1 = a + 1#64 := rfl
  have e2 := plus a 1 2 rfl; have e3 := plus a 2 3 rfl; have e4 := plus a 3 4 rfl
  have e5 := plus a 4 5 rfl; have e6 := plus a 5 6 rfl; have e7 := plus a 6 7 rfl
  cases w <;> first | exact absurd h (by decide) | skip
  · simp only [memSize, IntWidth.byteSize, Mem.writeSized, wrN, read8_upd]
    congr 1
  · simp only [memSize, IntWidth.byteSize, Mem.writeSized, Mem.write16, wrN, e0, e1, read8_upd, BitVec.truncate]
    simp only [byteT 16 v 0 (by decide), byteT 16 v 8 (by decide), byte _ 0 1 rfl, byte _ 8 256 rfl,
      Nat.div_one]
  · simp only [memSize, IntWidth.byteSize, Mem.writeSized, Mem.write32, wrN, e0, e1, e2, e3, read8_upd,
      Nat.div_div_eq_div_mul, BitVec.truncate, Nat.reduceMul]
    simp only [byteT 32 v 0 (by decide), byteT 32 v 8 (by decide), byteT 32 v 16 (by decide),
      byteT 32 v 24 (by decide), byte _ 0 1 rfl, byte _ 8 256 rfl, byte _ 16 65536 rfl, byte _ 24 16777216 rfl,
      Nat.div_one]
  · simp only [memSize, IntWidth.byteSize, Mem.writeSized, Mem.write64, wrN, e0, e1, e2, e3, e4, e5, e6, e7,
      read8_upd, Nat.div_div_eq_div_mul, Nat.reduceMul]
    simp only [byte _ 0 1 rfl, byte _ 8 256 rfl, byte _ 16 65536 rfl, byte _ 24 16777216 rfl,
      byte _ 32 4294967296 rfl, byte _ 40 1099511627776 rfl, byte _ 48 281474976710656 rfl,
      byte _ 56 72057594037927936 rfl, Nat.div_one]

theorem size_bytes (w : IntWidth) (h : okW w = true) : (memSize w).bytes = w.byteSize := by
  cases w <;> first | exact absurd h (by decide) | rfl

theorem write_keep {wr : BitVec 64 → Prop} (m : Mem) (a : BitVec 64) (w : IntWidth) (h : okW w = true)
    (v : BitVec 64) (hs : Span wr a w.byteSize) : Keep wr m (m.writeSized (memSize w) a v) := by
  have one : ∀ (m : Mem) i u, i < w.byteSize → Keep wr m (m.write8 (a + BitVec.ofNat 64 i) u) :=
    fun m i u hi => ⟨fun b => perm_write8 _ _ _ _, fun b hb => cells_write8 _ _ _ _ fun e => hb (e ▸ hs i hi)⟩
  have e0 : a + 0#64 = a := BitVec.add_zero a
  cases w <;> first | exact absurd h (by decide) | skip
  · have := one m 0 (v.truncate 8) (by decide)
    rwa [show a + BitVec.ofNat 64 0 = a from e0] at this
  · exact (one _ 0 _ (by decide)).trans (one _ 1 _ (by decide))
  · exact (((one _ 0 _ (by decide)).trans (one _ 1 _ (by decide))).trans (one _ 2 _ (by decide))).trans
      (one _ 3 _ (by decide))
  · exact (((((((one _ 0 _ (by decide)).trans (one _ 1 _ (by decide))).trans (one _ 2 _ (by decide))).trans
      (one _ 3 _ (by decide))).trans (one _ 4 _ (by decide))).trans (one _ 5 _ (by decide))).trans
      (one _ 6 _ (by decide))).trans (one _ 7 _ (by decide))

end ArmLower
