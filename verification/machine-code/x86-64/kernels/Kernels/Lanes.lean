module

public import Kernels.Wide

/-! The bits and lanes of vector values, and what the last step of a vector instruction writes. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Sem X86.Insn
variable {n m w : Nat} {r : Regs} {env : Env}

/-! ## Bits -/

theorem getLsbD_splice (x : Bits n) (lo : Nat) (y : Bits m) (i : Nat) :
    (x.splice lo y).getLsbD i =
      if lo ≤ i ∧ i < lo + m ∧ i < n then y.getLsbD (i - lo) else x.getLsbD i := by
  simp only [Bits.splice, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Bits.zext,
    BitVec.getLsbD_setWidth, getLsbD_slice]
  by_cases small : i < n
  · by_cases lt : i < lo
    · simp [lt, show ¬ lo ≤ i by omega]
    · by_cases hi : i < lo + m
      · have e : lo + (i - lo) = i := by omega
        simp [lt, show lo ≤ i by omega, hi, small, show i - lo < n by omega,
          show i - lo < m by omega, e]
      · have : y.getLsbD (i - lo) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [hi, show ¬ i - lo < m by omega, this]
  · simp [small, BitVec.getLsbD_of_ge x i (by omega)]

/-- A value from its lanes. -/
theorem lanes_ext {x y : Bits n} (pos : 0 < w) (whole : n % w = 0)
    (same : ∀ i < n / w, x.lane w i = y.lane w i) : x = y := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  have k : i / w < n / w := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)]; exact lt
  have e := congrArg (·.getLsbD (i % w)) (same _ k)
  simp only [getLsbD_lane, Nat.mod_lt _ pos, decide_true, Bool.true_and, Nat.div_add_mod] at e
  exact e

theorem testBit_lanes (bs : List (Bits w)) (pos : 0 < w) (i : Nat) :
    (bs.foldr (fun (b : Bits w) v => b.toNat + 2 ^ w * v) 0).testBit i =
      (bs.getD (i / w) 0#w).getLsbD (i % w) := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldr_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ b.isLt]
    split
    · next lt => rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; rfl
    · next ge =>
      have ge : w ≤ i := by omega
      rw [ih, Nat.div_eq_sub_div pos ge, List.getD_cons_succ, Nat.mod_eq_sub_mod ge]

theorem lane_ofLanes {f : Nat → Bits w} {i : Nat} (pos : 0 < w) (lt : i < n / w) :
    (Bits.ofLanes n w f).lane w i = f i := by
  refine BitVec.eq_of_getLsbD_eq fun j small => ?_
  have inside : w * i + j < n := by
    have := Nat.mul_le_mul_left w (show i + 1 ≤ n / w from lt)
    have := Nat.mul_div_le n w
    rw [Nat.mul_add] at *; omega
  have q : (w * i + j) / w = i := by
    rw [Nat.mul_add_div pos, Nat.div_eq_of_lt small, Nat.add_zero]
  have m : (w * i + j) % w = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  rw [getLsbD_lane, Bits.ofLanes, Bits.ofList]
  show (_ && (BitVec.ofNat n _).getLsbD _) = _
  rw [BitVec.getLsbD_ofNat]
  have t := testBit_lanes ((List.range (n / w)).map f) pos (w * i + j)
  rw [q, m] at t
  simp only [small, inside, decide_true, Bool.true_and]
  refine t.trans ?_
  simp [List.getD_eq_getElem?_getD, lt]

theorem lane_zipLanes {f : Bits w → Bits w → Bits w} {x y : Bits n} {i : Nat} (pos : 0 < w)
    (lt : i < n / w) : (zipLanes w f x y).lane w i = f (x.lane w i) (y.lane w i) :=
  lane_ofLanes pos lt

theorem lane_replicate {x : Bits w} {i : Nat} (pos : 0 < w) (lt : i < n / w) :
    (replicate n x).lane w i = x := lane_ofLanes pos lt

/-- The lanes in the list come from `x`, the others stay. -/
theorem getLsbD_setLanes (rest x : Bits n) (pos : 0 < w) (lanes : List Nat) (i : Nat) :
    (setLanes rest (lanes.map fun k => (k, x.lane w k))).getLsbD i =
      if i / w ∈ lanes then x.getLsbD i else rest.getLsbD i := by
  rw [setLanes, List.foldl_map]
  induction lanes generalizing rest with
  | nil => simp
  | cons k lanes ih =>
    rw [List.foldl_cons, ih, getLsbD_splice, getLsbD_lane]
    by_cases tail : i / w ∈ lanes
    · simp [tail]
    simp only [tail, List.mem_cons, or_false, ite_false]
    by_cases here : i / w = k
    · subst here
      have lo : w * (i / w) ≤ i := Nat.mul_div_le i w
      have hi : i < w * (i / w) + w := by
        have := Nat.lt_mul_div_succ i pos; rw [Nat.mul_add] at this; omega
      by_cases small : i < n
      · simp [lo, hi, small, show i - w * (i / w) < w by omega,
          show w * (i / w) + (i - w * (i / w)) = i by omega]
      · simp [small, BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge rest i (by omega)]
    · rw [ite_eq_right, ite_eq_right here]
      rintro ⟨lo, hi, _⟩
      exact here (by rw [Nat.div_eq_iff pos]; rw [Nat.mul_comm]; omega)

theorem setLanes_all (rest x : Bits n) (pos : 0 < w) (whole : n % w = 0) :
    setLanes rest ((List.range (n / w)).map fun k => (k, x.lane w k)) = x := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [getLsbD_setLanes _ _ pos, ite_eq_left]
  rw [List.mem_range, Nat.div_lt_iff_lt_mul pos, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)]
  exact lt

theorem splice_zext (x : Bits 512) (y : Bits n) :
    x.splice 0 (Bits.zext 512 (Bits.splice (0#512) 0 y)) = Bits.zext 512 y := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  simp only [getLsbD_splice, Bits.zext, BitVec.getLsbD_setWidth]
  by_cases inside : i < n
  · simp [lt, inside]
  · simp [lt, inside, BitVec.getLsbD_of_ge y i (by omega)]

/-! ## Registers -/

/-- What a value of a 128, 256 or 512-bit instruction leaves in the 512-bit register. -/
def setVReg (r : Regs) (v : VReg) (x : Bits 512) : Regs := { r with vec := r.vec.set v x }

theorem writeVec_eq {encoding : Encoding} {v : VReg} {x : Bits n} (modern : encoding ≠ .legacy)
    (wide : r.xcr0.zmmHi256 = true) :
    writeVec encoding v x env r = .ret ((), setVReg r v (Bits.zext 512 x)) := by
  have e : (encoding == .legacy) = false := by cases encoding <;> first | rfl | exact absurd rfl modern
  rw [← splice_zext (r.vec.get v) x]
  simp only [writeVec, e]
  show Prog.ret ((), { r with vec := r.vec.set v ((r.vec.get v).splice 0
    (Bits.zext (if r.xcr0.zmmHi256 then 512 else 256) _)) }) = _
  rw [wide]
  rfl

/-- An instruction without a mask writes all lanes and clears the bits above them. -/
theorem writeLanes_eq {encoding : Encoding} {length : Length} {lane : Size} {v : VReg} {x : Bits n}
    (modern : encoding ≠ .legacy) (big : 128 ≤ n) (whole : n % lane.bits = 0)
    (wide : r.xcr0.zmmHi256 = true) :
    writeLanes ⟨encoding, length, lane, .none⟩ v x env r =
      .ret ((), setVReg r v (Bits.zext 512 x)) := by
  have pos : 0 < lane.bits := by cases lane <;> decide
  show writeVec encoding v (Bits.zext (max n 128) (setLanes (Bits.zext n (r.vec.get v))
    ((List.range (n / lane.bits)).map fun i => (i, x.lane lane.bits i)))) env r = _
  rw [setLanes_all _ _ pos whole, writeVec_eq modern wide]
  congr 3
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  simp only [Bits.zext, BitVec.getLsbD_setWidth]
  by_cases inside : i < n
  · simp [show i < max n 128 by omega]
  · simp [BitVec.getLsbD_of_ge x i (by omega)]

theorem readVec_eq {v : VReg} : readVec n v env r = .ret (Bits.zext n (r.vec.get v), r) := rfl

theorem zext_self (x : Bits n) : Bits.zext n x = x := BitVec.setWidth_eq x

end Kernels
