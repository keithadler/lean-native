import LeanNative.Driver.CrcSource

namespace LeanNative.CrcFold
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

open Backend.LLVMAst
theorem basis_wide (j : Nat) (hj : j < 64) : wide (basis 64 j) = (1 : B) <<< j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases e : i = j
  · subst i; simp [wide,basis,BitVec.zeroExtend,hj,hi]
  · by_cases h : i < j
    · simp [wide,basis,BitVec.zeroExtend,h]
    · simp [wide,basis,BitVec.zeroExtend,show i-j ≠ 0 by omega]

theorem step_basis (j : Nat) (h : j < 127) : bitStep ((1 : B) <<< (j+1)) = (1 : B) <<< j := by
  apply shift_once; apply BitVec.eq_of_getLsbD_eq; intro i _; simp [show 127-j ≠ 0 by omega]

theorem step_mul (j : Nat) (h : j+1 < 64) (k : W) :
    bitStep (polyMul64 (basis 64 (j+1)) k) = polyMul64 (basis 64 j) k := by
  unfold polyMul64
  change bitStep (Nat.fold 64 (fun i _ r => if k.getLsbD i then r ^^^ (wide (basis 64 (j+1)) <<< i) else r) 0) =
    Nat.fold 64 (fun i _ r => if k.getLsbD i then r ^^^ (wide (basis 64 j) <<< i) else r) 0
  rw [basis_wide _ h,basis_wide j (by omega)]
  suffices aux : ∀ n : Nat, n ≤ 64 → bitStep (Nat.fold n (fun i _ r => if k.getLsbD i then r ^^^ (((1 : B) <<< (j+1)) <<< i) else r) 0) =
      Nat.fold n (fun i _ r => if k.getLsbD i then r ^^^ (((1 : B) <<< j) <<< i) else r) 0 from aux 64 (by decide)
  intro n le
  induction n with
  | zero => exact step_linear.zero
  | succ n ih =>
    rw [Nat.fold_succ,Nat.fold_succ]; split
    · rw [step_linear _ _,ih (by omega),← BitVec.shiftLeft_add,← BitVec.shiftLeft_add,
        show j+1+n = j+n+1 by omega,step_basis _ (by omega)]
    · exact ih (by omega)

theorem commute (n : Nat) (x : B) : bitStep (advance n x) = advance n (bitStep x) := by
  change advance 1 (advance n x) = advance n (advance 1 x)
  rw [← plus,← plus,Nat.add_comm]

def atBit (d j : Nat) :=
  advance 128 (polyMul64 (basis 64 j) (BitVec.ofNat 64 (power (8*d+63) <<< 32))) =
    advance (128+8*d) (wide (basis 64 j)) ∧
  advance 128 (polyMul64 (basis 64 j) (BitVec.ofNat 64 (power (8*d-1) <<< 32))) =
    advance (128+8*d) (wide (basis 64 j) <<< 64)

theorem certify (d : Nat) (a : atBit d 63) : Cert d := by
  have go (n : Nat) (hn : n ≤ 63) : atBit d (63-n) := by
    induction n with
    | zero => exact a
    | succ n ih =>
      let j := 63-(n+1)
      have h : j+1 < 64 := by unfold j; omega
      have prev := ih (by omega)
      rw [show 63-n = j+1 by unfold j; omega] at prev
      have l := congrArg bitStep prev.1
      have r := congrArg bitStep prev.2
      rw [commute,commute,step_mul _ h,basis_wide _ h,step_basis _ (by omega)] at l
      rw [commute,commute,step_mul _ h,basis_wide _ h,← BitVec.shiftLeft_add,
        show j+1+64 = j+64+1 by omega,step_basis _ (by omega),BitVec.shiftLeft_add] at r
      change atBit d j; unfold atBit; rw [basis_wide _ (by omega)]; exact ⟨l,r⟩
  intro i; have e := go (63-i.val) (by omega); rw [show 63-(63-i.val) = i.val by omega] at e; exact e

theorem cert16 : Cert 16 := certify _ (by unfold atBit; decide +kernel)
theorem cert32 : Cert 32 := certify _ (by unfold atBit; decide +kernel)
theorem cert64 : Cert 64 := certify _ (by unfold atBit; decide +kernel)
theorem cert128 : Cert 128 := certify _ (by unfold atBit; decide +kernel)
theorem cert256 : Cert 256 := certify _ (by unfold atBit; decide +kernel)
#print axioms cert256
end LeanNative.CrcFold
