import LeanNative.Driver.CrcSchedule

/-! # The fold over 1024 bytes: its constants and its certificate, computed on `Nat` -/

namespace LeanNative.CrcFold
set_option maxRecDepth 4096

/-- `bitStep` on numbers, `n` times. -/
def powerFrom (n x : Nat) := Nat.fold n (fun _ _ x => (x >>> 1) ^^^ (if x%2=1 then 0x82f63b78 else 0)) x
theorem power_plus (n m x : Nat) : powerFrom (n+m) x = powerFrom m (powerFrom n x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc]; unfold powerFrom at *; rw [Nat.fold_succ,ih,Nat.fold_succ]
theorem power_mul (n m x : Nat) : powerFrom (n*m) x = Nat.fold m (fun _ _ y => powerFrom n y) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,power_plus,ih,Nat.fold_succ]

theorem far_low : power (8*1024+63) <<< 32 = farLow := by
  have e : power (8*1024+63) = powerFrom 63 (Nat.fold 64 (fun _ _ y => powerFrom 128 y) 0x80000000) := by
    rw [← power_mul,← power_plus]; rfl
  rw [e]; decide +kernel
theorem far_high : power (8*1024-1) <<< 32 = farHigh := by
  have e : power (8*1024-1) = powerFrom 127 (Nat.fold 63 (fun _ _ y => powerFrom 128 y) 0x80000000) := by
    rw [← power_mul,← power_plus]; rfl
  rw [e]; decide +kernel

theorem step_nat (x : B) : (bitStep x).toNat = (x.toNat >>> 1) ^^^ (if x.toNat%2=1 then 0x82f63b78 else 0) := by
  unfold bitStep
  rw [BitVec.toNat_xor,BitVec.toNat_ushiftRight]
  have e : x.getLsbD 0 = decide (x.toNat%2=1) := by simp [BitVec.getLsbD,Nat.testBit_zero]
  rw [e]; by_cases h : x.toNat%2=1 <;> simp [h]
theorem advance_nat (n : Nat) (x : B) : (advance n x).toNat = powerFrom n x.toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold advance powerFrom at *; rw [Nat.fold_succ,Nat.fold_succ,step_nat,ih]
theorem advance_far (x : B) : (advance (128+8*1024) x).toNat = Nat.fold 65 (fun _ _ y => powerFrom 128 y) x.toNat := by
  rw [advance_nat,show 128+8*1024 = 128*65 by rfl,power_mul]

theorem cert1024 : Cert 1024 := by
  refine certify _ ?_
  unfold atBit; rw [far_low,far_high]
  constructor
  all_goals
    apply BitVec.eq_of_toNat_eq
    rw [advance_nat,advance_far]
    decide +kernel
#print axioms cert1024
end LeanNative.CrcFold
