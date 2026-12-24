import LeanNative.Driver.CrcLinear

namespace LeanNative.CrcFold
open Backend.LLVMAst

def low (x : B) : W := x.truncate 64
def high (x : B) : W := low (x >>> 64)
def wide (x : W) : B := x.zeroExtend 128
def combine (x y : W) : B := wide x ^^^ (wide y <<< 64)
def folded (d : Nat) (x y : W) : B :=
  polyMul64 x (BitVec.ofNat 64 (power (8*d+63) <<< 32)) ^^^
  polyMul64 y (BitVec.ofNat 64 (power (8*d-1) <<< 32))
def red (x : W) := high (polyMul64 (low (polyMul64 x 0x4869ec38dea713f1)) (BitVec.ofNat 64 poly))
theorem low_lin : Linear low := by
  intro x y; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [low,BitVec.truncate,hi]
theorem high_lin : Linear high := by
  intro x y; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [high,low,BitVec.truncate,hi]
theorem wide_lin : Linear wide := by
  intro x y; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [wide,BitVec.zeroExtend,hi]
theorem top_lin : Linear (fun x : W => wide x <<< 64) := by
  intro x y; apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only; rw [wide_lin x y]; by_cases h : i<64 <;> simp [h,hi]
theorem red_lin : Linear red := by
  intro x y; simp only [red,mul_linear _ _ _,low_lin _ _,high_lin _ _]
theorem Linear.comp {a b c} {f : BitVec a → BitVec b} {g : BitVec b → BitVec c}
    (hg : Linear g) (hf : Linear f) : Linear (fun x => g (f x)) := by intro x y; dsimp only; rw [hf _ _,hg _ _]

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
theorem reduce_identity (x : W) : wide (red x) = advance 64 (wide x) := by
  exact basis_ext (wide_lin.comp red_lin) ((advance_linear 64).comp wide_lin) (by decide +kernel) x

def Cert (d : Nat) := ∀ j : Fin 64,
    advance 128 (polyMul64 (basis 64 j.val) (BitVec.ofNat 64 (power (8*d+63) <<< 32))) =
      advance (128+8*d) (wide (basis 64 j.val)) ∧
    advance 128 (polyMul64 (basis 64 j.val) (BitVec.ofNat 64 (power (8*d-1) <<< 32))) =
      advance (128+8*d) (wide (basis 64 j.val) <<< 64)


theorem fold_identity {d : Nat} (h : Cert d) (x y : W) (z : B) :
    advance 128 (z ^^^ folded d x y) = advance 128 z ^^^ advance (128+8*d) (combine x y) := by
  have l := basis_ext ((advance_linear 128).comp (mul_linear (BitVec.ofNat 64 (power (8*d+63) <<< 32))))
    ((advance_linear (128+8*d)).comp wide_lin) (fun i => (h i).1) x
  have r := basis_ext ((advance_linear 128).comp (mul_linear (BitVec.ofNat 64 (power (8*d-1) <<< 32))))
    ((advance_linear (128+8*d)).comp top_lin) (fun i => (h i).2) y
  unfold folded combine
  rw [advance_linear _ _ _,advance_linear _ _ _,l,r,advance_linear (128+8*d) _ _]

#print axioms fold_identity
#print axioms reduce_identity

end LeanNative.CrcFold
