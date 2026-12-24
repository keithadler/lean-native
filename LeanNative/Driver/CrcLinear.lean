import LeanNative.Driver.CrcFold

namespace LeanNative.CrcFold
open Backend.LLVMAst
abbrev B := BitVec 128
abbrev W := BitVec 64
def bitStep (x : B) : B := (x >>> 1) ^^^ (if x.getLsbD 0 then 0x82f63b78 else 0)
def advance (n : Nat) (x : B) := Nat.fold n (fun _ _ a => bitStep a) x
def Linear {a b : Nat} (f : BitVec a → BitVec b) := ∀ x y, f (x ^^^ y) = f x ^^^ f y
theorem exchange {n} (x y z t : BitVec n) : x ^^^ y ^^^ (z ^^^ t) = x ^^^ z ^^^ (y ^^^ t) := by
  rw [BitVec.xor_assoc,← BitVec.xor_assoc y,BitVec.xor_comm y,BitVec.xor_assoc,BitVec.xor_assoc]
theorem step_linear : Linear bitStep := by
  intro x y; unfold bitStep
  have eq : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _;simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_xor]
  rw [BitVec.getLsbD_xor,eq,exchange (x >>> 1)]
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> simp
theorem advance_linear (n : Nat) : Linear (advance n) := by
  intro x y; induction n with
  | zero => rfl
  | succ n ih => unfold advance at *; simp only [Nat.fold_succ,ih,step_linear _ _]
theorem plus (n m : Nat) (x : B) : advance (n+m) x = advance m (advance n x) := by
  induction m with
  | zero => rfl
  | succ m ih => change bitStep (advance (n+m) x) = bitStep (advance m (advance n x));rw [ih]
theorem mul_aux (k : W) (n : Nat) : Linear (fun x : W => Nat.fold n (fun j _ r => if k.getLsbD j then r ^^^ (x.zeroExtend 128 <<< j) else r) 0) := by
  intro x y
  induction n with
  | zero => change (0 : B) = 0 ^^^ 0;decide
  | succ n ih =>
    simp only [Nat.fold_succ,ih]; split
    · have eq : (x ^^^ y).zeroExtend 128 <<< n = (x.zeroExtend 128 <<< n) ^^^ (y.zeroExtend 128 <<< n) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_xor]
        by_cases h : i<n <;> simp [h,hi,show i-n < 128 by omega]
      rw [eq,exchange]
    · rfl
theorem mul_linear (k : W) : Linear (fun x : W => polyMul64 x k) := mul_aux k 64

theorem Linear.zero {a b} {f : BitVec a → BitVec b} (h : Linear f) : f 0 = 0 := by
  simpa using h 0 0
def basis (n j : Nat) := (1 : BitVec n) <<< j
theorem basis_ext {n m} {f g : BitVec n → BitVec m} (a : Linear f) (b : Linear g)
    (h : ∀ j : Fin n, f (basis n j.val) = g (basis n j.val)) (x : BitVec n) : f x = g x := by
  have go (k : Nat) (hk : k ≤ n) (y : BitVec n) (e : ∀ j, k ≤ j → j < n → y.getLsbD j = false) : f y = g y := by
    induction k generalizing y with
    | zero =>
      have z : y = 0 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [e i (by omega) hi]
      rw [z,a.zero,b.zero]
    | succ k ih =>
      let u := if y.getLsbD k then basis n k else 0
      have hu : f u = g u := by unfold u; split; exact h ⟨k,hk⟩;rw [a.zero,b.zero]
      have low : ∀ j, k ≤ j → j < n → (y ^^^ u).getLsbD j = false := by
        intro j hj hn; unfold u basis; rw [BitVec.getLsbD_xor]
        by_cases q : j=k
        · subst j; cases y.getLsbD k <;> simp [hn]
        · rw [e j (by omega) hn]; split <;> simp [hn,show j-k ≠ 0 by omega]
      have r := ih (by omega) _ low
      rw [a _ _,b _ _,hu] at r
      simpa [BitVec.xor_assoc] using congrArg (· ^^^ g u) r
  exact go n (by omega) x (by intro j hj hn;omega)

end LeanNative.CrcFold
