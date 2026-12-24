import LeanNative.Driver.LifeEncode

namespace LeanNative.Life
open Loop KRules

def allBits : W := BitVec.ofNat 64 (2^64-1)
theorem masks (a b c d e : W) :
    (allBits &&& a &&& b &&& (c ^^^ allBits) &&& (d ^^^ allBits)) |||
    (e &&& (a ^^^ allBits) &&& b &&& (c ^^^ allBits) &&& (d ^^^ allBits)) = rule e ⟨a,b,c,d⟩ := by
  have inv (x : W) : x ^^^ allBits = ~~~x := by
    change x ^^^ BitVec.allOnes 64 = _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_xor,BitVec.getLsbD_allOnes,BitVec.getLsbD_not]; simp [hi]
  rw [inv,inv,inv,show allBits = BitVec.allOnes 64 by rfl,BitVec.allOnes_and]; rfl

def reg (s : St) (j : Nat) : W := (q j).eval s.vars
def setR (s : St) (j : Nat) (x : W) := s.setVar (.i64,j) x
theorem reg_write (s : St) (j : Nat) (x : W) (i : Nat) :
    reg (setR s j x) i = if i=j then x else reg s i := by
  by_cases e : i=j
  · subst i; rw [ite_eq_left rfl]; exact setVar_same ..
  · rw [ite_eq_right e]; exact setVar_ne _ _ (by simp [e])

def addR (s : St) (j : Nat) (a b c : W) := setR (setR s j (sum3 a b c)) (j+1) (carry a b c)
def leftR (s : St) (j : Nat) := west (reg s (j+1)) (reg s j)
def rightR (s : St) (j : Nat) := east (reg s j) (reg s (j+2))
def computeR (s : St) :=
  let a := addR s 30 (leftR s 12) (reg s 12) (rightR s 12)
  let b := addR a 32 (leftR a 15) (rightR a 15) (leftR a 18)
  let c := addR b 34 (reg b 18) (rightR b 18) (reg b 30)
  let d := addR c 36 (reg c 32) (reg c 34) 0
  let e := addR d 38 (reg d 31) (reg d 33) (reg d 35)
  let f := addR e 40 (reg e 37) (reg e 38) 0
  addR f 42 (reg f 39) (reg f 41) 0

def rowR (s : St) (j : Nat) : Triple := ⟨reg s (j+1),reg s j,reg s (j+2)⟩
def outputR (s : St) :=
  let a := reg s 36; let b := reg s 40; let c := reg s 42; let d := reg s 43
  (allBits &&& a &&& b &&& (c ^^^ allBits) &&& (d ^^^ allBits)) |||
    (reg s 15 &&& (a ^^^ allBits) &&& b &&& (c ^^^ allBits) &&& (d ^^^ allBits))

set_option maxHeartbeats 2000000 in
theorem computeR_correct (s : St) : outputR (computeR s) = evolve (rowR s 12) (rowR s 15) (rowR s 18) := by
  unfold outputR; dsimp only; rw [masks]
  simp [computeR,addR,leftR,rightR,reg_write]
  rfl

#print axioms computeR_correct
end LeanNative.Life
