import LeanNative.Driver.LifeMemory

namespace LeanNative.Life
open Loop KRules

theorem row_unique {n g y x a b} (ha : rowWord n g y x a) (hb : rowWord n g y x b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi; rw [ha i hi,hb i hi]

theorem byte_word {n g} (b : Binary n g) (k : Nat) (hk : 8*k+8 ≤ g.size) :
    expand (gather (word g k)) = word g k := by
  let f := fun j => on g (8*k+j)
  have e : word g k = bytes8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
    change BitVec.ofNat 64 (readLE g (k*8) 8) = _
    rw [Nat.mul_comm k 8]; simp only [readLE,Nat.mul_zero,Nat.add_zero,bytes8,f,
      digit b (8*k) (by omega),digit b (8*k+1) (by omega),digit b (8*k+2) (by omega),
      digit b (8*k+3) (by omega),digit b (8*k+4) (by omega),digit b (8*k+5) (by omega),
      digit b (8*k+6) (by omega),digit b (8*k+7) (by omega),Nat.add_assoc]
  rw [e,(pack8 ..).1,(pack8 ..).2]

theorem decode {n g} (b : Binary n g) (p : Nat) (hp : 64*p+64 ≤ g.size) (j : Nat) (hj : j < 8) :
    expand (encoded g p >>> (8*j)) = word g (8*p+j) := by
  have eq (k : Nat) (hk : k < 8) : (encoded g p >>> (8*j)).getLsbD k =
      (gather (word g (8*p+j))).getLsbD k := by
    rw [BitVec.getLsbD_ushiftRight,encoded_bit b p hp _ (by omega)]
    unfold word; rw [gather_bit b _ (by omega) _ hk]
    congr 1; omega
  exact ((octet _).1.trans (show eight (encoded g p >>> (8*j)) = eight (gather (word g (8*p+j))) by
    unfold eight; rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),
      eq 5 (by decide),eq 6 (by decide),eq 7 (by decide)])).trans
    ((octet _).1.symm.trans (byte_word b _ (by omega)))

def expanded (x : W) : Vector W 8 := Vector.ofFn fun j => expand (x >>> (8*j.val))

theorem unpack_word {n g} (b : Binary n g) (p : Nat) (hp : 64*p+64 ≤ g.size) :
    expanded (encoded g p) = loadV g (8*p) := by
  apply Vector.ext; intro j hj
  change (Vector.ofFn fun k : Fin 8 => expand (encoded g p >>> (8*k.val)))[j] =
    (Vector.ofFn fun k : Fin 8 => word g (8*p+k.val))[j]
  rw [Vector.getElem_ofFn,Vector.getElem_ofFn]; exact decode b p hp j hj

#print axioms unpack_word
end LeanNative.Life
