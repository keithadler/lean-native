import LeanNative.Driver.CrcSchedule
namespace LeanNative.CrcFold
open Loop Backend.LLVMAst
abbrev Vec := Vector W 8
def pair (x : Vec) (i : Nat) (h : i < 4) := combine x[2*i] x[2*i+1]
theorem lo (x y : W) : low (combine x y) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [combine,wide,low,BitVec.truncate,BitVec.zeroExtend,hi]
theorem hi (x y : W) : high (combine x y) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [combine,wide,high,low,BitVec.truncate,BitVec.zeroExtend,hi,show 64+i < 128 by omega]
theorem px (a b : Vec) (i : Nat) (h : i < 4) :
    pair (Vector.zipWith VBin.xor.eval a b) i h = pair a i h ^^^ pair b i h := by
  simp only [pair,Vector.getElem_zipWith,VBin.eval,combine]
  rw [wide_lin _ _,show ∀ x y : W, wide (x ^^^ y) <<< 64 = (wide x <<< 64) ^^^ (wide y <<< 64) from top_lin]; apply exchange
def mulV (t : Bool) (x : Vec) (k : Nat) := products t x (Vector.replicate 8 (BitVec.ofNat 64 k))
theorem pm (t : Bool) (a : Vec) (k i : Nat) (h : i < 4) : pair (mulV t a k) i h =
    polyMul64 (if t then high (pair a i h) else low (pair a i h)) (BitVec.ofNat 64 k) := by
  unfold pair mulV products
  simp only [Vector.getElem_ofFn,Vector.getElem_replicate,lo,hi,show 2*i/2=i by omega,
    show (2*i+1)/2=i by omega,show 2*i%2=0 by omega,show (2*i+1)%2=1 by omega,
    Nat.mul_zero,Nat.mul_one,BitVec.ushiftRight_zero,Nat.mul_comm i 2]
  cases t <;> exact split_word _
def foldVec (d : Nat) (x y : Vec) := Vector.zipWith VBin.xor.eval y (Vector.zipWith VBin.xor.eval
  (mulV false x (power (8*d+63) <<< 32)) (mulV true x (power (8*d-1) <<< 32)))
theorem pf (d : Nat) (x y : Vec) (i : Nat) (h : i < 4) : pair (foldVec d x y) i h = join d (pair x i h) (pair y i h) := by
  unfold foldVec; rw [px,px,pm,pm]; rfl
theorem pack_bit (f : Nat → UInt8) (n i : Nat) (hi : i < 128) :
    (pack f n).getLsbD i = if i < 8*n then (f (i/8)).toNat.testBit (i%8) else false := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    unfold pack at *; rw [Nat.fold_succ,BitVec.getLsbD_xor,ih,BitVec.getLsbD_shiftLeft]
    by_cases h : i < 8*n
    · simp [h,show i < 8*(n+1) by omega]
    by_cases g : i < 8*(n+1)
    · simp [h,g,oct,BitVec.zeroExtend,show i/8=n by omega,show i%8=i-8*n by omega,
        hi,BitVec.getLsbD,Nat.mod_eq_of_lt (show (f n).toNat < 2^128 by have := (f n).toNat_lt; omega)]
    · have e := BitVec.getLsbD_of_ge (f n).toBitVec (i-8*n) (by omega)
      simp [h,g,oct,BitVec.zeroExtend,e]
theorem read_bit (b : ByteArray) (o n i : Nat) (h : i < 8*n) :
    (readLE b o n).testBit i = (get b (o+i/8)).toNat.testBit (i%8) := by
  induction n generalizing i o with
  | zero => omega
  | succ n ih =>
    rw [readLE,Nat.add_comm, Nat.testBit_two_pow_mul_add (i:=8) _ (getB b o).toNat_lt]
    split
    · rw [show i/8=0 by omega,show i%8=i by omega]; rfl
    · rw [ih _ _ (by omega),show o+1+(i-8)/8=o+i/8 by omega,show (i-8)%8=i%8 by omega]
def loadVec (b : ByteArray) (o : Nat) : Vec := Vector.ofFn fun i => BitVec.ofNat 64 (readLE b (o+i.val*8) 8)
theorem pl (b : ByteArray) (o i : Nat) (h : i < 4) : pair (loadVec b o) i h = chunk b o i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  unfold chunk; rw [pack_bit _ _ _ hj,ite_eq_left (by omega)]
  simp only [pair,loadVec,Vector.getElem_ofFn,combine,wide,BitVec.zeroExtend,BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat]
  by_cases e : j < 64
  · simp [e,hj,read_bit _ _ 8 j e,show 2*i*8=16*i by omega]
  · simp [e,hj,show j-64<64 by omega,show j-64<128 by omega,
      read_bit _ _ 8 (j-64) (by omega),show o+(2*i+1)*8+(j-64)/8=o+16*i+j/8 by omega,
      show (j-64)%8=j%8 by omega]
def shuf (m : List Nat) (x y : Vec) : Vec := Vector.ofFn fun i => (x ++ y).toArray.getD (maskAt m 8 i) 0
def rot (j : Nat) (x : Vec) := shuf ((List.range 8).map (·+j)) x x
theorem rot_get (x : Vec) (j i : Nat) (h : i < 8) (g : i+j < 8) : (rot j x)[i] = x[i+j] := by
  have lt : i+j < 16 := by omega
  simp [rot,shuf,maskAt,List.getD,Array.getD,lt,Nat.mod_eq_of_lt lt,Vector.getElem_append_left g]
theorem pr (x : Vec) (j i : Nat) (h : i < 4) (g : i+j < 4) :
    pair (rot (2*j) x) i h = pair x (i+j) g := by
  unfold pair; rw [rot_get _ _ _ _ (by omega),rot_get _ _ _ _ (by omega)]
  simp [Nat.mul_add, Nat.add_right_comm]
def rv (x : Vec) :=
  let r := Vector.zipWith VBin.xor.eval x (mulV false (mulV false x 0x4869ec38dea713f1) poly)
  mulV false (mulV true r 0x4869ec38dea713f1) poly
theorem finish_lane (x : Vec) : wide (rv x)[1] = reduce (pair x 0 (by decide)) := by
  have a (v : Vec) : high (pair v 0 (by decide)) = v[1] := hi _ _
  rw [← a]; unfold rv
  simp only [pm,px,ite_true,Bool.false_eq_true,ite_false,high_lin _ _]; rfl
end LeanNative.CrcFold
