import LeanNative.Driver.LifeTorus
import LeanNative.Driver.LifeBandK

namespace LeanNative.Life
open Loop

def encoded (g : ByteArray) (p : Nat) : W := reduce8 fun j =>
  gather (rd .i64 g (8*p+j)) <<< (8*j)
def on (g : ByteArray) (i : Nat) := getB g i == 1

theorem bang (g : ByteArray) (i : Nat) (h : i < g.size) : getB g i = g.get! i := by
  cases g with | mk a => simp [ByteArray.get!,getB,h,show i < a.size from h,getElem!_pos]; rfl

theorem digit {n g} (b : Binary n g) (k : Nat) (hk : k < g.size) :
    (getB g k).toNat = (on g k).toNat := by
  unfold on; rcases b.2 _ hk with h|h <;> rw [h] <;> decide

theorem gather_spec {n g} (b : Binary n g) (k : Nat) (hk : 8*k+8 ≤ g.size) :
    let f := fun j => on g (8*k+j)
    gather (rd .i64 g k) = bits8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
  intro f; rw [← (pack8 ..).1]
  change gather (BitVec.ofNat 64 (readLE g (k*8) 8)) = _
  rw [Nat.mul_comm k 8]; simp only [readLE,Nat.mul_zero,Nat.add_zero,bytes8,f,
    digit b (8*k) (by omega),digit b (8*k+1) (by omega),digit b (8*k+2) (by omega),
    digit b (8*k+3) (by omega),digit b (8*k+4) (by omega),digit b (8*k+5) (by omega),
    digit b (8*k+6) (by omega),digit b (8*k+7) (by omega),Nat.add_assoc]

set_option maxHeartbeats 4000000 in
theorem bits_spec : ∀ a b c d e f g h : Bool, ∀ i : Fin 8,
    (bits8 a b c d e f g h).getLsbD i.val = [a,b,c,d,e,f,g,h][i.val]'(by simp) := by decide +kernel

theorem gather_bit {n g} (b : Binary n g) (k : Nat) (hk : 8*k+8 ≤ g.size) (j : Nat) (hj : j < 8) :
    (gather (rd .i64 g k)).getLsbD j = on g (8*k+j) := by
  rw [gather_spec b k hk]; dsimp only
  rw [bits_spec _ _ _ _ _ _ _ _ ⟨j,hj⟩]
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst j <;> rfl

theorem embed (x : W) (j i : Nat) (hi : i < 64) :
    (gather x <<< (8*j)).getLsbD i = (decide (i/8 = j) && (gather x).getLsbD (i%8)) := by
  have mask (k : Nat) : (255 : W).getLsbD k = decide (k < 8) := by
    change (BitVec.ofNat 64 (2^8-1)).getLsbD k = _
    rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]; simp; omega
  simp only [gather,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,mask]
  by_cases h : i / 8 = j
  · simp [h,show 8*j ≤ i by omega,show i-8*j = i%8 by omega,hi]
  · by_cases lo : i < 8*j
    · simp [lo,h]
    · simp [h,show ¬ i-8*j < 8 by omega]

theorem encoded_bit {n g} (b : Binary n g) (p : Nat) (hp : 64*p+64 ≤ g.size) (i : Nat) (hi : i < 64) :
    (encoded g p).getLsbD i = on g (64*p+i) := by
  have part (j : Nat) (hj : j < 8) :
      (gather (rd .i64 g (8*p+j)) <<< (8*j)).getLsbD i = (decide (i/8=j) && on g (64*p+i)) := by
    rw [embed (rd .i64 g (8*p+j)) j i hi,gather_bit b _ (by omega) _ (by omega)]
    by_cases h : i/8=j
    · rw [show 8*(8*p+j)+i%8=64*p+i by omega]
    · simp [h]
  unfold encoded reduce8
  simp only [BitVec.getLsbD_or]
  rw [part 0 (by decide),part 4 (by decide),part 2 (by decide),part 6 (by decide),
    part 1 (by decide),part 5 (by decide),part 3 (by decide),part 7 (by decide)]
  have h : i/8 = 0 ∨ i/8 = 1 ∨ i/8 = 2 ∨ i/8 = 3 ∨ i/8 = 4 ∨ i/8 = 5 ∨ i/8 = 6 ∨ i/8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp [h]

theorem encoded_row {w g} (b : Binary (64*w) g) (y x : Nat) (hy : y < 64*w) (hx : x < w) :
    rowWord (64*w) g y x (encoded g (y*w+x)) := by
  have h := Nat.mul_le_mul_right w (show y+1 ≤ 64*w by omega)
  rw [Nat.succ_mul] at h
  have size := b.1; rw [Nat.mul_left_comm (64*w) 64 w] at size
  intro i hi; rw [encoded_bit b _ (by omega) i hi,on,bang _ _ (by omega),atCell]
  rw [Nat.mul_left_comm y 64 w]; congr 2; omega

#print axioms encoded_row
end LeanNative.Life
