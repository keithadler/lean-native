import LeanNative.Driver.LifeRule

namespace LeanNative.Life

def magic : W := 0x0002040810204081
def gather (x : W) : W := ((x * magic) >>> 49) &&& 255
def expand (x : W) : W :=
  (((x &&& 126) * magic) &&& 0x1010101010100) ||| ((x &&& 1) ||| ((x &&& 128) <<< 49))

def bytes8 (a b c d e f g h : Bool) : W := BitVec.ofNat 64
  (a.toNat + 256*(b.toNat + 256*(c.toNat + 256*(d.toNat + 256*(e.toNat +
    256*(f.toNat + 256*(g.toNat + 256*h.toNat)))))))
def bits8 (a b c d e f g h : Bool) : W := BitVec.ofNat 64
  (a.toNat + 2*(b.toNat + 2*(c.toNat + 2*(d.toNat + 2*(e.toNat +
    2*(f.toNat + 2*(g.toNat + 2*h.toNat)))))))

set_option maxHeartbeats 4000000 in
theorem pack8 : ∀ a b c d e f g h : Bool,
    gather (bytes8 a b c d e f g h) = bits8 a b c d e f g h ∧
    expand (bits8 a b c d e f g h) = bytes8 a b c d e f g h := by decide +kernel

theorem expand_mask (x : W) : expand x = expand (x &&& 255) := by
  unfold expand
  simp only [BitVec.and_assoc]; rfl

def eight (x : W) := bytes8 (x.getLsbD 0) (x.getLsbD 1) (x.getLsbD 2) (x.getLsbD 3)
  (x.getLsbD 4) (x.getLsbD 5) (x.getLsbD 6) (x.getLsbD 7)

set_option maxHeartbeats 4000000 in
theorem digits : ∀ i : Fin 256, let x := BitVec.ofNat 64 i.val
    expand x = eight x ∧ gather (eight x) = x := by decide +kernel

theorem octet (x : W) : expand x = eight x ∧ gather (eight x) = x &&& 255 := by
  have lt : (x &&& 255).toNat < 256 := by
    rw [BitVec.toNat_and]; exact Nat.lt_succ_of_le (Nat.and_le_right ..)
  have h := digits ⟨_,lt⟩
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have e : eight (x &&& 255) = eight x := by
    simp [eight]
  rw [e,← expand_mask] at h; exact h

def chunk (x : W) (j : Nat) := (x >>> (8*j)) &&& 255
def piece (x : W) (j : Nat) := chunk x j <<< (8*j)
def reduce8 (f : Nat → W) := ((f 0 ||| f 4) ||| (f 2 ||| f 6)) ||| ((f 1 ||| f 5) ||| (f 3 ||| f 7))

theorem piece_bit (x : W) (j i : Nat) (hi : i < 64) :
    (piece x j).getLsbD i = (decide (i/8 = j) && x.getLsbD i) := by
  have mask (k : Nat) : (255 : W).getLsbD k = decide (k < 8) := by
    change (BitVec.ofNat 64 (2^8-1)).getLsbD k = _
    rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]; simp; omega
  simp only [piece,chunk,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,mask,BitVec.getLsbD_ushiftRight]
  by_cases h : i / 8 = j
  · simp [h,show 8*j ≤ i by omega,show i-8*j < 8 by omega,show 8*j+(i-8*j)=i by omega,hi]
  · by_cases lo : i < 8*j
    · simp [lo,h]
    · simp [h,show ¬ i-8*j < 8 by omega]

theorem pack_unpack (x : W) :
    reduce8 (fun j => gather (expand (x >>> (8*j))) <<< (8*j)) = x := by
  have p (j : Nat) : gather (expand (x >>> (8*j))) <<< (8*j) = piece x j := by
    rw [(octet _).1,(octet _).2]; rfl
  simp only [p]; apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [reduce8,BitVec.getLsbD_or,piece_bit x _ _ hi]
  have h : i/8 = 0 ∨ i/8 = 1 ∨ i/8 = 2 ∨ i/8 = 3 ∨ i/8 = 4 ∨ i/8 = 5 ∨ i/8 = 6 ∨ i/8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp [h]

#print axioms pack8
#print axioms pack_unpack
end LeanNative.Life
