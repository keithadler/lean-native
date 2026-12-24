import LeanNative.Driver.LifeSweep

namespace LeanNative.Life
open Loop KRules

abbrev Grid := Nat → Nat → W
def flat (n : Nat) (f : Grid) (i : Nat) := f (i/n) (i%n)
def padded (w : Nat) (f : Grid) := flat (w+2) (fun y => pad w (f y))
def tall (f : Grid) := pad 64 (fun y => f y 0)
def space (w : Nat) := 64*w*(w+2)
def cells (w : Nat) := 64*w*w
structure Good (w : Nat) : Prop where
  pos : 0 < w
  lim : 64*w < 2^31
variable {w y x p : Nat} {s : St} {f : Grid}
theorem Good.room (g : Good w) : space w*16 < 2^64 ∧ cells w*64 < 2^63 := by
  have l := g.lim
  have a := Nat.mul_le_mul (show 64*w ≤ 2^31 by omega) (show w+2 ≤ 2^26 by omega)
  have b := Nat.mul_le_mul (show 64*w ≤ 2^31 by omega) (show w ≤ 2^25 by omega)
  unfold cells space; omega
theorem row_le (hy : y < 64*w) (n : Nat) : y*n+n ≤ 64*w*n := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hy
theorem flat_at {n i : Nat} (h : i < n) (f : Grid) (y : Nat) : flat n f (y*n+i) = f y i := by
  unfold flat; rw [Nat.mul_comm y,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
theorem padded_at (h : Has s 1 p (space w) (padded w f)) (hy : y < 64*w) :
    Has s 1 (p+y*(w+2)) (w+2) (pad w (f y)) := by
  intro i hi; have a := row_le hy (w+2); unfold space at h
  rw [Nat.add_assoc,h _ (by omega),padded,flat_at hi]

theorem window_large (h : Has s 1 p (space w) (padded w f)) (hy : y < 64*w) (i : Nat) (hx : x+i < w) :
    window (s.bufs.get 1) false (p+(y*(w+2)+1+x)) i = around w (f y) (x+i) := by
  have a := padded_at h hy
  let r := p+y*(w+2)
  have l : pad w (f y) (x+i) = f y (prev w (x+i)) := by
    unfold pad prev; rw [ite_eq_right (show x+i ≠ w+1 by omega)]; split <;> rfl
  have c : pad w (f y) (x+i+1) = f y (x+i) := by simp [pad,show x+i ≠ w by omega]
  have d : pad w (f y) (x+i+2) = f y (succ w (x+i)) := by
    unfold pad succ; rw [ite_eq_right (by omega)]; split <;> split <;> first | rfl | omega
  change Triple.mk (atW s 1 (p+(y*(w+2)+1+x)-1+i)) (atW s 1 (p+(y*(w+2)+1+x)+i))
    (atW s 1 (p+(y*(w+2)+1+x)+1+i)) = _
  rw [show p+(y*(w+2)+1+x)-1+i = r+(x+i) by unfold r;omega,
    show p+(y*(w+2)+1+x)+i = r+(x+i+1) by unfold r;omega,
    show p+(y*(w+2)+1+x)+1+i = r+(x+i+2) by unfold r;omega,
    a _ (by omega),a _ (by omega),a _ (by omega),l,c,d]; rfl

theorem window_small (h : Has s 1 p 66 (tall f)) (hi : x+y < 66) :
    window (s.bufs.get 1) true (p+x) y = around 1 (fun _ => tall f (x+y)) 0 := by
  -- The caller supplies the vertical lane index.
  have a := h _ hi
  change Triple.mk (atW s 1 (p+x+y)) (atW s 1 (p+x+y)) (atW s 1 (p+x+y)) = _
  rw [Nat.add_assoc,a]; rfl

theorem small_update (h : Has s 1 p 66 (tall f)) {i : Nat} (hi : x+i < 64) :
    update (s.bufs.get 1) true (p+(0+x)) (p+(1+x)) (p+(2+x)) i = generation 1 f (x+i) 0 := by
  unfold update generation
  rw [window_small h (by omega),window_small h (by omega),window_small h (by omega)]
  have a : tall f (0+x+i) = f (prev 64 (x+i)) 0 := by
    unfold tall pad prev; rw [Nat.zero_add,ite_eq_right (show x+i ≠ 64+1 by omega)]; split <;> rfl
  have b : tall f (1+x+i) = f (x+i) 0 := by
    unfold tall pad; rw [ite_eq_right (by omega),ite_eq_right (by omega),show 1+x+i-1=x+i by omega]
  have c : tall f (2+x+i) = f (succ 64 (x+i)) 0 := by
    unfold tall pad succ; rw [ite_eq_right (by omega),show 2+x+i-1=x+i+1 by omega]; split <;> split <;> first | rfl | omega
  rw [a,b,c]; rfl

#print axioms small_update
#print axioms window_large
#print axioms window_small
end LeanNative.Life
