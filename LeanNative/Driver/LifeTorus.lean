import LeanNative.Driver.LifeSource
import LeanNative.Driver.LifePack

namespace LeanNative.Life
open Loop

def atCell (n : Nat) (g : ByteArray) (y x : Nat) := g.get! (y*n+x) == 1
def rowWord (n : Nat) (g : ByteArray) (y x : Nat) (v : W) :=
  ∀ i, i < 64 → v.getLsbD i = atCell n g y (64*x+i)
def prev (n x : Nat) := if x = 0 then n-1 else x-1
def succ (n x : Nat) := if x+1 = n then 0 else x+1
def west (l c : W) := (c <<< 1) ||| (l >>> 63)
def east (c r : W) := (c >>> 1) ||| (r <<< 63)

theorem prev_mod (n x : Nat) (hx : x < n) : (x+n+0-1)%n = prev n x := by
  by_cases h : x=0
  · simp [prev,h,Nat.mod_eq_of_lt (show n-1 < n by omega)]
  · rw [show x+n+0-1 = (x-1)+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),prev,ite_eq_right h]
theorem mid_mod (n x : Nat) (hx : x < n) : (x+n+1-1)%n = x := by
  rw [Nat.add_sub_cancel,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
theorem succ_mod (n x : Nat) (hx : x < n) : (x+n+2-1)%n = succ n x := by
  rw [show x+n+2-1 = (x+1)+n by omega,Nat.add_mod_right,succ]
  split
  · rename_i h; rw [h,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem binary_at {n g} (b : Binary n g) {x y : Nat} (hx : x < n) (hy : y < n) :
    (g.get! (y*n+x)).toNat = (atCell n g y x).toNat := by
  have lt := Nat.mul_le_mul_right n (show y+1 ≤ n by omega)
  rw [Nat.succ_mul] at lt
  have h : y*n+x < g.size := by rw [b.1]; omega
  have e : g.get! (y*n+x) = getB g (y*n+x) := by
    cases g with | mk a => simp [ByteArray.get!,getB,h,show y*n+x < a.size from h,getElem!_pos]; rfl
  unfold atCell; rw [e]; rcases b.2 _ h with hz|hz <;> rw [hz] <;> decide

theorem neighbours_sum {n g} (b : Binary n g) (x y : Nat) (hx : x < n) (hy : y < n) :
    let c := fun j k => (atCell n g j k).toNat
    (neighbours n g x y).toNat = c (prev n y) (prev n x) + c (prev n y) x + c (prev n y) (succ n x) +
      c y (prev n x) + c y (succ n x) + c (succ n y) (prev n x) + c (succ n y) x + c (succ n y) (succ n x) := by
  have xp : prev n x < n := by unfold prev; split <;> omega
  have yp : prev n y < n := by unfold prev; split <;> omega
  have xs : succ n x < n := by unfold succ; split <;> omega
  have ys : succ n y < n := by unfold succ; split <;> omega
  simp only [neighbours,Nat.fold_succ,Nat.fold_zero,prev_mod _ _ hx,prev_mod _ _ hy,
    mid_mod _ _ hx,mid_mod _ _ hy,succ_mod _ _ hx,succ_mod _ _ hy]
  simp only [show ((0:Nat) != 1) = true by decide,show ((1:Nat) != 1) = false by decide,
    show ((2:Nat) != 1) = true by decide,Bool.true_or,Bool.false_or,ite_true,ite_false,
    Bool.false_eq_true,UInt8.toNat_add,UInt8.toNat_zero,binary_at b xp yp,binary_at b hx yp,binary_at b xs yp,
    binary_at b xp hy,binary_at b xs hy,binary_at b xp ys,binary_at b hx ys,binary_at b xs ys]
  have bound (j k) : (atCell n g j k).toNat ≤ 1 := by cases atCell n g j k <;> decide
  have := bound (prev n y) (prev n x); have := bound (prev n y) x; have := bound (prev n y) (succ n x)
  have := bound y (prev n x); have := bound y (succ n x); have := bound (succ n y) (prev n x)
  have := bound (succ n y) x; have := bound (succ n y) (succ n x); omega

structure Triple where
  l : W
  c : W
  r : W
def Triple.Valid (t : Triple) (w : Nat) (g : ByteArray) (y x : Nat) :=
  rowWord (64*w) g y (prev w x) t.l ∧ rowWord (64*w) g y x t.c ∧ rowWord (64*w) g y (succ w x) t.r

theorem shifted {w g y x t} (h : Triple.Valid t w g y x) (hx : x < w) (i : Nat) (hi : i < 64) :
    (west t.l t.c).getLsbD i = atCell (64*w) g y (prev (64*w) (64*x+i)) ∧
    (east t.c t.r).getLsbD i = atCell (64*w) g y (succ (64*w) (64*x+i)) := by
  have outside (a : W) (k : Nat) (hk : k ≥ 64) : a.getLsbD k = false := by
    cases e : a.getLsbD k; rfl; have := BitVec.lt_of_getLsbD e; omega
  simp only [west,east,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  constructor
  · by_cases z : i=0
    · subst i; change (false && _ || t.l.getLsbD 63) = _
      rw [Bool.false_and,Bool.false_or,h.1 63 (by decide)]; congr 1; unfold prev; split <;> split <;> omega
    · rw [outside t.l (63+i) (by omega),h.2.1 (i-1) (by omega)]
      have eq : 64*x+(i-1) = prev (64*w) (64*x+i) := by unfold prev; split <;> omega
      simp [eq,hi,z]
  · by_cases z : i=63
    · subst i; rw [outside t.c _ (by omega),h.2.2 _ (by omega)]
      have eq : 64*(succ w x)+(63-63) = succ (64*w) (64*x+63) := by unfold succ; split <;> split <;> omega
      rw [eq]; simp
    · simp [hi,show i < 63 by omega,h.2.1 (1+i) (by omega)]; congr 1; unfold succ; split <;> omega

def evolve (u m d : Triple) := rule m.c (count (west u.l u.c) u.c (east u.c u.r)
  (west m.l m.c) (east m.c m.r) (west d.l d.c) d.c (east d.c d.r))

theorem evolve_correct {w g y x u m d} (b : Binary (64*w) g) (hx : x < w) (hy : y < 64*w)
    (hu : Triple.Valid u w g (prev (64*w) y) x) (hm : Triple.Valid m w g y x)
    (hd : Triple.Valid d w g (succ (64*w) y) x) :
    rowWord (64*w) (step (64*w) g) y x (evolve u m d) := by
  intro i hi
  have xx : 64*x+i < 64*w := by omega
  have a := shifted hu hx i hi; have c := shifted hm hx i hi; have e := shifted hd hx i hi
  have eq := neighbours_sum b _ _ xx hy
  have get : (step (64*w) g).get! (y*(64*w)+(64*x+i)) = next (64*w) g (64*x+i) y := by
    rw [← step_get _ _ _ _ xx hy]
    have lt := Nat.mul_le_mul_right (64*w) (show y+1 ≤ 64*w by omega)
    rw [Nat.succ_mul] at lt
    have h : y*(64*w)+(64*x+i) < (step (64*w) g).size := by rw [(step_binary ..).1]; omega
    generalize step (64*w) g = s at *
    cases s with | mk z => simp [ByteArray.get!,getB,h,show y*(64*w)+(64*x+i)<z.size from h,getElem!_pos]; rfl
  rw [evolve,lane_rule _ _ _ _ _ _ _ _ _ i hi]
  simp only [bit,a.1,a.2,c.1,c.2,e.1,e.2,hu.2.1 i hi,hm.2.1 i hi,hd.2.1 i hi,← eq]
  simp only [atCell,get,next]; generalize neighbours _ _ _ _ = n; generalize g.get! _ = z
  have three : (n.toNat == 3) = (n == 3) := by
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,beq_iff_eq]; exact ⟨fun h => UInt8.toNat_inj.mp h,fun h => h ▸ rfl⟩
  have two : (n.toNat == 2) = (n == 2) := by
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,beq_iff_eq]; exact ⟨fun h => UInt8.toNat_inj.mp h,fun h => h ▸ rfl⟩
  rw [three,two]; split <;> simp_all

#print axioms evolve_correct
end LeanNative.Life
