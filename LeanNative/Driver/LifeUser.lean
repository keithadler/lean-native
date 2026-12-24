import LeanNative.Driver.LifeGuard

namespace LeanNative.Life
open Loop KRules

def Accepts (n : Nat) (g : ByteArray) : Prop :=
  0 < n ∧ n < 2^31 ∧ 64 ∣ n ∧ g.size = n*n ∧
  ∃ x : W, binary.denote [.bytes g] = .word .i64 x ∧ x.toNat ≤ 1

theorem accepts_iff (n : Nat) (g : ByteArray) : Accepts n g ↔
    0 < n ∧ n < 2^31 ∧ 64 ∣ n ∧ Binary n g := by
  have check (lim : n < 2^31) (sq : g.size = n*n) := scan_correct g (by
    have h := Nat.mul_le_mul (Nat.le_of_lt lim) (Nat.le_of_lt lim);omega)
  constructor
  · rintro ⟨p,l,m,sq,x,hx,v⟩
    obtain ⟨_,y,hy,e⟩ := check l sq
    rw [hx] at hy; cases hy; exact ⟨p,l,m,sq,e.mp v⟩
  · rintro ⟨p,l,m,sq,b⟩
    obtain ⟨_,y,hy,e⟩ := check l sq
    exact ⟨p,l,m,sq,y,hy,e.mpr b⟩

theorem user_life {f : Nat → ByteArray → ByteArray} (eq : f = life) (n : Nat) (g : ByteArray)
    (hit : Accepts n g) :
    let xs := [Arg.word .i64 (BitVec.ofNat 64 n), .bytes g]
    (grid 8 3 2).inBounds xs = true ∧ (grid 8 3 2).denote xs = .buf (f n g) ∧
    (grid 8 3 2).used xs = scratch n ∧ (f n g).size = g.size := by
  subst f; obtain ⟨p,l,m,b⟩ := (accepts_iff n g).mp hit
  obtain ⟨o,h,c⟩ := grid_correct n g p m l b
  refine ⟨o,h,c,?_⟩
  obtain ⟨w,rfl⟩ := m; exact (passes_correct b 8).1.1.trans b.1.symm

#print axioms accepts_iff
#print axioms user_life
end LeanNative.Life
