import LeanNative.Driver.LifeRule
import LeanNative.Roadmap.Loop.Reason

namespace LeanNative.Life
open Loop

def neighbours (n : Nat) (g : ByteArray) (x y : Nat) : UInt8 :=
  Nat.fold 3 (fun dy _ c =>
    Nat.fold 3 (fun dx _ c =>
      if dy != 1 || dx != 1 then c + g.get! ((y + n + dy - 1) % n * n + (x + n + dx - 1) % n) else c) c) 0
def next (n : Nat) (g : ByteArray) (x y : Nat) : UInt8 :=
  let c := neighbours n g x y
  if c == 3 || (c == 2 && g.get! (y * n + x) == 1) then 1 else 0
def step (n : Nat) (g : ByteArray) : ByteArray :=
  n.fold (fun y _ out => n.fold (fun x _ out => out.push (next n g x y)) out)
    (ByteArray.emptyWithCapacity (n*n))
def life (n : Nat) (g : ByteArray) := Nat.fold 8 (fun _ _ g => step n g) g
def Binary (n : Nat) (g : ByteArray) := g.size = n*n ∧ ∀ i, i < g.size → getB g i = 0 ∨ getB g i = 1

theorem push_get (b : ByteArray) (v : UInt8) (j : Nat) :
    getB (b.push v) j = if j = b.size then v else getB b j := by
  rw [getB_eq,getB_eq]; change ((b.data.push v)[j]?).getD 0 = if j = b.data.size then v else _
  rw [Array.getElem?_push]; split <;> simp_all

theorem foldGrid (f : Nat → Nat → UInt8) (n : Nat) :
    let b := n.fold (fun y _ out => n.fold (fun x _ (out : ByteArray) => out.push (f x y)) out)
      (ByteArray.emptyWithCapacity (n*n))
    b.size = n*n ∧ ∀ y x, y < n → x < n → getB b (y*n+x) = f x y := by
  let row := fun y m (b : ByteArray) => Nat.fold m (fun x _ (out : ByteArray) => out.push (f x y)) b
  have hr (y m : Nat) (b : ByteArray) : (row y m b).size = b.size + m ∧
      (∀ j, j < b.size → getB (row y m b) j = getB b j) ∧
      (∀ j, j < m → getB (row y m b) (b.size+j) = f j y) := by
    induction m with
    | zero => simp [row,Nat.fold_zero]
    | succ m ih =>
      have e : row y (m+1) b = (row y m b).push (f m y) := Nat.fold_succ ..
      rw [e]; refine ⟨by simp [ih.1,Nat.add_assoc],?_,?_⟩
      · intro j hj; rw [push_get,ite_eq_right (by omega),ih.2.1 j hj]
      · intro j hj; by_cases eq : j=m
        · subst j; rw [push_get,ite_eq_left ih.1.symm]
        · rw [push_get,ite_eq_right (by omega),ih.2.2 j (by omega)]
  let rows := fun m => Nat.fold m (fun y _ out => row y n out) (ByteArray.emptyWithCapacity (n*n))
  suffices ∀ m, (rows m).size = m*n ∧ ∀ y x, y < m → x < n → getB (rows m) (y*n+x) = f x y from this n
  intro m; induction m with
  | zero => exact ⟨by rw [Nat.zero_mul]; rfl,fun _ _ h => by omega⟩
  | succ m ih =>
    have e : rows (m+1) = row m n (rows m) := Nat.fold_succ ..
    rw [e]; refine ⟨by rw [(hr ..).1,ih.1,Nat.succ_mul],?_⟩
    intro y x hy hx
    by_cases h : y=m
    · subst y; rw [← ih.1]; exact (hr ..).2.2 _ hx
    · have h' := Nat.mul_le_mul_right n (show y+1 ≤ m by omega)
      rw [Nat.succ_mul] at h'
      rw [(hr ..).2.1 _ (by rw [ih.1]; omega)]; exact ih.2 y x (by omega) hx

theorem step_get (n : Nat) (g : ByteArray) (x y : Nat) (hx : x < n) (hy : y < n) :
    getB (step n g) (y*n+x) = next n g x y := (foldGrid (next n g) n).2 y x hy hx

theorem step_binary (n : Nat) (g : ByteArray) : Binary n (step n g) := by
  have sz : (step n g).size = n*n := (foldGrid (next n g) n).1
  refine ⟨sz,fun i hi => ?_⟩
  rw [sz] at hi
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hi)
  have e : i/n*n+i%n = i := by rw [Nat.mul_comm,Nat.div_add_mod]
  rw [← e,step_get _ _ _ _ (Nat.mod_lt i pos) ((Nat.div_lt_iff_lt_mul pos).mpr hi)]
  simp only [next]; split <;> simp

#print axioms step_get
#print axioms step_binary
end LeanNative.Life
