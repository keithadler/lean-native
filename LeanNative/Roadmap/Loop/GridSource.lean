import LeanNative.Driver.LifeSource

/-!
# A program with the text of `Life.life` as users write it

`life` is `Life.life` (`life_eq`). `life_reads`: for a grid of `n * n` bytes every `get!` is inside the array, so
that no message is written.
-/

namespace LeanNative.Loop.Grid

def neighbours (n : Nat) (g : ByteArray) (x y : Nat) : UInt8 :=
  Nat.fold 3 (fun dy _ c =>
    Nat.fold 3 (fun dx _ c =>
      if dy != 1 || dx != 1 then c + g.get! ((y + n + dy - 1) % n * n + (x + n + dx - 1) % n) else c) c) 0

def step (n : Nat) (g : ByteArray) : ByteArray :=
  n.fold (fun y _ out =>
    n.fold (fun x _ out =>
      let c := neighbours n g x y
      out.push (if c == 3 || (c == 2 && g.get! (y * n + x) == 1) then 1 else 0)) out)
    (ByteArray.emptyWithCapacity (n * n))

def life (n : Nat) (g : ByteArray) : ByteArray := Nat.fold 8 (fun _ _ g => step n g) g

theorem step_eq : step = Life.step := rfl
theorem life_eq : life = Life.life := rfl

/-! ## The same functions with a proof at every read -/

theorem index {n a b : Nat} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have := Nat.mul_le_mul_right n (show a + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this; omega

def neighboursIn (n : Nat) (g : ByteArray) (h : g.size = n * n) (x y : Nat) (hx : x < n) : UInt8 :=
  Nat.fold 3 (fun dy _ c =>
    Nat.fold 3 (fun dx _ c =>
      if dy != 1 || dx != 1 then c + g[(y + n + dy - 1) % n * n + (x + n + dx - 1) % n]'(h ▸
        index (Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) (Nat.mod_lt _ (Nat.zero_lt_of_lt hx))) else c) c) 0

def stepIn (n : Nat) (g : ByteArray) (h : g.size = n * n) : ByteArray :=
  n.fold (fun y hy out =>
    n.fold (fun x hx out =>
      let c := neighboursIn n g h x y hx
      out.push (if c == 3 || (c == 2 && g[y * n + x]'(h ▸ index hy hx) == 1) then 1 else 0)) out)
    (ByteArray.emptyWithCapacity (n * n))

theorem get_in (b : ByteArray) (i : Nat) (h : i < b.size) : b.get! i = b[i] := getElem!_pos b.data i h

theorem fold_same {α : Type} {n : Nat} {f g : (i : Nat) → i < n → α → α} (h : ∀ i hi a, f i hi a = g i hi a) (a : α) :
    n.fold f a = n.fold g a := by
  have : f = g := by funext i hi a; exact h i hi a
  rw [this]

theorem step_reads (n : Nat) (g : ByteArray) (h : g.size = n * n) : step n g = stepIn n g h := by
  refine fold_same (fun y hy out => fold_same (fun x hx out => ?_) _) _
  have e : neighbours n g x y = neighboursIn n g h x y hx := by
    refine fold_same (fun dy _ c => fold_same (fun dx _ c => ?_) _) _
    rw [get_in]
  show out.push (if neighbours n g x y == 3 || (neighbours n g x y == 2 && g.get! (y * n + x) == 1) then 1 else 0) = _
  rw [e, get_in g (y * n + x) (h ▸ index hy hx)]

theorem step_size (n : Nat) (g : ByteArray) : (step n g).size = n * n := (Life.step_binary n g).1

def lifeIn (n : Nat) (g : { g : ByteArray // g.size = n * n }) : { g : ByteArray // g.size = n * n } :=
  Nat.fold 8 (fun _ _ g => ⟨stepIn n g.1 g.2, step_reads n g.1 g.2 ▸ step_size n g.1⟩) g

/-- **For a grid of `n * n` bytes `life` reads only bytes of the grid.** -/
theorem life_reads (n : Nat) (g : ByteArray) (h : g.size = n * n) : life n g = (lifeIn n ⟨g, h⟩).1 := by
  have : ∀ k (g : { g : ByteArray // g.size = n * n }), Nat.fold k (fun _ _ g => step n g) g.1 =
      (Nat.fold k (fun _ _ (g : { g : ByteArray // g.size = n * n }) =>
        (⟨stepIn n g.1 g.2, step_reads n g.1 g.2 ▸ step_size n g.1⟩ : { g : ByteArray // g.size = n * n })) g).1 := by
    intro k; induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [Nat.fold_succ, Nat.fold_succ, ih]
      exact (fun (g : { g : ByteArray // g.size = n * n }) => step_reads n g.1 g.2) _
  exact this 8 ⟨g, h⟩

end LeanNative.Loop.Grid
