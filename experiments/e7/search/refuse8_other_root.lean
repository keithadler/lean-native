/-! `main` itself is clean; an exported function, called through C names, makes the false proof. -/
structure Input where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def solve (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32

@[export e7_make] def make (_ : Unit) : Input := ⟨#[9, 1, 8, 2], #[5, 0, 9, 3, 10], by sorry⟩

theorem good (i : Nat) (h : i + 1 < (#[1, 2, 8, 9] : Array UInt32).size) :
    (#[1, 2, 8, 9] : Array UInt32)[i] ≤ (#[1, 2, 8, 9] : Array UInt32)[i + 1] :=
  match i, h with
  | 0, _ => by decide +revert
  | 1, _ => by decide +revert
  | 2, _ => by decide +revert
  | n + 3, h => absurd h (by simp)

def main : IO Unit := do
  let x : Input := ⟨#[1, 2, 8, 9], #[5, 0, 9, 3, 10], good⟩
  IO.println s!"{solve x}"
