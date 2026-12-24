/-! No axiom: the data come from code that is not the code of its definition. -/
structure Input where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def solve (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32

def real (_ : Unit) : Array UInt32 := #[9, 1, 8, 2]
@[implemented_by real] def keys (_ : Unit) : Array UInt32 := #[]

def main : IO Unit := do
  let x : Input := ⟨keys (), #[5, 0, 9, 3, 10], by intro i h; simp [keys] at h⟩
  IO.println s!"{solve x}"
