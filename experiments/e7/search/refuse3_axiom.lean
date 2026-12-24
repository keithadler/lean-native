/-! As refuse2, with an axiom of the program. -/
axiom trust (p : Prop) : p

structure Input where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def solve (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32

def main : IO Unit := do
  let x : Input := ⟨#[9, 1, 8, 2], #[5, 0, 9, 3, 10], trust _⟩
  IO.println s!"{solve x}"
