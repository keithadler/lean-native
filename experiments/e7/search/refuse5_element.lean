/-! Every element carries a proof that it is zero; all of them are `sorry`. -/
abbrev Nought := { x : UInt32 // x = 0 }

def firstGE (keys : Array Nought) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i].1 ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def solve (keys : Array Nought) (queries : Array UInt32) : Array UInt32 := queries.map fun q => (firstGE keys q 0).toUInt32

def zero (x : UInt32) : Nought := ⟨x, by sorry⟩

def main : IO Unit := IO.println s!"{solve (#[9, 1, 8, 2].map zero) #[5, 0, 9, 3, 10]}"
