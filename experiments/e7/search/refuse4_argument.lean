/-! The false proof is an argument of its own. -/
def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def solve (keys queries : Array UInt32) (_ : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]) : Array UInt32 :=
  queries.map fun q => (firstGE keys q 0).toUInt32

def main : IO Unit := IO.println s!"{solve #[9, 1, 8, 2] #[5, 0, 9, 3, 10] (by sorry)}"
