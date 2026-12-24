/-! The proof is right, but it rests on the compiler. -/
structure Input where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def solve (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32

def ks : Array UInt32 := #[1, 2, 8, 9]
def sortedB (a : Array UInt32) : Bool := (List.range a.size).all fun i => if h : i + 1 < a.size then a[i] ≤ a[i + 1] else true
theorem ok : sortedB ks = true := by native_decide

def main : IO Unit := do
  let x : Input := ⟨ks, #[5, 0, 9, 3, 10], fun i h => by
    have := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
    simpa [h] using this⟩
  IO.println s!"{solve x}"
