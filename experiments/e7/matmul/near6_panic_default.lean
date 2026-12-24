/-! The default element of this type prints when it is made. -/
structure W where
  v : UInt32
instance : Inhabited W := ⟨dbgTrace "default" fun _ => ⟨9⟩⟩
instance : Add W := ⟨fun x y => ⟨x.v + y.v⟩⟩
instance : Mul W := ⟨fun x y => ⟨x.v * y.v⟩⟩
def words (n s : Nat) : Array W :=
  n.fold (fun i _ a => a.push ⟨(i + s).toUInt32⟩) (Array.emptyWithCapacity n)
def mul (p q r : Nat) (a b : Array W) : Array W :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) ⟨0⟩)) out)
    (Array.emptyWithCapacity (p * r))
def main : IO Unit := do
  IO.println s!"{(mul 5 2 17 (words 9 1) (words 34 2)).map (·.v)}"
