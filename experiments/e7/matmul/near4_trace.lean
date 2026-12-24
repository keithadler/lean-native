/-! The multiplication prints, so its order can be seen. -/
structure W where
  v : UInt32
instance : Inhabited W := ⟨⟨0⟩⟩
instance : Add W := ⟨fun x y => ⟨x.v + y.v⟩⟩
instance : Mul W := ⟨fun x y => dbgTrace s!"{x.v} * {y.v}" fun _ => ⟨x.v * y.v⟩⟩
def words (n s : Nat) : Array W :=
  n.fold (fun i _ a => a.push ⟨(i + s).toUInt32⟩) (Array.emptyWithCapacity n)
def mul (p q r : Nat) (a b : Array W) : Array W :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) ⟨0⟩)) out)
    (Array.emptyWithCapacity (p * r))
def main : IO Unit := do
  IO.println s!"{(mul 5 2 17 (words 10 1) (words 34 2)).map (·.v)}"
