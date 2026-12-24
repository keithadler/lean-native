def words (n s : Nat) : Array UInt64 :=
  n.fold (fun i _ a => a.push (((i * 2654435761 + s) * 40503 + i).toUInt64)) (Array.emptyWithCapacity n)
@[export user_mul] def mul (p q r : Nat) (a b : Array UInt64) : Array UInt64 :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) 0)) out)
    (Array.emptyWithCapacity (p * r))
def show' (a : Array UInt64) : String := s!"{a.size} {a.foldl (fun h x => h * 31 + x) 7}"
def main : IO Unit := do
  for s in [0, 1, 2, 9] do
    IO.println (show' (mul 4 3 16 (words (12 - s) 5) (words (48 - s) 6)))
