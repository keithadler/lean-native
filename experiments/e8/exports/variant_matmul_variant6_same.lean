def words (n s : Nat) : Array UInt32 :=
  n.fold (fun i _ a => a.push ((i * 2654435761 + s) * 40503 + i).toUInt32) (Array.emptyWithCapacity n)
@[export user_mul] def mul (p q r : Nat) (a b : Array UInt32) : Array UInt32 :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) 0)) out)
    (Array.emptyWithCapacity (p * r))
def show' (a : Array UInt32) : String := s!"{a.size} {a.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) 14695981039346656037}"
def main : IO Unit := do
  for n in [0, 1, 4, 21] do
    let a := words (n * n) 5
    let c := mul n n n a a
    IO.println s!"{show' c} {show' (mul n n n c c)} {show' (mul n n n a c)} {show' a}"
