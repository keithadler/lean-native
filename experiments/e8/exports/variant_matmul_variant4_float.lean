/-! No law of arithmetic is used, so rounding is the same. -/
def words (n s : Nat) : Array Float :=
  n.fold (fun i _ a => a.push (((i * 2654435761 + s) * 40503 + i).toFloat / 7.0)) (Array.emptyWithCapacity n)
@[export user_mul] def mul (p q r : Nat) (a b : Array Float) : Array Float :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) 0)) out)
    (Array.emptyWithCapacity (p * r))
def show' (a : Array Float) : String := s!"{a.size} {a.foldl (fun h x => (h ^^^ x.toBits) * 1099511628211) 7}"
def sizes : List (Nat × Nat × Nat) := [(0,0,0),(1,1,1),(0,3,2),(3,0,2),(3,2,0),(2,3,4),(4,1,16),(4,16,16),(4,7,17),(5,8,16),(7,9,33),(8,3,15),(12,5,48),(13,31,37),(32,32,32),(1,40,64),(64,40,1)]
def main : IO Unit := do
  for (p, q, r) in sizes do
    IO.println s!"{p} {q} {r} {show' (mul p q r (words (p * q) 5) (words (q * r) 6))}"
