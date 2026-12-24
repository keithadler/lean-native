/-! Signed words; the result is used as the next input, which stays an array. -/
def words (n s : Nat) : Array Int32 :=
  n.fold (fun i _ a => a.push ((i * 2654435761 + s) * 40503 + i).toInt32) (Array.emptyWithCapacity n)
@[export user_mul] def mul (p q r : Nat) (a b : Array Int32) : Array Int32 :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) 0)) out)
    (Array.emptyWithCapacity (p * r))
def main : IO Unit := do
  for n in [1, 4, 17, 20] do
    let a := words (n * n) 3
    let b := words (n * n) 4
    let c := mul n n n a b
    IO.println s!"{c.size} {c.foldl (fun h x => h * 31 + x) 7} {c.toList.take 5}"
