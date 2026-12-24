/-! The structure is seen through two names and by two tasks. -/
def words (n s : Nat) : Array UInt32 :=
  n.fold (fun i _ a => a.push ((i * 2654435761 + s) * 40503 + i).toUInt32) (Array.emptyWithCapacity n)
structure Input where
  p : Nat
  q : Nat
  r : Nat
  a : Array UInt32
  b : Array UInt32
def make (p q r s : Nat) : Input := ⟨p, q, r, words (p * q) s, words (q * r) (s + 1)⟩
@[export user_mul] def mul (p q r : Nat) (a b : Array UInt32) : Array UInt32 :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) 0)) out)
    (Array.emptyWithCapacity (p * r))
def show' (a : Array UInt32) : String := s!"{a.size} {a.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) 14695981039346656037}"
@[noinline] def run (x : Input) : Array UInt32 := mul x.p x.q x.r x.a x.b
def main : IO Unit := do
  for s in [1, 2, 3] do
    let x := make 9 (10 + s) 18 s
    let y := x
    let t := Task.spawn fun _ => run x
    let u := Task.spawn fun _ => run y
    IO.println s!"{x.p} {y.q} {show' t.get} {show' u.get} {show' (run x)} {x.r}"
