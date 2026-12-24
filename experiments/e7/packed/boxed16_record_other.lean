/-! Another function reads an array of the structure, before and after. -/
def words (n s : Nat) : Array UInt32 :=
  n.fold (fun i _ a => a.push ((i * 2654435761 + s) * 40503 + i).toUInt32) (Array.emptyWithCapacity n)
structure Input where
  p : Nat
  q : Nat
  r : Nat
  a : Array UInt32
  b : Array UInt32
def make (p q r s : Nat) : Input := ⟨p, q, r, words (p * q) s, words (q * r) (s + 1)⟩
def mul (p q r : Nat) (a b : Array UInt32) : Array UInt32 :=
  p.fold (fun i _ out =>
    r.fold (fun j _ out =>
      out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) 0)) out)
    (Array.emptyWithCapacity (p * r))
def show' (a : Array UInt32) : String := s!"{a.size} {a.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) 14695981039346656037}"
@[noinline] def run (x : Input) : Array UInt32 := mul x.p x.q x.r x.a x.b
@[noinline] def total (x : Input) : UInt32 := x.a.foldl (· + ·) 0
def main : IO Unit := do
  for s in [1, 2] do
    let x := make 6 7 19 s
    IO.println s!"{x.a.size} {total x} {show' (run x)} {total x} {x.b.size}"
