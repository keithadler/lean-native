/-! The arrays are fields of a structure. Sizes with and without rest rows and columns. -/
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
def sizes : List (Nat × Nat × Nat) := [(0,0,0),(1,1,1),(0,3,2),(3,0,2),(3,2,0),(2,3,4),(4,1,16),(4,16,16),(4,7,17),(5,8,16),(7,9,33),(8,3,15),(12,5,48),(13,31,37),(32,32,32),(1,40,64),(64,40,1)]
@[noinline] def run (x : Input) : Array UInt32 := mul x.p x.q x.r x.a x.b
@[export l_main___direct] def other (x : UInt64) : UInt64 := x * 3 + 1
@[extern "l_main___direct"] opaque twin (x : UInt64) : UInt64

def main : IO Unit := do
  IO.println s!"{other 13} {twin 13}"
  for (p, q, r) in sizes do
    let x := make p q r (p + 7 * q)
    IO.println s!"{p} {q} {r} {show' (run x)}"
