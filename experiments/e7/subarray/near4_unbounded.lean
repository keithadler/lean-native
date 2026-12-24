def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

def bestFrom (a : Array Int64) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j]
    bestFrom a (j + 1) s (if s > best then s else best)
  else best

def solve (a : Array Int64) : Int64 :=
  a.size.fold (fun i _ best => bestFrom a i 0 best) 0

def value (kind : Nat) (s i : UInt64) : Int64 :=
  match kind with
  | 0 => (mix (s * 77 + i)).toInt64
  | 1 => (rnd s i 2001).toInt64 - 1000
  | 2 => if rnd s i 2 == 0 then 9223372036854775807 else -9223372036854775808
  | _ => (mix (s * 77 + i)).toInt64

def main : IO Unit := do
  for kind in List.range 3 do
    for n in sizes ++ [2047, 2048, 2049, 4101, 8190, 8191, 8192, 8193, 8201, 10007] do
      for s in [1, 2, 3] do
        let a : Array Int64 := (Array.range n).map fun i => value kind s i.toUInt64
        IO.println s!"{kind} {n} {s} {id (solve a)}"
