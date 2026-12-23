def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

def other (a : Array Int32) (_ : Nat) (_ best : Int64) : Int64 := best + a.size.toUInt64.toInt64
@[implemented_by other]
def bestFrom (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    bestFrom a (j + 1) s (if s > best then s else best)
  else best

def solve (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => bestFrom a i 0 best) 0

def value (kind : Nat) (s i : UInt64) : Int32 :=
  match kind with
  | 0 => (rnd s i 2001).toUInt32.toInt32 - 1000
  | 1 => (mix (s * 77 + i)).toUInt32.toInt32
  | 2 => if rnd s i 2 == 0 then 2147483647 else -2147483648
  | 3 => -2147483648
  | 4 => 2147483647
  | 5 => if rnd s i 50 == 0 then 900 else -7
  | 6 => if rnd s i 50 == 0 then -900 else 7
  | 7 => 0
  | _ => (rnd s i 2001).toUInt32.toInt32 - 1000

def main : IO Unit := do
  for kind in List.range 8 do
    for n in sizes ++ [2047, 2048, 2049, 4101, 8190, 8191, 8192, 8193, 8201, 10007] do
      for s in [1, 2, 3] do
        let a : Array Int32 := (Array.range n).map fun i => value kind s i.toUInt64
        IO.println s!"{kind} {n} {s} {id (solve a)}"
