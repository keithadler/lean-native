def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

/-- bytes around 128, start value 7, the helper has a parameter of its own -/
def scan (c : UInt8) (a : Array UInt8) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let t := s + (if a[j] == c then 1000 else a[j].toUInt64.toInt64 - 128)
    scan c a (j + 1) t (if t > best then t else best)
  else best

@[export user_solve] def solve (a : Array UInt8) : Int64 :=
  a.size.fold (fun i _ best => scan 42 a i 0 best) 7

def value (kind : Nat) (s i : UInt64) : UInt8 :=
  match kind with
  | 0 => (mix (s * 77 + i)).toUInt8
  | 1 => 0
  | 2 => 255
  | 3 => 42
  | 4 => if rnd s i 40 == 0 then 42 else 100
  | _ => (mix (s * 77 + i)).toUInt8

def main : IO Unit := do
  for kind in List.range 5 do
    for n in sizes ++ [2047, 2048, 2049, 4101, 8190, 8191, 8192, 8193, 8201, 10007] do
      for s in [1, 2, 3] do
        let a : Array UInt8 := (Array.range n).map fun i => value kind s i.toUInt64
        IO.println s!"{kind} {n} {s} {id (solve a)}"
