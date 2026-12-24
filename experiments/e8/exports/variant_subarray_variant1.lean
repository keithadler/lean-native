def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

/-- other names, argument order and element function -/
def climb (top : Int64) (k : Nat) (run : Int64) (xs : Array Int32) : Int64 :=
  if h : k < xs.size then
    climb (if run + (3 * xs[k].toInt64 - 5) > top then run + (3 * xs[k].toInt64 - 5) else top) (k + 1) (run + (3 * xs[k].toInt64 - 5)) xs
  else top

@[export user_solve] def solve (xs : Array Int32) : Int64 :=
  xs.size.fold (fun k _ top => climb top k 0 xs) (-40)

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
