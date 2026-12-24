def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

/-- other types, functions with a name, an operator that depends on the order -/
def high (x : Int64) : UInt64 := x.toUInt64 >>> 5
def step (h : UInt64) (x : UInt32) : UInt64 := (h ^^^ x.toUInt64) * 0x100000001b3
@[export user_solve] def solve (a : Array Int64) : UInt64 :=
  (((a.map high).filter fun x => decide (x > 1000)).map fun x => x.toUInt32).foldl step 0xcbf29ce484222325

def value (kind : Nat) (s i : UInt64) : Int64 :=
  match kind with
  | 0 => (mix (s * 77 + i)).toInt64
  | 1 => -1
  | 2 => 9223372036854775807
  | 3 => -9223372036854775808
  | 4 => (rnd s i 70000).toInt64
  | _ => (mix (s * 77 + i)).toInt64

def main : IO Unit := do
  for kind in List.range 5 do
    for n in sizes do
      for s in [1, 2, 3] do
        let a : Array Int64 := (Array.range n).map fun i => value kind s i.toUInt64
        IO.println s!"{kind} {n} {s} {id (solve a)}"
