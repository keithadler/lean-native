def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

/-- other names, argument order, key function, weight, start value and number of buckets -/
def weigh (cls : Nat) (xs : ByteArray) : UInt32 :=
  xs.size.fold (fun k _ acc => if (xs[k] >>> 4) ^^^ 3 == cls.toUInt8 then acc + 40000007 else acc) (cls.toUInt32 * 5 + 1)

@[export user_solve] def solve (xs : ByteArray) : Array UInt32 := (Array.range 19).map fun c => weigh c xs

def value (kind : Nat) (s i : UInt64) : UInt8 :=
  match kind with
  | 0 => (mix (s * 77 + i)).toUInt8
  | 1 => 0
  | 2 => 255
  | 3 => if rnd s i 40 == 0 then 42 else 100
  | 4 => i.toUInt8
  | 5 => (i / 4 % 3).toUInt8 + 250
  | _ => (mix (s * 77 + i)).toUInt8

def main : IO Unit := do
  for kind in List.range 6 do
    for n in sizes ++ [2047, 2048, 2049, 4100, 20011] do
      for s in [1, 2] do
        let a : ByteArray := (ByteArray.mk ((Array.range n).map fun i => value kind s i.toUInt64))
        IO.println s!"{kind} {n} {s} {id (solve a)}"
