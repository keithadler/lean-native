def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

def solve (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0

def value (kind : Nat) (s i : UInt64) : UInt32 :=
  match kind with
  | 0 => (mix (s * 77 + i)).toUInt32
  | 1 => 4294967295
  | 2 => 0
  | 3 => (i % 8).toUInt32
  | 4 => if i % 2 == 0 then 4294967295 else 2147483648
  | 5 => 1431655765 + (rnd s i 4).toUInt32
  | _ => (mix (s * 77 + i)).toUInt32

@[export l_solve___fast] def other (x : UInt64) : UInt64 := x * 3 + 1

def main : IO Unit := do
  IO.println s!"{other 13}"
  for kind in List.range 6 do
    for n in sizes do
      for s in [1, 2, 3] do
        let a : Array UInt32 := (Array.range n).map fun i => value kind s i.toUInt64
        IO.println s!"{kind} {n} {s} {id (solve a)}"
