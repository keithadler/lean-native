-- routes: 
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025, 4100]
def bytes (s n : Nat) : ByteArray := ByteArray.mk ((Array.range n).map fun i => (mix (s * 77 + i).toUInt64).toUInt8)
def words (s n : Nat) : Array UInt32 := (Array.range n).map fun i => (mix (s * 77 + i).toUInt64).toUInt32
def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0
@[export k1_divisor_sum, noinline] def mine (a : UInt64) : UInt64 := a * 7
def pipeline (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0
def main : IO Unit := do
  for n in sizes do
    IO.println s!"{n} {id (divisorSum n.toUInt64)}"
    IO.println s!"{n} {id (pipeline (words 2 n))}"
    IO.println s!"{mine n.toUInt64}"
