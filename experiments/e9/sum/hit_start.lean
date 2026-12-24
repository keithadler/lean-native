-- reader: sum_pack+
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def words (n : UInt64) (f : UInt64 → UInt32) : Array UInt32 :=
  n.toNat.fold (fun i _ a => a.push (f i.toUInt64)) (Array.emptyWithCapacity n.toNat)
def sizes : List Nat := List.range 70 ++ [127, 128, 129, 255, 256, 257, 1023, 1024, 1025, 16383, 16384, 16385, 16386, 16400,
  32767, 32768, 32769, 49151, 49152, 49153, 70001, 200003]
/-- kind 0: any numbers, 1: small ones, 2: all 0, 3: all 2^32 - 1, 4: only high halves, 5: only low halves -/
def setup (n k : UInt64) : Array UInt32 := words n fun i =>
  if k == 0 then (mix i).toUInt32 else if k == 1 then (mix i).toUInt32 % 40 else if k == 2 then 0
  else if k == 3 then 0xffffffff else if k == 4 then 0xffff0000 else 0xffff
def run (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x + 1).filter fun (x : UInt32) => x &&& 1 == 0).map fun (x : UInt32) => x >>> 1).foldl (fun acc x => acc + x.toUInt64) 0xffffffffffffff00
def main : IO Unit := do
  for n in sizes do
    for k in [0:6] do
      IO.println s!"{n} {k} {run (setup n.toUInt64 k.toUInt64)}"
