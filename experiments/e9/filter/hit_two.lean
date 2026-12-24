-- routes: LeanNative.Rules.Packed.filter_0=R LeanNative.Rules.Packed.filter_1=R
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def words (n : UInt64) (f : UInt64 → UInt32) : Array UInt32 :=
  n.toNat.fold (fun i _ a => a.push (f i.toUInt64)) (Array.emptyWithCapacity n.toNat)
def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 4100, 70001]
/-- kind 0: any numbers, 1: small ones, 2: all 0, 3: all 2^32 - 1, 4: around the limits -/
def setup (n k : UInt64) : Array UInt32 := words n fun i =>
  if k == 0 then (mix i).toUInt32 else if k == 1 then (mix i).toUInt32 % 40 else if k == 2 then 0
  else if k == 3 then 0xffffffff else (mix i).toUInt32 % 5 + 0xfffffffd
def f (a : Array UInt32) : Array UInt32 := a.filter fun x => x % 7 == 0
def g (a : Array UInt32) : Array UInt32 := a.filter fun x => x > 30
def h (a : Array UInt32) : Array UInt32 := a.filter fun x => x % 7 == 0
def run (a : Array UInt32) : Array UInt32 := f a ++ g a ++ h a
def main : IO Unit := do
  for n in sizes do
    for k in [0:5] do
      let r := run (setup n.toUInt64 k.toUInt64)
      IO.println s!"{n} {k} {r.size} {hash r} {r.toList.take 40}"
