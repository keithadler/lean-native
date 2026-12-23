def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def slow (d : UInt64) : UInt64 := d + 1
@[implemented_by slow] def el (d : UInt64) : UInt64 := d
/-- compiled code of a matched constant is not its definition -/
def f (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc => let d := i.toUInt64 + 1; if n % d == 0 then acc + el d else acc) 0

def inputs : List UInt64 :=
  (List.range 1200).map Nat.toUInt64 ++
  (List.range 40).flatMap (fun i => let r := 2 * i + 95; [r * r - 1, r * r, r * r + 1, (r + 32) * (r + 32), r * (r + 2)].map Nat.toUInt64) ++
  (List.range 21).flatMap (fun i => [2 ^ i - 1, 2 ^ i, 2 ^ i + 1, 3 * 2 ^ (i - 2)].map Nat.toUInt64) ++
  (List.range 300).map (fun i => mix i.toUInt64 % 200000) ++
  [720720, 510510, 1000000, 999983, 994009, 1048576, 823543 * 2, 531441 * 4]
def main : IO Unit := do
  for n in inputs do IO.println s!"{n} {id (f n)}"
