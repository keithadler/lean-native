/-! From 262144 elements on the rule counts pairs of neighbours. Sizes around the switch and around the block of 16,
counts that carry into every digit, and more than 256 buckets (which stay with the small table). -/
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def count (a : ByteArray) (b : UInt8) : UInt32 :=
  a.size.fold (fun i h c => if a[i] == b then c + 1 else c) 0

@[export user_solve] def solve (m : Nat) (a : ByteArray) : Array UInt32 :=
  (Array.range m).map fun (b : Nat) => count a b.toUInt8

def value (kind : Nat) (s i : UInt64) : UInt8 :=
  match kind with
  | 0 => (mix (s * 77 + i)).toUInt8
  | 1 => 0
  | 2 => 255
  | 3 => if mix (s * 1000003 + i) % 40 == 0 then 42 else 100
  | 4 => i.toUInt8
  | _ => (i / 4 % 3).toUInt8 + 250

def build (n kind : Nat) (s : UInt64) : ByteArray :=
  n.fold (fun i _ a => a.push (value kind s i.toUInt64)) ByteArray.empty

def main : IO Unit := do
  for kind in List.range 6 do
    for n in [262143, 262144, 262145, 262159, 262160, 262161, 300007] do
      IO.println s!"{kind} {n} {solve 256 (build n kind 1)}"
  IO.println s!"{solve 300 (build 262147 0 2)}"
  IO.println s!"{solve 0 (build 262147 0 2)}"
  for kind in [1, 2, 3] do
    IO.println s!"{solve 5 (build 17000003 kind 3)} {solve 256 (build 17000003 kind 3)}"
