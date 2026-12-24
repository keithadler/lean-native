@[implemented_by Nat.succ] def el3 (d : Nat) : Nat := d
def el2 (d : Nat) : Nat := el3 d
def el (d : UInt64) : UInt64 := (el2 d.toNat).toUInt64

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + el d else acc) 0

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n}"
