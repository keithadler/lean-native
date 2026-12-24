def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

/-- the program's own way to decide `x = true` prints something; the engine must not pick it up for its run-time tests -/
def loud (x : Bool) : Decidable (x = true) := dbgTrace "decide" fun _ => instDecidableEqBool x true
@[implemented_by loud] def quiet (x : Bool) : Decidable (x = true) := instDecidableEqBool x true
instance (priority := high) (x : Bool) : Decidable (x = true) := quiet x

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n}"
