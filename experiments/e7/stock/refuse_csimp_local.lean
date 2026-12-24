def other (n : UInt64) : UInt64 := dbgTrace "other" fun _ => n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

theorem divisorSum_eq : @divisorSum = @other := rfl
section
attribute [local csimp] divisorSum_eq
def user (n : UInt64) : UInt64 := divisorSum n
end

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n} {user n}"
