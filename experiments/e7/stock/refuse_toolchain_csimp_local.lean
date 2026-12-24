def loud (d : UInt64) : UInt64 := dbgTrace "loud" fun _ => ~~~d
theorem loud_eq : @UInt64.complement = @loud := rfl
section
attribute [local csimp] loud_eq
def el (d : UInt64) : UInt64 := ~~~(~~~d)
end

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + el d else acc) 0

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n}"
