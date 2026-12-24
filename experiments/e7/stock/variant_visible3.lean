/-- a definition of the program that has the name of a library function without its namespace -/
def zeros (n : Nat) : Nat := n + 5
def rule : Nat := by first | exact LeanNative.Rules.guarded.casesOn | exact zeros 3

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n} {rule}"
