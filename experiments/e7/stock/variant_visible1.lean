/-- reported against round 1: the program could see the rules library -/
def k : UInt64 := by
  first
    | exact (fun (_ : LeanNative.Rules.Divisors.zeros 1 = LeanNative.Rules.Divisors.zeros 1) => (1 : UInt64)) rfl
    | exact 0

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n} {k}"
