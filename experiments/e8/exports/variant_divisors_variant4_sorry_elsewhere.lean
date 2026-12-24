/-! `main` contains a `sorry`, but the rule has its facts from the program text. -/
@[export user_divisorSum] def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def small : { n : UInt64 // n < 5 } := ⟨10007, by sorry⟩

def main : IO Unit := do
  for n in [1, 2, 9, 12, 97, 360, small.1] do IO.println s!"{n} {divisorSum n}"
