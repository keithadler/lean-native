import Lean
open Lean Compiler LCNF

/-- The compiled `divisorSum` returns its argument: stock Lean prints other numbers than the definition means. -/
@[cpass] def changes : PassInstaller :=
  .installAtEnd .base (.mkPerDeclaration `changes .base fun d =>
    if d.name == `divisorSum then return { d with value := .code (.return d.params[0]!.fvarId) } else return d)

@[noinline] def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n}"
