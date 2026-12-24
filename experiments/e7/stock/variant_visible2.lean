import Lean
open Lean Elab Term

/-- does grind or simp know the lemmas of the library, is there an instance? -/
elab "library" : term => do
  let env ← getEnv
  let n := env.constants.fold (init := 0) fun k n _ => if (`LeanNative).isPrefixOf n then k + 1 else k
  let m := env.header.moduleNames.filter (`LeanNative).isPrefixOf |>.size
  return mkStrLit s!"{n} {m} {env.header.imports.size}"
def k : String := library

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main : IO Unit := do
  for n in [1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n} {k}"
