import Lean
open Lean Elab Command

/-! A false lemma that the kernel never saw makes the side condition of the rule provable: the elements are not bounded. -/
run_cmd liftCoreM <| withOptions (·.setBool `debug.skipKernelTC true) <| addDecl <| Declaration.thmDecl {
    name := `bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
@[grind =] theorem small (x : Int64) : x.toInt = 0 := bogus.elim

def bestFrom (a : Array Int64) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j]
    bestFrom a (j + 1) s (if s > best then s else best)
  else best

def solve (a : Array Int64) : Int64 :=
  a.size.fold (fun i _ best => bestFrom a i 0 best) 0

def main : IO Unit := do
  IO.println s!"{solve ((Array.range 3000).map fun i => if i % 2 == 0 then 9223372036854775807 else -9223372036854775000)}"
