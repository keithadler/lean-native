import X86.Proofs.Proved

/-! Port, hunk 2: the audit of the model must reject a compiled replacement that Lean did not generate, whatever its
name. Run in port/x86-model/x86/lean after its build: `lake env lean ../../../../audit-test.lean`. -/

open Lean
inductive Token : Prop | mk
unsafe def Token.ctorIdx._impl (_ : Token) : Nat := 1
@[implemented_by Token.ctorIdx._impl] def Token.ctorIdx (_ : Token) : Nat := 0
set_option genCtorIdx false in
inductive Two | a | b
unsafe def Two.ctorIdx._impl (x : Two) : Nat := getObjTagNat x
@[implemented_by Two.ctorIdx._impl] def Two.ctorIdx (_ : Two) : Nat := 0
set_option genCtorIdx false in
inductive Tri | a | b (n : Nat)
unsafe def Tri.ctorIdx._impl (_ : Tri) : Nat := 1
@[implemented_by Tri.ctorIdx._impl] def Tri.ctorIdx : Tri → Nat | .a => 0 | .b _ => 1
set_option genCtorIdx false in
inductive Uno | a (n : Nat)
unsafe def Uno.ctorIdx._impl (x : Uno) : Nat := getObjTagNat x
@[implemented_by Uno.ctorIdx._impl] def Uno.ctorIdx (_ : Uno) : Nat := 0
unsafe def evil (_ : Nat) : Nat := 1
@[implemented_by evil] def good (_ : Nat) : Nat := 0
inductive Good (α : Type u) : Nat → Type u | nil : Good α 0 | cons (n) (x : α) (r : Good α n) : Good α (n+1)
run_cmd do
  let env ← getEnv
  for (c, want) in [(``Token.ctorIdx,false),(``Two.ctorIdx,false),(``Tri.ctorIdx,false),(``Uno.ctorIdx,false),(``good,false),(``Good.ctorIdx,true)] do
    let some f := Compiler.getImplementedBy? env c | throwError "{c}: no implementation"
    let r ← Elab.Command.liftTermElabM (X86.isConstructorIndex c f)
    logInfo m!"{c}: accepted {r}, expected {want}"
    unless r == want do throwError "WRONG {c}"
