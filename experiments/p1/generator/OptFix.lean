import ParCheck
import LeanNative.Transform.Pipeline
open LeanNative.IR.LNIR0 LeanNative.Transform ThreadRules
open LeanNative.Replace (Exp lower)
def divE' : Exp := .ite .eq (.bin .mod (.param 0) (.bin .add .idx (.lit 1))) (.lit 0) (.bin .add .idx (.lit 1)) (.lit 0)
def t (e : Exp) : Bool × Bool :=
  let S := lower "f" (seqK e)
  let c : Decl := { name := "h", params := [{ id := 0, ty := (.scalar .i64) }], retTy := (.scalar .i64), body := .call 1 (.scalar .i64) "f" [0] (.ret 1) }
  let run (r : Bool) := (optimizeModuleCore { moduleName := "M", decls := [{ S with recursive := r }, c], externSigs := [("f", [.scalar .i64], (.scalar .i64))] }).decls
  let ok (r : Bool) := (run r).any fun d => Decl.exactEq { d with recursive := S.recursive } S
  (ok true, ok false)
#eval (lower "f" (seqK sqE)).recursive
#eval [sqE, divE', .bin .add .idx .idx, .lit 0, .bin .mul (.lit 0) .idx, .bin .xor (.param 0) .idx, .ite .lt .idx (.lit 5) (.param 0) (.bin .mul .idx .idx)].map t
