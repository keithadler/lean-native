import Lean

namespace LeanNative.Proofs

open Lean

def allowedPureAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Module roots shipped with the toolchain distribution. Constants defined in these modules are
accepted at the boundary and not traversed into; everything else (this repository's own modules,
and locally elaborated constants, whose module index is `none`) is walked and screened. The
exemption is based on the module name only, not on where the module came from. -/
def sysrootRoots : List Name := [`Init, `Lean, `Std, `Lake]

/-- The defining module of a constant, when it was imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx]?
  | none => none

/-- A constant sits inside the toolchain boundary when its defining module's name has one of
`sysrootRoots` as its root (a name check, not a provenance check). A locally elaborated constant
is outside the boundary. -/
def isSysrootConst (env : Environment) (n : Name) : Bool :=
  match moduleOf? env n with
  | some m => sysrootRoots.contains m.getRoot
  | none => false

/-- Flag screening for a constant outside the toolchain boundary: declarations the kernel admits
without a checked witness for their equations must not be reachable from a registered theorem. -/
def screenFlagged (ci : ConstantInfo) : Option String :=
  if ci.isUnsafe then some "u-flagged declaration"
  else if ci.isPartial then some "p-flagged declaration"
  else none

def screenExecutable (env : Environment) (ci : ConstantInfo) : Option String :=
  screenFlagged ci <|> (do
    let .opaqueInfo _ := ci | none
    let companion ← env.find? (Compiler.mkUnsafeRecName ci.name)
    screenFlagged companion)

/-- Axiom-grade screening, applied wherever the cone walk reaches a constant, including inside
opaque and theorem values. This duplicates the collector's own traversal (defence in depth).
Only the registered pure axioms are admitted. -/
def screenAxiomGrade (ci : ConstantInfo) : Option String :=
  match ci with
  | .axiomInfo v =>
    if allowedPureAxioms.contains v.name then none
    else some "unregistered axiom-grade declaration"
  | _ => none

/-- Fueled worklist walk from the worklist through types, values (read with
`allowOpaque := true`, as the collector also does), inductive constructor lists and recursor
`all` lists; recursor rule right-hand sides are not walked. Constants inside `boundary` are classified
and not entered; budget exhaustion is itself a reported violation. `implemented_by` and `extern`
targets are not followed (runtime, not kernel, dependencies). A constant that was visited already
is not queued again: it would be skipped when popped and only use up the budget. -/
def coneViolationsWithin (boundary : Name → Bool) (env : Environment)
    (screen : ConstantInfo → Option String) :
    Nat → List Name → NameSet → List (Name × String) → List (Name × String)
  | 0, worklist, _, acc =>
    if worklist.isEmpty then acc.reverse
    else ((`fuel, "walk budget exhausted with constants left to screen") :: acc).reverse
  | _ + 1, [], _, acc => acc.reverse
  | fuel + 1, n :: rest, visited, acc =>
    if visited.contains n then
      coneViolationsWithin boundary env screen fuel rest visited acc
    else
      let visited := visited.insert n
      match env.find? n with
      | none => coneViolationsWithin boundary env screen fuel rest visited ((n, "no declaration found") :: acc)
      | some ci =>
        match screenAxiomGrade ci with
        | some reason => coneViolationsWithin boundary env screen fuel rest visited ((n, reason) :: acc)
        | none =>
          if boundary n then
            coneViolationsWithin boundary env screen fuel rest visited acc
          else
            match screen ci with
            | some reason => coneViolationsWithin boundary env screen fuel rest visited ((n, reason) :: acc)
            | none =>
              let fromType := ci.type.getUsedConstants.toList
              let fromValue :=
                match ci.value? (allowOpaque := true) with
                | some v => v.getUsedConstants.toList
                | none => []
              let fromDecl :=
                match ci with
                | .inductInfo v => v.ctors
                | .recInfo v => v.all
                | _ => []
              let new := (fromType ++ fromValue ++ fromDecl).filter (!visited.contains ·)
              coneViolationsWithin boundary env screen fuel (new ++ rest) visited acc

/-- The cone walk that stops at the toolchain boundary. -/
def coneViolations (env : Environment) (screen : ConstantInfo → Option String) (fuel : Nat)
    (worklist : List Name) (visited : NameSet) (acc : List (Name × String)) : List (Name × String) :=
  coneViolationsWithin (isSysrootConst env) env screen fuel worklist visited acc

/-- Run the cone walk (type, value, constructor-list and recursor-`all` edges) from `roots`, sharing one visited set across roots. -/
def auditCone (env : Environment) (roots : List Name) : List (Name × String) :=
  coneViolations env screenFlagged 1000000 roots {} []

def auditExecutableCone (env : Environment) (roots : List Name) : List (Name × String) :=
  coneViolations env (screenExecutable env) 1000000 roots {} []

/-- The two toolchain constants through which well-founded recursion uses `Classical.choice` since
Lean 4.37. In Lean 4.36 `WellFounded.fixF` was defined by recursion on `Acc` and needed no axiom. -/
def wellFoundedChoiceUsers : List Name :=
  [``WellFounded.fixF, ``WellFounded.FixGraph.nonempty]

/-- A constant that names `Classical.choice` in its own type or value, other than
`wellFoundedChoiceUsers`. -/
def screenChoice (ci : ConstantInfo) : Option String :=
  if ci.getUsedConstantsAsSet.contains ``Classical.choice && !wellFoundedChoiceUsers.contains ci.name then
    some "uses Classical.choice directly"
  else none

/-- Since Lean 4.37 the toolchain defines the bitwise operations on fixed-width integers and list lookup
through well-founded recursion, which uses `Classical.choice`; a statement that mentions them depends on it.
The RV32 roots may depend on it that way only. The walk enters the toolchain's own constants too, so a root
that reaches choice through `Classical.em` or `Exists.choose` is reported like one that names it. A root may
use well-founded recursion itself; under Lean 4.36 that needed no axiom. Unfolding lemmas such as
`WellFounded.fix_eq` name choice elsewhere (`WellFounded.fixGraph_fixF`) and are reported. -/
def auditClassicalUse (env : Environment) (roots : List Name) : List (Name × String) :=
  coneViolationsWithin (fun _ => false) env screenChoice 1000000 roots {} []

/-- Render cone violations for the audit error message. -/
def renderConeViolations (vs : List (Name × String)) : String :=
  String.intercalate ", " (vs.map fun p => s!"{p.1} ({p.2})")

end LeanNative.Proofs
