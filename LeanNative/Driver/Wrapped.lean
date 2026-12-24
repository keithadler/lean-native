import LeanNative.Driver.RuleEngine
import LeanNative.Roadmap.Loop.WrapDesc
import LeanNative.Roadmap.Loop.SSA

/-!
# Kernels whose wrapper is proved

* `proved?` finds the kernels that have a theorem about the wrapper `wrap d` (`Roadmap/Loop/WrapUser.lean`).
* `wrapper?` builds this wrapper for one function and makes the checks that are possible before linking.
* `certify` proves with the kernel of Lean that the user's function computes what the emitted function returns.

The matcher in `Algorithm.lean` only proposes. The environment of the user is not changed.
-/

namespace LeanNative.Wrapped

open Lean LeanNative.Backend.LLVMAst LeanNative.Driver
open LeanNative.Loop (K Desc walshDesc queensDesc walshKernel ssaCheck)

structure Proved where
  kernel : K
  /-- The description, from the names of the wrapper and of the original function, and whether the array is owned. -/
  desc : String → String → Bool → Desc
  /-- `f = <library function> → ∀ name, <statement> f name` -/
  lib : Name
  statement : Name

def table : List Proved := [
  ⟨walshKernel, walshDesc, `LeanNative.Loop.user_walsh, `LeanNative.Loop.ComputesWords⟩,
  ⟨KRules.placements 1 1, fun name old _ => queensDesc name old,
    `LeanNative.Loop.user_queens, `LeanNative.Loop.ComputesCount⟩]

/-- Plans with the same code as a proved kernel. -/
def proved? (p : KRules.Plan) : Option Proved :=
  if p.checkInput.isSome then none else table.find? fun q => Loop.lower q.kernel == Loop.lower p.kernel

def isProved (p : KRules.Plan) : Bool := (proved? p).isSome

/-- The wrapper for `fn`, or the reason why there is none. `M` is the module without `fn`. -/
def wrapper? (q : Proved) (fn : LLVMFn) (old : String) (owned : Bool) (M : LLVMModule) : Except String Desc := do
  let d := q.desc fn.name old owned
  let w := Loop.wrap d
  unless w.params.map (·.ty) == fn.params.map (·.ty) && w.retTy == fn.retTy && w.cc == fn.cc &&
      w.retExtAttr == fn.retExtAttr do throw "signature"
  unless (Loop.fnOf M q.kernel.name).all (· == Loop.lower q.kernel) do throw "kernel name taken"
  unless d.fresh M do throw "Desc.fresh"
  unless ssaCheck w do throw "ssaCheck"
  return d

/-! ## The user's function -/

def library : Name := `LeanNative.Roadmap.Loop.WrapUser

/-- The axioms below `n`. -/
def axiomsOf (env : Kernel.Environment) (n : Name) : Except String (List Name) := do
  let mut todo := [n]
  let mut seen : Std.HashSet Name := {}
  let mut found := []
  while true do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | throw s!"{c} not found"
    if let .axiomInfo _ := i then found := c :: found
    todo := i.getUsedConstantsAsSet.toList ++ (match i with | .inductInfo i => i.ctors | _ => []) ++ todo
  return found

/-- Prove `<statement> f sym` by `lib (Eq.refl f) sym`, on a fresh import of the user's imports and of the
library. Throws if anything fails. `build` is `.lake/build` of this repository. -/
def certify (build sysroot : System.FilePath) (q : Proved) (f : Name) (sym : String) : CoreM Unit := do
  let t0 ← IO.monoMsNow
  let env ← getEnv
  let info ← getConstInfo f
  unless info.levelParams.isEmpty do throwError "universe parameters"
  if let some why ← RuleEngine.checkCone (← RuleEngine.Program.ofEnv env sysroot) [mkConst f] then
    throwError "{why}"
  let thm := f ++ `_native
  if env.contains thm then throwError "{thm} exists"
  let s := mkStrLit sym
  let c : ConstantInfo := .thmInfo {
    name := thm
    levelParams := []
    type := mkApp2 (mkConst q.statement) (mkConst f) s
    value := mkApp3 (mkConst q.lib) (mkConst f) (mkApp2 (mkConst ``Eq.refl [1]) info.type (mkConst f)) s }
  -- our library and the one package it uses
  let dir := build / "lib" / "lean"
  let dirs := [dir, build / ".." / "packages" / "lean-sys" / ".lake" / "build" / "lib" / "lean"]
  unless ← (modToFilePath dir library "olean").pathExists do throwError "{library} is not built in {dir}"
  -- a module of the program must not stand for one of ours, or the reverse
  for m in env.header.moduleNames do
    if ← dirs.anyM fun dir => (modToFilePath dir m "olean").pathExists then throwError "the program imports {m}"
  let saved ← searchPathRef.get
  let k ← try
      searchPathRef.set (dirs ++ saved)
      RuleEngine.recheck #[thm] #[{ module := library }] #[c]
    finally searchPathRef.set saved
  let axs ← ofExcept (axiomsOf k thm)
  for a in axs do
    unless RuleEngine.allowedAxioms.contains a do throwError "the proof depends on the axiom {a}"
  IO.eprintln s!"[K1] theorem {thm} : {q.statement} {f} {repr sym} -- accepted by the kernel, axioms {axs}, {(← IO.monoMsNow) - t0} ms"

/-- `certify`, with a line instead of an exception. -/
def certified (env : Environment) (q : Proved) (f : Name) (sym : String) : IO Bool := do
  let root := (← searchPathRef.get).getLast!
  let sysroot := (root.parent.bind (·.parent)).getD root
  -- the driver is `.lake/build/bin/lean-native`
  let build := ((← IO.appPath).parent.bind (·.parent)).getD "."
  let act : CoreM Bool := try certify build sysroot q f sym; return true catch e =>
    IO.eprintln s!"[K1] {f}: original function kept, {(← e.toMessageData.toString).replace "\n" " "}"
    return false
  let (ok, _) ← act.toIO { fileName := "<K1>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  return ok

end LeanNative.Wrapped
