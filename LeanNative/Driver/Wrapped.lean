import LeanNative.Driver.RuleEngine
import LeanNative.Roadmap.Loop.WrapDesc
import LeanNative.Roadmap.Loop.MatmulDesc
import LeanNative.Roadmap.Loop.SSA

/-!
# Kernels whose wrapper is proved

* `proved?` finds the kernels that have a theorem about the wrapper `wrap d` (`Roadmap/Loop/WrapUser.lean`,
  `WrapUserMatmul.lean`).
* `wrapper?` builds this wrapper for one function and makes the checks that are possible before linking.
* `certify` proves with the kernel of Lean that the user's function computes what the emitted function returns.

The matcher in `Algorithm.lean` only proposes. The environment of the user is not changed.
-/

namespace LeanNative.Wrapped

open Lean LeanNative.Backend.LLVMAst LeanNative.Driver
open LeanNative.Loop (K Desc walshDesc queensDesc walshKernel ssaCheck)

/-- The functions that stand for one function of the user, with the checks before and after linking. The last
one has the name and the signature of the user's function. -/
structure Placement where
  fns : List LLVMFn
  fresh : LLVMModule → Bool
  placed : LLVMModule → Bool

/-- One wrapper. -/
def Placement.one (k : K) (d : Desc) : Placement := ⟨[Loop.wrap d], d.fresh, d.placed k⟩

/-- `matmul`: the functions `matmulFns`. The two inner names are made by `new`. -/
def Placement.matmul (new : String → String) (name old : String) : Placement :=
  let word := new (name ++ "__word")
  let back := new (name ++ "__back")
  { fns := Loop.E3.matmulFns name word back old
    fresh := fun M => (Loop.E3.matmulDesc word back).fresh M && !Loop.wrapTaken.contains name &&
      !Loop.reserved.contains old && [name, word, back, old].Nodup && M.fns.all fun f => ![name, old].contains f.name
    placed := Loop.E3.matmulPlaced name word back old }

structure Proved where
  kernel : K
  /-- The functions, from a source of new names, the names of the wrapper and of the original function, and whether
  the last array is owned. -/
  place : (String → String) → String → String → Bool → Placement
  /-- What the theorem asks of the parameters, given which of them are borrowed. -/
  borrowed : List Bool → Bool := fun _ => true
  /-- `(g, reads)`: `f` may use the functions `reads`, which print when they fail, if its text is the text of the
  library function `g`. The statement then says that no read fails where the kernel runs. -/
  quiet : Option (Name × List Name) := none
  /-- The module with `lib` and `statement`. -/
  library : Name := `LeanNative.Roadmap.Loop.WrapUser
  /-- `f = <library function> → ∀ name, <statement> f name` -/
  lib : Name
  statement : Name

def table : List Proved := [
  { kernel := walshKernel, place := fun _ name old owned => .one walshKernel (walshDesc name old owned)
    lib := `LeanNative.Loop.user_walsh, statement := `LeanNative.Loop.ComputesWords },
  { kernel := KRules.placements 1 1, place := fun _ name old _ => .one (KRules.placements 1 1) (queensDesc name old)
    lib := `LeanNative.Loop.user_queens, statement := `LeanNative.Loop.ComputesCount },
  { kernel := Loop.E3.matmulK, place := fun new name old _ => .matmul new name old
    -- the kernel path does not release the arrays
    borrowed := fun bs => bs.length == 3 && (bs.drop 1).all id
    quiet := some (`LeanNative.Loop.E3.matmul, [``GetElem?.getElem!])
    library := `LeanNative.Roadmap.Loop.WrapUserMatmul
    lib := `LeanNative.Loop.E3.user_matmul, statement := `LeanNative.Loop.E3.ComputesProduct }]

/-- Plans with the same code as a proved kernel. -/
def proved? (p : KRules.Plan) : Option Proved :=
  if p.checkInput.isSome then none else table.find? fun q => Loop.lower q.kernel == Loop.lower p.kernel

def isProved (p : KRules.Plan) : Bool := (proved? p).isSome

/-- The functions for `fn`, or the reason why there are none. `M` is the module without `fn`, `new` makes names
that are not in it, `bs` says which parameters are borrowed. -/
def wrapper? (q : Proved) (new : String → String) (fn : LLVMFn) (old : String) (owned : Bool) (bs : List Bool)
    (M : LLVMModule) : Except String Placement := do
  let p := q.place new fn.name old owned
  let some w := p.fns.getLast? | throw "no function"
  unless w.params.map (·.ty) == fn.params.map (·.ty) && w.retTy == fn.retTy && w.cc == fn.cc &&
      w.retExtAttr == fn.retExtAttr do throw "signature"
  unless q.borrowed bs do throw "owned parameter"
  unless (Loop.fnOf M q.kernel.name).all (· == Loop.lower q.kernel) do throw "kernel name taken"
  unless p.fresh M do throw "Desc.fresh"
  unless p.fns.all ssaCheck do throw "ssaCheck"
  return p

/-! ## The user's function -/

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

/-- Without `mdata`. -/
partial def strip (e : Expr) : Expr := e.replace fun | .mdata _ b => some (strip b) | _ => none

/-- Prove `<statement> f sym` by `lib (Eq.refl f) sym`, on a fresh import of the user's imports and of the
library. Throws if anything fails. `build` is `.lake/build` of this repository. -/
def certify (build sysroot : System.FilePath) (q : Proved) (f : Name) (sym : String) : CoreM Unit := do
  let t0 ← IO.monoMsNow
  let env ← getEnv
  let info ← getConstInfo f
  unless info.levelParams.isEmpty do throwError "universe parameters"
  if let some why ← RuleEngine.checkCone (← RuleEngine.Program.ofEnv env sysroot) [mkConst f]
      ((q.quiet.map (·.2)).getD []) then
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
  unless ← (modToFilePath dir q.library "olean").pathExists do throwError "{q.library} is not built in {dir}"
  -- a module of the program must not stand for one of ours, or the reverse
  for m in env.header.moduleNames do
    if ← dirs.anyM fun dir => (modToFilePath dir m "olean").pathExists then throwError "the program imports {m}"
  let saved ← searchPathRef.get
  let k ← try
      searchPathRef.set (dirs ++ saved)
      RuleEngine.recheck #[thm] #[{ module := q.library }] #[c]
    finally searchPathRef.set saved
  if let some (g, _) := q.quiet then
    let text (n : Name) := (k.find? n).bind fun i => i.value?.map strip
    unless (text f).isSome && text f == text g do throwError "the text is not that of {g}"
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
