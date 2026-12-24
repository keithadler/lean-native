import Lean
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.PhaseExt
import Lean.Elab.Frontend
import LeanNative.Dataflow.LoopLib
import LeanNative.Dataflow.ScalarFn

/-!
# Array loop rules (`LeanNative.Dataflow.ArrayLoops`)

Rewrites elaborated definitions before Lean's compiler sees them. For a matched definition `f` it
adds `f._loops`, a kernel-checked theorem `@f = @f._loops`, and registers that theorem as a
`@[csimp]` replacement; then every local definition is compiled again by Lean's own pipeline.

* Fusion: `simp only` with the core lemmas about `map`, `filter` and `foldl`. The result is a Lean
  term and the equality needs nothing beyond Lean's kernel.
* Chains: `map`/`filter` over an `Array UInt32` becomes `LoopLib.chain`, or `LoopLib.mapAll` without a filter.
* Nests: a doubly nested `Nat.fold` pushing a reduction over two linearly indexed arrays becomes
  `LoopLib.nest`.

`LoopLib` is ordinary Lean source. It is elaborated next to the program, so its theorems are checked
again there, and Lean specializes and compiles it like the program's own code.
-/

namespace LeanNative.Dataflow.ArrayLoops

open Lean Meta Compiler
open LeanNative.Dataflow.ScalarFn

structure Stats where
  fused : Array Name := #[]
  loops : Array Name := #[]
  skipped : Array (Name × String) := #[]

/-! ## The loop library -/

private def libSource : String := include_str "LoopLib.lean"

/-- Elaborate `LoopLib` into the program's environment, once. -/
private def ensureLib : MetaM Unit := do
  let env ← getEnv
  if env.contains ``LoopLib.chain_eq && env.contains ``LoopLib.nest_eq then return
  let input := Parser.mkInputContext libSource "LoopLib.lean"
  let (_, parserState, messages) ← Parser.parseHeader input
  let s ← Elab.IO.processCommands input parserState (Elab.Command.mkState env messages {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then throwError "LoopLib: {← m.data.toString}"
  setEnv s.commandState.env

abbrev RuleM := StateRefT Stats MetaM

/-! ## Fusion -/

def fusionLemmas : Array Name :=
  #[``Array.foldl_map, ``Array.foldl_filter, ``Array.map_map, ``Array.filter_filter]

/-- `some (e', proof of e = e')` when a fusion lemma applies somewhere in `e`. -/
def fuse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut thms : SimpTheorems := {}
  for n in fusionLemmas do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := { zeta := false, zetaDelta := false, proj := false, eta := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, stats) ← simp e ctx
  if stats.usedTheorems.map.isEmpty then return none
  if r.expr == e then return none
  return some (r.expr, ← r.getProof)

/-! ## Element-wise chains with an array result -/

private def isWordArray (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Array 1 do return false
  return (← whnfR ty.appArg!).isConstOf ``UInt32

/-- `stop` is syntactically the default `as.size`. -/
private def isWholeRange (start stop as : Expr) : Bool :=
  (start.nat? == some 0 || start.rawNatLit? == some 0) &&
    match stop.getAppFnArgs with
    | (``Array.size, #[_, a]) => a == as
    | _ => false

/-- Free variables of `e` that are machine words, or `none` if another kind occurs. -/
private def scalarFVars? (e : Expr) (except : Array Expr) : MetaM (Option (Array (Expr × Ty))) := do
  let fvars := (collectFVars {} e).fvarIds.map mkFVar |>.filter (!except.contains ·)
  let mut out := #[]
  for x in fvars do
    let some t ← Ty.ofExpr? (← inferType x) | return none
    if (← x.fvarId!.getDecl).isLet then return none
    out := out.push (x, t)
  return some out

/-- Peel `map`/`filter` from the outside; returns the source array and the element functions. -/
private partial def peel (e : Expr) : MetaM (Expr × Array (Bool × Expr)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Array.map, #[α, β, f, as]) =>
    if (← whnfR α).isConstOf ``UInt32 && (← whnfR β).isConstOf ``UInt32 then
      let (src, fs) ← peel as
      return (src, fs.push (false, f))
    return (e, #[])
  | (``Array.filter, #[α, p, as, start, stop]) =>
    if (← whnfR α).isConstOf ``UInt32 && isWholeRange start stop as then
      let (src, fs) ← peel as
      return (src, fs.push (true, p))
    return (e, #[])
  | _ => return (e, #[])

/-- `(e', proof of e = e')` with `e' = LoopLib.chain p f src`, or `LoopLib.mapAll f src` without a filter. Every element function has to be
    machine arithmetic: the loop also computes `f` for the elements it drops. -/
private def chain? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (src, fs) ← peel e
  if fs.isEmpty then return none
  unless ← isWordArray (← inferType src) do return none
  let some caps ← scalarFVars? (mkAppN (mkConst ``Unit.unit) (fs.map (·.2))) #[] | return none
  for (_, f) in fs do
    let ok ← withLocalDeclD `x (mkConst ``UInt32) fun x =>
      return (← reifyChecked (#[x] ++ caps.map (·.1)) (mkApp f x).headBeta).isSome
    unless ok do return none
  if !fs.any (·.1) then
    let f ← withLocalDeclD `x (mkConst ``UInt32) fun x => do
      mkLambdaFVars #[x] (fs.foldl (fun y (_, f) => (mkApp f y).headBeta) x)
    let e' := mkApp2 (mkConst ``LoopLib.mapAll) f src
    return some (e', ← mkExpectedTypeHint (mkApp2 (mkConst ``LoopLib.map_eq) f src) (← mkEq e e'))
  let mut h ← mkAppM ``LoopLib.nf_source #[src]
  for (isFilter, f) in fs do
    h ← mkAppM (if isFilter then ``LoopLib.nf_filter else ``LoopLib.nf_map) #[f, h]
  let some (_, _, nf) := (← inferType h).eq? | throwError "chain normal form"
  let nf ← Core.betaReduce nf
  let (``Array.map, #[_, _, f, kept]) := nf.getAppFnArgs | throwError "chain normal form"
  let (``Array.filter, #[_, p, _, _, _]) := kept.getAppFnArgs | throwError "chain normal form"
  let e' := mkApp3 (mkConst ``LoopLib.chain) p f src
  let eq ← mkEqTrans h (mkApp3 (mkConst ``LoopLib.chain_eq) p f src)
  return some (e', ← mkExpectedTypeHint eq (← mkEq e e'))

/-! ## Reduction nests -/

/-- A subscript linear in one or two loop variables, each with stride 1 or a loop-free factor. -/
private structure Subscript where
  /-- `(loop variable, stride)`; `none` is stride 1. -/
  terms : Array (Expr × Option Expr)

/-- Match `x`, `x * s`, `s * x` and sums of two of them. -/
private def subscript? (vars : Array Expr) (e : Expr) : Option Subscript := do
  let free (s : Expr) := !vars.any (s.containsFVar ·.fvarId!)
  let term (e : Expr) : Option (Expr × Option Expr) := do
    let e := e.consumeMData
    if vars.contains e then return (e, none)
    let (``HMul.hMul, #[_, _, _, _, a, b]) := e.getAppFnArgs | none
    if vars.contains a && free b then return (a, some b)
    if vars.contains b && free a then return (b, some a)
    none
  let (``HAdd.hAdd, #[_, _, _, _, a, b]) := e.consumeMData.getAppFnArgs | none
  return { terms := #[← term a, ← term b] }

/-- `Nat.fold n (fun i _ acc => body) init` -/
private def fold? (e : Expr) : Option (Expr × Expr × Expr) := do
  let (``Nat.fold, #[_, n, f, init]) := e.consumeMData.getAppFnArgs | none
  return (n, f, init)

private def isEmptyArray (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Array.emptyWithCapacity 2 || e.isAppOfArity ``Array.mkEmpty 2 ||
    e.isAppOfArity ``Array.empty 1 || (e.isAppOfArity ``List.toArray 2 && e.appArg!.isAppOf ``List.nil)

/-- `(e', proof of e = e')` with `e' = LoopLib.nest …`. -/
private def nest? (e : Expr) : MetaM (Option (Expr × Expr)) := OptionT.run do
  let some (rows, _, start) := fold? e | failure
  guard (isEmptyArray start)
  guard (← isWordArray (← inferType e))
  let e' ← zetaReduce e
  let some (_, fi, _) := fold? e' | failure
  lambdaBoundedTelescope fi 3 fun is bi => do
  let #[i, _, outI] := is | failure
  let some (cols, fj, startJ) := fold? bi | failure
  guard (startJ == outI)
  lambdaBoundedTelescope fj 3 fun js bj => do
  let #[j, _, outJ] := js | failure
  let (``Array.push, #[_, o, red]) := bj.consumeMData.getAppFnArgs | failure
  guard (o == outJ)
  let some (inner, fk, init) := fold? red | failure
  lambdaBoundedTelescope fk 3 fun ks bk => do
  let #[k, _, acc] := ks | failure
  let vars := #[i, j, k]
  let bound := is ++ js ++ ks
  let closed (e : Expr) := !bound.any (e.containsFVar ·.fvarId!)
  guard ([rows, cols, inner, init].all closed)
  guard ((← whnfR (← inferType acc)).isConstOf ``UInt32)
  -- the array reads
  let reads ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr bk fun s => do
    if s.isAppOfArity ``getElem! 8 && !s.hasLooseBVars then
      reads.modify fun r => if r.contains s then r else r.push s
  let mut x? : Option (Expr × Expr × Option Expr × Option Expr) := none
  let mut y? := x?
  for r in ← reads.get do
    let arr := r.getArg! 6
    guard (closed arr && (← isWordArray (← inferType arr)))
    let some sub := subscript? vars (r.getArg! 7) | failure
    let find (v : Expr) := sub.terms.findSome? fun (w, s) => if w == v then some s else none
    match find i, find j, find k with
    | some si, none, some sk => guard x?.isNone; x? := some (r, arr, si, sk)
    | none, some sj, some sk => guard y?.isNone; y? := some (r, arr, sj, sk)
    | _, _, _ => failure
  let some (rx, a, ai, ak) := x? | failure
  let some (ry, b, bj', bk') := y? | failure
  -- the step as a function of the accumulator and the two elements
  let word := mkConst ``UInt32
  let step ← withLocalDeclD `x word fun x => withLocalDeclD `y word fun y => do
    let body := bk.replace fun s => if s == rx then some x else if s == ry then some y else none
    let caps ← OptionT.mk (scalarFVars? (mkApp2 (mkConst ``Unit.unit) body init) #[acc, x, y])
    let f ← OptionT.mk (reifyChecked (#[acc, x, y] ++ caps.map (·.1)) body)
    let g ← OptionT.mk (reifyChecked (caps.map (·.1)) init)
    guard (f.ty == .u32 && g.ty == .u32)
    mkLambdaFVars #[acc, x, y] body
  let one := mkNatLit 1
  let strides := #[ai, ak, bk', bj'].map (·.getD one)
  let ixA ← mkLambdaFVars #[i, k] (rx.getArg! 7)
  let ixB ← mkLambdaFVars #[k, j] (ry.getArg! 7)
  let hA ← OptionT.mk (linear? i k (rx.getArg! 7) strides[0]! strides[1]!)
  let hB ← OptionT.mk (linear? k j (ry.getArg! 7) strides[2]! strides[3]!)
  let args := #[step, init, rows, cols, inner]
  let source := mkAppN (mkConst ``LoopLib.source) (args ++ #[ixA, ixB, a, b])
  unless ← withDefault (isDefEq source e) do throwError "nest is not an instance of LoopLib.source"
  let orig := mkLambda `u .default (mkConst ``Unit) e
  let ho ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e source)
  let e' := mkAppN (mkConst ``LoopLib.nest) (args ++ strides ++ #[ixA, ixB, a, b, orig])
  let h := mkAppN (mkConst ``LoopLib.nest_eq) (args ++ strides ++ #[ixA, ixB, a, b, hA, hB, orig, ho])
  return (e', ← mkExpectedTypeHint h (← mkEq e e'))
where
  /-- `∀ x y, sub = x * sx + y * sy`. -/
  linear? (x y sub sx sy : Expr) : MetaM (Option Expr) := do
    let goal ← mkEq sub (mkNatAdd (mkNatMul x sx) (mkNatMul y sy))
    let m ← mkFreshExprMVar goal
    let mut thms : SimpTheorems := {}
    for n in [``eq_self, ``Nat.mul_one, ``Nat.one_mul, ``Nat.mul_comm, ``Nat.add_comm] do thms ← thms.addConst n
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    match ← simpTarget m.mvarId! ctx with
    | (none, _) => return some (← mkLambdaFVars #[x, y] (← instantiateMVars m))
    | _ => return none

/-! ## Driver -/

/-- Worth elaborating the library for: a map, a filter, or a fold that pushes. -/
private def candidate (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOf ``Array.filter || s.isAppOf ``Array.map).isSome ||
    ((e.find? (·.isAppOf ``Nat.fold)).isSome && (e.find? (·.isAppOf ``Array.push)).isSome)

/-- Rewrite every chain and nest in `e`, under binders, with a proof. -/
private def replaceLoops (declName : Name) (e : Expr) : RuleM (Option (Expr × Expr)) := do
  unless candidate e do return none
  ensureLib
  let found ← IO.mkRef (#[] : Array Name)
  let pre (e : Expr) : SimpM Simp.Step := do
    let note (kind : String) := found.modify fun l => l.push (declName ++ .mkSimple s!"_{kind}_{l.size}")
    if let some (e', p) ← withDefault (nest? e) then
      note "nest"
      return .done { expr := e', proof? := some p }
    if let some (e', p) ← withDefault (chain? e) then
      note "chain"
      return .continue (some { expr := e', proof? := some p })
    return .continue
  let ctx ← Simp.mkContext (config := { zeta := false, zetaDelta := false, beta := false, proj := false, eta := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.main e ctx (methods := { pre })
  let loops ← found.get
  if loops.isEmpty then return none
  modify fun s => { s with loops := s.loops ++ loops }
  return some (r.expr, ← r.getProof)

/-- Try every rule on `declName`; on success register the replacement as a `csimp` entry. -/
def optimizeDecl (declName : Name) : RuleM Unit := do
  let some (.defnInfo info) := (← getEnv).find? declName | return
  unless info.levelParams.isEmpty && info.safety == .safe && info.all.length == 1 do return
  if isExtern (← getEnv) declName || (getImplementedBy? (← getEnv) declName).isSome then return
  let (value₁, proof₁) ← match ← fuse? info.value with
    | some (v, p) => do
      modify fun s => { s with fused := s.fused.push declName }
      pure (v, p)
    | none => pure (info.value, ← mkEqRefl info.value)
  let (value, proof) ← match ← replaceLoops declName value₁ with
    | some (v, p) => pure (v, ← mkEqTrans proof₁ p)
    | none => pure (value₁, proof₁)
  if value == info.value then return
  let newName := declName ++ `_loops
  addDecl <| .defnDecl { info with name := newName, value, all := [newName] }
  let thmName := declName ++ `_loops_eq
  addDecl <| .thmDecl {
    name := thmName, levelParams := []
    type := ← mkEq (mkConst declName) (mkConst newName), value := proof }
  compileDecls #[newName]
  CSimp.add thmName .global

/-- Definitions of this file that Lean compiled, in compilation order, grouped by mutual block. -/
def localCompiled (env : Environment) : Array (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for n in (LCNF.declOrderExt.getState env).1.reverse do
    if seen.contains n then continue
    match env.find? n with
    | some (.defnInfo i) =>
      out := out.push i.all.toArray
      seen := i.all.foldl (·.insert ·) seen
    | some (.opaqueInfo i) =>
      out := out.push i.all.toArray
      seen := i.all.foldl (·.insert ·) seen
    | _ => pure ()
  return out

/-- `private_ext% Module name`: a private compiler extension of the toolchain. -/
elab "private_ext% " m:ident n:ident : term =>
  return mkConst (mkPrivateNameCore m.getId n.getId)

private def copyExt {α β σ} [Inhabited σ] (fresh env : Environment) (ext : PersistentEnvExtension α β σ) :
    Environment :=
  ext.setState env (ext.getState fresh)

/-- Forget the impure code of this file; extension states return to `fresh`'s, an environment
    holding only the imports. -/
def resetImpure (fresh env : Environment) : Environment := Id.run do
  let mut env := copyExt fresh env LCNF.impureSigExt
  env := copyExt fresh env IR.declMapExt
  env := LCNF.impureExt.setState env (LCNF.impureExt.getState fresh)
  env := LCNF.declOrderExt.setState env (LCNF.declOrderExt.getState fresh)
  let ground := private_ext% Lean.Compiler.LCNF.SimpleGroundExpr Lean.Compiler.LCNF.simpleGroundDeclExt
  env := ground.setState env (ground.getState fresh)
  env := closedTermCacheExt.setState env (closedTermCacheExt.getState fresh)
  env := LCNF.auxDeclCacheExt.setState env (LCNF.auxDeclCacheExt.getState fresh)
  return env

/-- Forget all code generated for this file. -/
def resetCompiler (fresh env : Environment) : Environment := Id.run do
  let mut env := resetImpure fresh env
  env := copyExt fresh env LCNF.baseExt
  env := copyExt fresh env LCNF.monoExt
  env := copyExt fresh env LCNF.UnreachableBranches.functionSummariesExt
  env := copyExt fresh env LCNF.specExtension
  env := copyExt fresh env (private_ext% Lean.Compiler.LCNF.Specialize Lean.Compiler.LCNF.Specialize.specCacheExt)
  return env

/-- Apply the rules to every definition of the elaborated file and compile it again. Any failure
    leaves the definition as Lean compiled it, running out of heartbeats or stack included. -/
def run (fresh : Environment) : CoreM Stats := do
  let env ← getEnv
  let groups := localCompiled env
  setEnv (resetCompiler fresh env)
  let mut st : Stats := {}
  for g in groups do
    if h : g.size = 1 then
      let saved ← Core.saveState
      let before := st
      let attempt : CoreM Stats := do
        let ((), st') ← withCurrHeartbeats ((optimizeDecl g[0]).run before |>.run')
        withCurrHeartbeats (compileDecls g)
        return st'
      let skip (e : Exception) : CoreM Stats := do
        let why ← e.toMessageData.toString
        saved.restore
        withCurrHeartbeats (compileDecls g)
        return { before with skipped := before.skipped.push (g[0], why) }
      st ← tryCatchRuntimeEx attempt skip
    else
      withCurrHeartbeats (compileDecls g)
  return st

end LeanNative.Dataflow.ArrayLoops
