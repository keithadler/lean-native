import Lean
import LeanNative.Rewrite.Rules

/-!
# Rewriting a program with proved general equations

`LEAN_NATIVE_RULES=1` turns this on. A rule is a theorem

  `theorem r {params} (unfold₁ : ∀ xs, g xs = body) … (side₁ : P) … (guard : test = true) : naive params = fast params`

from the rules library. For every definition `f` of the program, right after the command that defines it, the engine
looks for subterms that are instances of `naive`, proves the hypotheses, defines `f._fast` and has the kernel check
`f = f._fast`. That theorem is registered as a `csimp` lemma, so later definitions call `f._fast`. The hypotheses:

* `unfold…`: `g` was matched with a recursive helper of the program; its unfold lemma is matched with `body`.
* `guard…`: tested at run time; `f._fast` is `if test then fast else f`.
* all others: closed by the fixed tactic list `sideTactic`.

If anything fails, nothing is added to the environment and the original definition is compiled.
Matching looks at terms only, never at names or sizes.
-/

open Lean Meta Elab

namespace LeanNative.Driver.RuleEngine

/-- The table: one theorem per rule. -/
def ruleTable : List Name := [
  `LeanNative.Rules.Divisors.rule,
  `LeanNative.Rules.Subarray.rule,
  `LeanNative.Rules.Buckets.rule,
  `LeanNative.Rules.Search.rule,
  `LeanNative.Rules.Stages.rule
]

def rulesModule : Name := `LeanNative.Rewrite.Rules

/-- The fixed list of tactics for side conditions. -/
def sideTactic : CoreM Syntax := `(term| by
  intros
  first
  | assumption
  | rfl
  | ac_rfl
  | omega
  | grind)

/-! ## Matching -/

/-- Remove `mdata`, `let` and head beta redexes at the root. -/
partial def expose (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => expose b
  | .fvar x => match ← x.getValue? with
    | some v => expose v
    | none => return e
  | .letE _ _ v b _ => expose (b.instantiate1 v)
  | _ =>
    if e.isHeadBetaTarget then expose e.headBeta
    else match e with
      | .proj .. => return (← reduceProj? e).getD e
      | _ => return e

/-- Match `pat` (with metavariables for the parameters) with `e`. A parameter applied to terms, `?op acc (h i)`, is
solved by abstracting these terms in `e`. Everything else has to agree structurally, up to `let`, beta, reducible
definitions and instances. The result is only a proposal: the kernel checks the equation. -/
partial def matchTerm (pat e : Expr) : MetaM Bool := do
  let pat ← expose pat
  let e ← expose e
  if !pat.hasExprMVar then return ← withReducibleAndInstances <| isDefEq pat e
  let fn := pat.getAppFn
  if fn.isMVar then
    let args := pat.getAppArgs
    if args.isEmpty then
      return ← withReducibleAndInstances <| isDefEq fn e
    let mut body := e
    for a in args.reverse do
      let mut a ← instantiateMVars a
      if a.hasExprMVar then
        -- `?post (?g x 0)`: `?g` can only be a recursive helper of the program
        unless a.isApp && a.getAppFn.isMVar do return false
        let some t ← helperCall? a body | return false
        a := t
      let ty ← instantiateMVars (← inferType a)
      let abs ← withReducibleAndInstances <| kabstract (← zetaAll body) (← zetaAll a)
      body := .lam `x ty abs .default
    unless ← isTypeCorrect body do return false
    return ← withReducibleAndInstances <| isDefEq fn body
  match pat, e with
  | .lam n d b bi, .lam _ d' b' _ | .forallE n d b bi, .forallE _ d' b' _ =>
    unless ← matchTerm d d' do return false
    withLocalDecl n bi (← instantiateMVars d') fun x => matchTerm (b.instantiate1 x) (b'.instantiate1 x)
  | .app .., _ =>
    let efn := e.getAppFn
    if fn.isConst && efn.isConst && fn.constName! == efn.constName! && pat.getAppNumArgs == e.getAppNumArgs then
      unless ← isDefEq fn efn do return false
      for a in pat.getAppArgs, b in e.getAppArgs do
        unless ← matchTerm a b do return false
      return true
    else if let some e' ← withReducible <| unfoldDefinition? e then matchTerm pat e'
    else if fn.isFVar && fn == efn && pat.getAppNumArgs == e.getAppNumArgs then
      for a in pat.getAppArgs, b in e.getAppArgs do
        unless ← matchTerm a b do return false
      return true
    else return false
  | _, _ => withReducibleAndInstances <| isDefEq pat e
where
  helperCall? (a body : Expr) : MetaM (Option Expr) := do
    let env ← getEnv
    let mut cands : Array Expr := #[]
    let mut todo := [body]
    while true do
      let t :: more := todo | break
      todo := more
      if let .const c _ := t.getAppFn then
        if t.isApp && !t.hasLooseBVars && (env.getModuleIdxFor? c).isNone then
          if (← getUnfoldEqnFor? c).isSome then cands := cands.push t
      todo := (match t with
        | .app .. => t.getAppArgs.toList
        | .lam _ _ b _ => [b]
        | .letE _ _ v b _ => [v, b]
        | .mdata _ b | .proj _ _ b => [b]
        | _ => []) ++ todo
    for t in cands do
      let saved ← saveState
      if ← matchTerm a t then return some (← instantiateMVars a)
      saved.restore
    return none
  zetaAll (e : Expr) : MetaM Expr := do
    Core.betaReduce (← zetaReduce (← instantiateMVars e))

/-! ## Constants that must not take part -/

/-- Constants of the program (not of imported modules) reachable from `e`. -/
partial def programConsts (e : Expr) : CoreM NameSet := do
  let env ← getEnv
  let rec go (todo : List Name) (seen : NameSet) : NameSet :=
    match todo with
    | [] => seen
    | n :: rest =>
      if seen.contains n || (env.getModuleIdxFor? n).isSome then go rest seen
      else
        let more := match env.find? n with
          | some (.defnInfo c) => c.value.getUsedConstants.toList
          | some (.opaqueInfo c) => c.value.getUsedConstants.toList
          | _ => []
        go (more ++ rest) (seen.insert n)
  return go e.getUsedConstants.toList {}

/-- Why the compiled code of `n` need not be the code of its definition. -/
def overridden? (n : Name) : CoreM (Option String) := do
  let env ← getEnv
  if (Compiler.getImplementedBy? env n).isSome then return some s!"{n} is implemented_by another function"
  if isExtern env n then return some s!"{n} is extern"
  if (Compiler.CSimp.ext.getState env).map.contains n then return some s!"{n} has a csimp lemma"
  match env.find? n with
  | some (.defnInfo c) => if c.safety != .safe then return some s!"{n} is unsafe or partial"
  | some (.opaqueInfo _) => return some s!"{n} is opaque"
  | _ => pure ()
  return none

/-! ## One rule at one term -/

structure Hit where
  rule : Name
  /-- run-time test, if the rule has one -/
  guard? : Option Expr
  fast : Expr
  /-- `term = fast`, under `guard = true` if there is a guard -/
  proof : Expr

/-- Assign `m : ∀ xs, ?g xs = body` where `?g` is known: take the unfold lemma of the helper and match its right side. -/
def solveUnfold (m : MVarId) : MetaM Bool := do
  forallTelescopeReducing (← instantiateMVars (← m.getType)) fun xs t => do
    let some (_, lhs, rhs) := t.eq? | return false
    let lhs := (← instantiateMVars lhs).headBeta
    -- the text is already in place, without a helper
    let saved ← saveState
    if ← matchTerm rhs lhs then
      let pf ← mkEqRefl lhs
      if ← isDefEq (← inferType pf) (← mkEq lhs (← instantiateMVars rhs)) then
        m.assign (← mkLambdaFVars xs pf)
        return true
    saved.restore
    let .const c _ := lhs.getAppFn | return false
    let some eqn ← getUnfoldEqnFor? c (nonRec := true) | return false
    let eqnE ← mkConstWithFreshMVarLevels eqn
    let (ys, _, eqnT) ← forallMetaTelescope (← inferType eqnE)
    let some (_, l, r) := eqnT.eq? | return false
    unless ← isDefEq l lhs do return false
    unless ← matchTerm rhs (← instantiateMVars r) do return false
    let pf ← instantiateMVars (mkAppN eqnE ys)
    unless ← isDefEq (← inferType pf) (← mkEq lhs (← instantiateMVars rhs)) do return false
    m.assign (← mkLambdaFVars xs pf)
    return true

/-- Close a side condition with `sideTactic`. Propositions stored in structures of the program (`x.sorted`) may be used. -/
def solveSide (type : Expr) : MetaM (Option Expr) := do
  let stx ← sideTactic
  try
    let mut facts : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnf d.type
      let .const s _ := ty.getAppFn | continue
      let env ← getEnv
      unless isStructure env s do continue
      if (env.getModuleIdxFor? s).isSome then continue
      for fld in getStructureFields env s do
        let some p ← (try some <$> mkProjection d.toExpr fld catch _ => pure none) | continue
        if ← isProp (← inferType p) then facts := facts.push p
    let mut goal := type
    for p in facts.reverse do goal := .forallE `stored (← inferType p) goal .default
    let pf ← Term.TermElabM.run' do
      let pf ← Term.elabTermEnsuringType stx goal
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars pf
    if pf.hasSorry || pf.hasExprMVar then return none
    return some (mkAppN pf facts)
  catch _ => return none

/-- `true` if the root of the pattern can be the root of `e`; saves the full match. -/
def sameRoot (pat e : Expr) : Bool :=
  match pat.getAppFn, e.getAppFn with
  | .const a _, .const b _ => a == b && pat.getAppNumArgs == e.getAppNumArgs
  | _, _ => false

inductive Outcome where
  | miss
  | refused (why : String)
  | hit (h : Hit)

def tryRule (rule : Name) (e : Expr) : MetaM Outcome := withNewMCtxDepth do
  let info ← getConstInfo rule
  let us ← mkFreshLevelMVars info.levelParams.length
  let (ms, bis, concl) ← forallMetaTelescope (info.instantiateTypeLevelParams us)
  let some (_, lhs, rhs) := concl.eq? | return .refused "the rule is not an equation"
  unless sameRoot lhs e do return .miss
  unless ← matchTerm lhs e do return .miss
  let mut guard? : Option Expr := none
  let mut guardM? : Option Expr := none
  let ctorNames ← forallTelescope info.type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  -- helpers first: they fix the remaining parameters
  for m in ms, n in ctorNames do
    if "unfold".isPrefixOf n.toString then
      unless ← solveUnfold m.mvarId! do return .refused s!"helper does not have the shape {n}"
  for m in ms, n in ctorNames, bi in bis do
    if ← m.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType m)
    if bi.isInstImplicit then
      let some i ← synthInstance? ty | return .refused s!"no instance for {n}"
      m.mvarId!.assign i
    else if ty.hasExprMVar then return .refused s!"parameter of {n} not determined"
    else if !(← isProp ty) then return .refused s!"parameter {n} not determined"
    else if "guard".isPrefixOf n.toString then
      let some (_, g, _) := ty.eq? | return .refused "guard is not a test"
      guard? := some g; guardM? := some m
    else
      let some pf ← solveSide ty | return .refused s!"side condition `{n}` not proved: {← ppExpr ty}"
      m.mvarId!.assign pf
  let fast ← Core.betaReduce (← instantiateMVars rhs)
  let mut proof ← instantiateMVars (mkAppN (mkConst rule us) ms)
  if let some g := guardM? then
    let ty ← instantiateMVars (← inferType g)
    proof := .lam `guard ty (proof.abstract #[g]) .default
  if proof.hasExprMVar || fast.hasExprMVar || proof.hasLevelMVar then return .refused "not all parameters determined"
  return .hit { rule, guard?, fast, proof }

/-! ## One definition -/

structure Search where
  hits : Array Hit := #[]
  refusals : Array String := #[]
  matchNs : Nat := 0

/-- Put the values of `let` variables into `e`, so that the check for overridden constants sees them. -/
def letValues (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .fvar x := e | return .continue
    match ← x.getValue? with
    | some v => return .visit v
    | none => return .continue)

/-- Look for rule instances in `body` from the outside in and return `(new body, proof of body = new body)`.
Guards stay with the term they belong to: `if guard then fast else term`. -/
def rewriteBody (body : Expr) (st : IO.Ref Search) : MetaM (Option (Expr × Expr)) := do
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars || !e.isApp then return .continue
    for r in ruleTable do
      unless (← getEnv).contains r do continue
      match ← (tryRule r e : MetaM Outcome) with
      | .miss => pure ()
      | .refused why => st.modify fun s => { s with refusals := s.refusals.push s!"{r}: {why}" }
      | .hit h =>
        for c in ← programConsts (← letValues e) do
          if let some why ← overridden? c then
            st.modify fun s => { s with refusals := s.refusals.push s!"{r}: {why}" }
            return .continue
        st.modify fun s => { s with hits := s.hits.push h }
        match h.guard? with
        | none => return .done { expr := h.fast, proof? := some h.proof }
        | some g =>
          let c ← mkEq g (mkConst ``true)
          let new ← mkAppM ``ite #[c, h.fast, e]
          let pf ← mkAppM ``LeanNative.Rules.guarded #[h.proof]
          return .done { expr := new, proof? := some pf }
    return .continue
  -- the simplifier only serves to visit subterms and to assemble the congruence proof
  let config : Simp.Config := {
    zeta := false, zetaUnused := false, zetaHave := false, beta := false, eta := false, proj := false, iota := false
    dsimp := false, implicitDefEqProofs := false, letToHave := false }
  let ctx ← Simp.mkContext config
  let (r, _) ← Simp.main body ctx (methods := { pre := pre, post := (fun _ => return .continue), discharge? := (fun _ => return none) })
  if (← st.get).hits.isEmpty then return none
  return some (r.expr, ← r.getProof)

/-- The same below leading `let`s. The matcher sees their values (`expose`), so steps with names of their own match as
well; a `let` whose variable is no longer used is dropped by the compiler. -/
partial def rewriteSteps (body : Expr) (st : IO.Ref Search) : MetaM (Option (Expr × Expr)) := do
  match body with
  | .mdata _ b => rewriteSteps b st
  | .letE n t v b _ =>
    let v' ← rewriteBody v st
    withLetDecl n t v fun x => do
      let b := b.instantiate1 x
      match v', ← rewriteSteps b st with
      | none, none => return none
      | none, some (new, pf) => return some (← mkLetFVars #[x] new (usedLetOnly := false), ← mkLetFVars #[x] pf (usedLetOnly := false))
      | some _, _ => rewriteBody (← mkLetFVars #[x] b (usedLetOnly := false)) st
  | _ => rewriteBody body st

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Try to replace `f`. All changes to the environment are undone if anything fails. -/
def processDecl (f : Name) : CoreM Unit := do
  let env0 ← getEnv
  let some (.defnInfo info) := env0.find? f | return
  if info.safety != .safe || f.isInternalDetail || isNoncomputable env0 f then return
  if ← Meta.MetaM.run' (isProp info.type <||> isTypeFormerType info.type) then return
  if info.value.getUsedConstants.contains f then return
  let st ← IO.mkRef ({} : Search)
  let t0 ← IO.monoNanosNow
  let say (s : String) : CoreM Unit := IO.eprintln s!"[lean-native] rules: {f}: {s}"
  try
    let res ← Meta.MetaM.run' <| withOptions (fun o => o.setBool `linter.all false) do
      lambdaTelescope info.value fun xs body => do
        let some (new, pf) ← rewriteSteps body st | return none
        let hits := (← st.get).hits
        if let some why ← overridden? f then
          say s!"not rewritten, {why}"; return none
        let us := info.levelParams.map mkLevelParam
        let fast := f ++ `_fast
        let value ← instantiateMVars (← mkLambdaFVars xs new)
        let t1 ← IO.monoNanosNow
        addAndCompile <| .defnDecl {
          name := fast, levelParams := info.levelParams, type := info.type, value,
          hints := .abbrev, safety := .safe }
        let type ← mkEq (mkConst f us) (mkConst fast us)
        let mut p := pf
        for x in xs.reverse do p ← mkFunExt (← mkLambdaFVars #[x] p)
        let thm := f ++ `_eq_fast
        addDecl <| .thmDecl { name := thm, levelParams := info.levelParams, type, value := ← instantiateMVars p }
        let axioms ← collectAxioms thm
        for a in axioms do
          unless allowedAxioms.contains a do throwError "the equation depends on the axiom {a}"
        Compiler.CSimp.add thm .global
        let t2 ← IO.monoNanosNow
        return some (hits, t1, t2)
    match res with
    | some (hits, t1, t2) =>
      let names := ", ".intercalate (hits.toList.map (toString ·.rule))
      say s!"replaced by {f}._fast with {names} (matching and side conditions {(t1 - t0) / 1000} us, definition, kernel check and compilation {(t2 - t1) / 1000} us)"
    | none => setEnv env0
  catch e =>
    setEnv env0
    say s!"not rewritten, {← e.toMessageData.toString}"
  for r in (← st.get).refusals.toList.eraseDups do say s!"original code kept for {r.replace "\n" " "}"
where
  mkFunExt (h : Expr) : MetaM Expr := mkAppM ``funext #[h]

/-! ## The frontend loop -/

/-- Elaborate `src` like `Lean.Elab.runFrontend`, command by command, with the rules library imported and every new
definition offered to the rules. `none` if there was any error; the caller then uses the ordinary frontend. -/
def elaborate (src filePath : String) (opts : Options) (modName : Name) : IO (Option Environment) := do
  let ictx := Parser.mkInputContext src filePath
  let (header, pstate, msgs) ← Parser.parseHeader ictx
  let imports := Elab.headerToImports header
  let env ← importModules (loadExts := true) (imports.push { module := rulesModule }) opts
  let env := env.setMainModule modName
  if msgs.hasErrors then return none
  let mut st : Frontend.State := { commandState := Command.mkState env msgs opts, parserState := pstate, cmdPos := pstate.pos }
  let mut done := false
  while !done do
    let before := st.commandState.env
    let (d, st') ← (Frontend.processCommand.run { inputCtx := ictx }).run st
    st := st'
    done := d
    if st.commandState.messages.hasErrors then return none
    let env := st.commandState.env
    let news := env.constants.map₂.foldl (init := #[]) fun acc n _ =>
      if before.constants.map₂.contains n then acc else acc.push n
    if news.isEmpty then continue
    let ctx : Core.Context := { fileName := filePath, fileMap := ictx.fileMap, options := opts, maxHeartbeats := 400000000 }
    let ((), s) ← (news.forM processDecl).toIO ctx { env }
    st := { st with commandState := { st.commandState with env := s.env } }
  if st.commandState.messages.hasErrors then return none
  return some st.commandState.env

/-- Drop the call of the library's module initializer from `EmitC` output: all library code that is used has been
inlined or specialised into the program. (If something was left, linking fails and the program is built without rules.) -/
def dropLibraryInit (env : Environment) (c : String) : String :=
  let pkg? := (env.getModuleIdx? rulesModule).bind (env.getModulePackageByIdx? ·)
  let fn := mkModuleInitializationFunctionName rulesModule pkg?
  let c := String.join (c.splitOn s!"lean_object* {fn}(uint8_t builtin);\n")
  String.join (c.splitOn s!"res = {fn}(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n")

end LeanNative.Driver.RuleEngine
