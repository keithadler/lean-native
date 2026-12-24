import Lean
import LeanNative.Rewrite.Rules

/-!
# Rewriting a finished program with proved general equations

`LEAN_NATIVE_RULES=1` turns this on. A rule is a theorem

  `theorem r {params} (unfold₁ : ∀ xs, g xs = body) … (side₁ : P) … (guard : test = true) : naive params = fast params`

from the rules library. The order of events:

1. The program is elaborated and compiled by stock Lean, under exactly its own imports (`withElaboratedFile`). The engine
   starts from that finished environment and never elaborates the program again, so no part of it can see the library.
2. The rules library is copied into the finished environment (`bringLibrary`).
3. In every definition `f` the engine looks for instances of `naive`, proves the hypotheses and defines `f._fast` and the
   theorem `f = f._fast` (`processDecl`). The hypotheses:
   * `unfold…`: `g` was matched with a recursive helper of the program; its unfold lemma is matched with `body`.
   * `guard…`: tested at run time; `f._fast` is `if test then fast else f`.
   * all others: closed by the fixed tactic list `sideTactic`.
4. `f` is kept as it is if compiled code reachable from it need not be the code of its definition (`checkCone`).
5. The kernel checks `f = f._fast` again, with everything below it, on top of a fresh import of the program's own imports
   (`recheck`).
6. The compiled code of `f` becomes a call of `f._fast` (`redirect`). All other code stays what stock Lean generated,
   except that arguments which are now only read are borrowed, as stock Lean does (`lend`).

If anything fails, the finished environment is used unchanged.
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

/-- Printing to the error stream from pure code: the naive and the fast form may do it a different number of times. -/
def noisy : List Name := [``dbgTrace, ``dbgTraceVal, ``dbgTraceIfShared, ``dbgStackTrace, ``dbgSleep, ``panic, ``panicCore,
  ``panicWithPos, ``panicWithPosWithDecl]

/-- By convention the toolchain marks functions that may panic with `!`. -/
def isNoisy (n : Name) : Bool :=
  noisy.contains n || (match n with | .str _ s => s.contains '!' | _ => false)

/-- What has to be known about the finished program. -/
structure Program where
  /-- the environment stock Lean left behind -/
  env : Environment
  /-- real path of the toolchain's library -/
  toolchain : String
  /-- constants `a` of equations `a = b` stated by the program: any of them may have been a `csimp` lemma for a while -/
  replaced : NameSet

/-- Does the module of `n` belong to the toolchain? -/
def ofToolchain (p : Program) (cache : IO.Ref (Std.HashMap Nat Bool)) (i : ModuleIdx) : IO Bool := do
  if let some b := (← cache.get)[i.toNat]? then return b
  let some m := p.env.header.moduleNames[i.toNat]? | return false
  let b ← try pure ((← IO.FS.realPath (← findOLean m)).toString.startsWith (p.toolchain ++ "/")) catch _ => pure false
  cache.modify (·.insert i.toNat b)
  return b

def equatedConst? (type : Expr) : Option Name :=
  match type.eq? with
  | some (_, .const a _, .const _ _) => some a
  | _ => none

def Program.ofEnv (env : Environment) (sysroot : System.FilePath) : IO Program := do
  let p : Program := { env, toolchain := (← IO.FS.realPath (sysroot / "lib" / "lean")).toString, replaced := {} }
  let cache ← IO.mkRef {}
  let mut replaced := env.constants.map₂.foldl (init := ({} : NameSet)) fun s _ c =>
    if let some a := equatedConst? c.type then s.insert a else s
  for i in [0:env.header.moduleData.size] do
    unless ← ofToolchain p cache i do
      for c in env.header.moduleData[i]!.constants do
        if let some a := equatedConst? c.type then replaced := replaced.insert a
  return { p with replaced }

def isRecursive (env : Environment) (n : Name) : Bool :=
  (Structural.eqnInfoExt.find? env n).isSome || (WF.eqnInfoExt.find? env n).isSome ||
    (PartialFixpoint.eqnInfoExt.find? env n).isSome

/-- Why the compiled code of the program's constant `n` need not be the code of its definition. `implemented_by` and
`extern` cannot be withdrawn or made local, so the final state shows every use of them. -/
def overridden? (env : Environment) (n : Name) : Option String :=
  if (Compiler.getImplementedBy? env n).isSome then some s!"{n} is implemented_by another function"
  else if isExtern env n then some s!"{n} is extern"
  else if hasInitAttr env n then some s!"{n} is computed by an initializer"
  else if env.contains (Compiler.mkUnsafeRecName n) && !isRecursive env n then some s!"{n} has foreign compiled code"
  else match env.find? n with
    | some (.defnInfo c) => if c.safety != .safe then some s!"{n} is unsafe or partial" else none
    | some (.opaqueInfo _) => some s!"{n} is opaque"
    | some (.axiomInfo _) => some s!"{n} is an axiom"
    | _ => none

/-- Look at everything the code of `roots` can reach. The reason to refuse, if there is one. `silent`: functions with a
`!` for which the caller shows that they are never called outside of their range where the fast form runs. -/
def checkCone (p : Program) (roots : List Expr) (silent : List Name := []) : CoreM (Option String) := do
  let env ← getEnv
  let cache ← IO.mkRef {}
  let mut seen : NameSet := {}
  let mut todo := roots.flatMap (·.getUsedConstants.toList)
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || (Compiler.isUnsafeRecName? n).isSome then continue
    seen := seen.insert n
    if p.replaced.contains n then return some s!"{n} may have been replaced by a csimp lemma"
    match env.getModuleIdxFor? n with
    | some i =>
      unless ← ofToolchain p cache i do return some s!"{n} belongs to an imported module outside the toolchain"
      -- the toolchain's own code is trusted; it is only searched for constants the program replaced
      if p.replaced.isEmpty then continue
    | none =>
      if p.env.contains n then
        if let some why := overridden? env n then return some why
    match env.find? n with
    | some (.defnInfo c) =>
      let used := c.value.getUsedConstants.toList
      if p.env.contains n && (env.getModuleIdxFor? n).isNone then
        if let some d := used.find? (fun d => isNoisy d && !silent.contains d) then return some s!"{n} uses {d}, which writes to the error stream"
      todo := used ++ todo
    | some (.opaqueInfo c) => todo := c.value.getUsedConstants.toList ++ todo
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
        st.modify fun s => { s with hits := s.hits.push h }
        match h.guard? with
        | none => return .done { expr := h.fast, proof? := some h.proof }
        | some g =>
          let c ← mkEq g (mkConst ``true)
          -- the instance is named: the program may have instances of its own
          let new ← mkAppOptM ``ite #[none, c, mkApp2 (mkConst ``instDecidableEqBool) g (mkConst ``true), h.fast, e]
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

def say (s : String) : IO Unit := IO.eprintln s!"[lean-native] rules: {s}"

/-- Try to define `f._fast` and to prove `f = f._fast`. All changes to the environment are undone if anything fails. -/
def processDecl (p : Program) (f : Name) : CoreM Bool := do
  let env0 ← getEnv
  let some (.defnInfo info) := env0.find? f | return false
  if info.safety != .safe || f.isInternalDetail || isNoncomputable env0 f then return false
  if ← Meta.MetaM.run' (isProp info.type <||> isTypeFormerType info.type) then return false
  if info.value.getUsedConstants.contains f then return false
  let st ← IO.mkRef ({} : Search)
  let t0 ← IO.monoNanosNow
  let ok ← try
    Meta.MetaM.run' <| lambdaTelescope info.value fun xs body => do
      let some (new, pf) ← rewriteSteps body st | return false
      let hits := (← st.get).hits
      let us := info.levelParams.map mkLevelParam
      let fast := f ++ `_fast
      let value ← instantiateMVars (← mkLambdaFVars xs new)
      if let some why ← checkCone p [mkConst f us, value] then
        say s!"{f}: not rewritten, {why}"
        return false
      let t1 ← IO.monoNanosNow
      addAndCompile <| .defnDecl {
        name := fast, levelParams := info.levelParams, type := info.type, value,
        hints := .abbrev, safety := .safe }
      let type ← mkEq (mkConst f us) (mkConst fast us)
      let mut p := pf
      for x in xs.reverse do p ← mkFunExt (← mkLambdaFVars #[x] p)
      let thm := f ++ `_eq_fast
      addDecl <| .thmDecl { name := thm, levelParams := info.levelParams, type, value := ← instantiateMVars p }
      for a in ← collectAxioms thm do
        unless allowedAxioms.contains a do throwError "the equation depends on the axiom {a}"
      let t2 ← IO.monoNanosNow
      let names := ", ".intercalate (hits.toList.map (toString ·.rule))
      say s!"{f}: equal to {f}._fast by {names} (matching and side conditions {(t1 - t0) / 1000} us, definition, kernel check and compilation {(t2 - t1) / 1000} us)"
      return true
  catch e =>
    say s!"{f}: not rewritten, {← e.toMessageData.toString}"
    pure false
  for r in (← st.get).refusals.toList.eraseDups do say s!"{f}: original code kept for {r.replace "\n" " "}"
  unless ok do setEnv env0
  return ok
where
  mkFunExt (h : Expr) : MetaM Expr := mkAppM ``funext #[h]

/-! ## The rules library in the finished environment -/

/-- Constants whose code is needed by the code of `n`. Recursive functions are compiled from their recursion equations. -/
def codeConsts (lib : Environment) (n : Name) : List Name :=
  match lib.find? (Compiler.mkUnsafeRecName n) <|> lib.find? n with
  | some (.defnInfo c) => c.value.getUsedConstants.toList.map fun m => (Compiler.isUnsafeRecName? m).getD m
  | _ => []

/-- Private names of the library's modules get a public name of their own: private names of different modules may not meet
in one file. -/
def publicName (n : Name) : Name :=
  match privatePrefix? n with
  | some p => (`LeanNative.Rules.Private ++ p.replacePrefix `_private .anonymous).components.foldl (init := .anonymous)
      (fun acc c => match c with | .num _ k => .str acc s!"m{k}" | c => acc ++ c) ++ privateToUserName n
  | none => n

partial def publicExpr (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (publicName n) us)
    | .proj n i b => if isPrivateName n then some (.proj (publicName n) i (publicExpr b)) else none
    | _ => none

/-- Copy the library, with the attributes that matter for matching and compilation, and compile what the right sides of
the rules use. The kernel does not look at the copies here: `recheck` sends all that an equation rests on to it. -/
def bringLibrary (lib : Environment) : CoreM Unit := do
  let mine (n : Name) : Bool := match lib.getModuleIdxFor? n with
    | some i => (`LeanNative).isPrefixOf lib.header.moduleNames[i.toNat]!
    | none => false
  if (← getEnv).constants.map₂.toList.any (fun (n, _) => (`LeanNative.Rules).isPrefixOf n) then
    throwError "the program has constants in the namespace of the rules library"
  -- depth first, dependencies before users
  let mut todo : List (Name × Bool) := (`LeanNative.Rules.guarded :: ruleTable).map (·, false)
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  while true do
    let (n, done) :: rest := todo | break
    todo := rest
    if done then
      order := order.push n
      continue
    if seen.contains n then continue
    seen := seen.insert n
    let env ← getEnv
    unless mine n do
      -- shared with the program only if both have it from the toolchain
      unless env.contains n && (env.getModuleIdxFor? n).isSome do throwError "{n} is not available under the program's imports"
      continue
    if env.contains n then throwError "the program imports the rules library"
    let some c := lib.find? n | throwError "{n} not found"
    let twin := Compiler.mkUnsafeRecName n
    let deps := c.getUsedConstantsAsSet.toList ++ (match c with | .inductInfo i => i.ctors | _ => []) ++
      (if (Compiler.isUnsafeRecName? n).isSome then [] else if lib.contains twin then [twin] else [])
    todo := deps.map (·, false) ++ (n, true) :: todo
  for o in order do
    let n := publicName o
    if (← getEnv).contains n then continue
    match lib.find? o with
    | some (.defnInfo d) =>
      let d := { d with name := n, type := publicExpr d.type, value := publicExpr d.value, all := [n] }
      addDecl <| if d.safety == .safe then .defnDecl d else .mutualDefnDecl [d]
      setReducibilityStatus n (getReducibilityStatusCore lib o)
      if let some k := Compiler.getInlineAttribute? lib o then
        match Compiler.setInlineAttribute (← getEnv) n k with
        | .ok env => setEnv env
        | .error e => throwError e
      if let some ps := Compiler.specializeAttr.getParam? lib o then
        match Compiler.specializeAttr.setParam (← getEnv) n ps with
        | .ok env => setEnv env
        | .error e => throwError e
    | some (.thmInfo t) => addDecl (.thmDecl { t with name := n, type := publicExpr t.type, value := publicExpr t.value, all := [n] })
    | some (.inductInfo i) =>
      unless i.all == [i.name] do throwError "mutual inductive type in the rules library"
      let ctors := i.ctors.filterMap fun c => (lib.find? c).map fun k => { name := publicName c, type := publicExpr k.type }
      addDecl (.inductDecl i.levelParams i.numParams [{ name := n, type := publicExpr i.type, ctors }] false)
    | some (.ctorInfo _) | some (.recInfo _) => pure ()
    | _ => throwError "unexpected constant {n} in the rules library"
  -- code: everything the right sides reach
  let mut roots : List (Name × Bool) := []
  for r in ruleTable do
    let some (.thmInfo t) := lib.find? r | throwError "{r} not found"
    let rhs ← Meta.MetaM.run' <| forallTelescope t.type fun _ e => do
      let some (_, _, rhs) := e.eq? | throwError "{r} is not an equation"
      return rhs
    roots := rhs.getUsedConstants.toList.map (·, false) ++ roots
  let mut visited : NameSet := {}
  while true do
    let (n, done) :: rest := roots | break
    roots := rest
    if done then
      unless ← Meta.MetaM.run' (do let t := (← getConstInfo (publicName n)).type; isProp t <||> isTypeFormerType t) do compileDecls #[publicName n]
      continue
    if visited.contains n || !mine n then continue
    visited := visited.insert n
    if let some (.defnInfo _) := lib.find? n then
      roots := (codeConsts lib n).map (·, false) ++ (n, true) :: roots

/-! ## The last check, and the new code -/

/-- Send the equations and everything they rest on to the kernel once more, on top of a fresh import of the program's
imports. Nothing the program did to its environment (options, unchecked declarations) can matter here.
`libs` are imported as well, `more` are theorems that are not in the environment yet. The result is what the kernel
accepted. A constant of the program's file whose name also exists in the imports is an error: the two may differ.
`ready` sees the constants before the kernel does. -/
def recheck (thms : Array Name) (libs : Array Import := #[]) (more : Array ConstantInfo := #[])
    (ready : (Name → Option ConstantInfo) → Except String Unit := fun _ => .ok ()) : CoreM Kernel.Environment := do
  let env ← getEnv
  let base ← importModules (env.header.imports ++ libs) {}
  let mut todo := thms.toList
  let mut news : Std.HashMap Name ConstantInfo := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if news.contains n then continue
    if base.contains n then
      if env.contains n && (env.getModuleIdxFor? n).isNone then throwError "{n} is also a name of an imported library"
      continue
    let some c := (more.find? (·.name == n)).or (env.find? n) | throwError "{n} not found"
    if c.isUnsafe || c.isPartial then throwError "{n} is unsafe or partial"
    news := news.insert n c
    todo := c.getUsedConstantsAsSet.toList ++ (match c with | .inductInfo i => i.ctors ++ i.all | _ => []) ++ todo
  ofExcept (ready fun n => news[n]? <|> base.find? n)
  let r ← base.toKernelEnv.replay news
  for n in thms do
    unless (r.find? n).isSome do throwError "{n} was not checked"
  return r

open Compiler.LCNF in
/-- Values of this compiler type may be counted references. -/
def counted (type : Expr) : Bool := type == ImpureType.object || type == ImpureType.tobject

open Compiler.LCNF in
/-- Make the compiled code of `f` a call of `f._fast`. Callers were compiled against the signature of `f`, so that stays:
an argument `f` borrows and `f._fast` consumes gets a new reference, one that `f` consumes and `f._fast` borrows is
released after the call. -/
def redirect (f : Name) : CoreM Unit := do
  let some d := impureExt.getState (← getEnv) |>.find? f | throwError "{f} has no code of its own"
  let some new := impureExt.getState (← getEnv) |>.find? (f ++ `_fast) | throwError "{f}._fast has no code"
  let .code _ := d.value | throwError "{f} has no code of its own"
  if d.params.isEmpty then throwError "{f} is a constant"
  unless d.type == new.type && d.params.map (·.type) == new.params.map (·.type) do
    throwError "{f} and {f}._fast have different types in the compiler"
  let res : LetDecl .impure := {
    fvarId := ← mkFreshFVarId, binderName := `r, type := d.type,
    value := .fap (f ++ `_fast) (d.params.map (.fvar ·.fvarId)) }
  let mut code : Code .impure := .return res.fvarId
  for p in d.params, q in new.params do
    if counted p.type && !p.borrow && q.borrow then
      code := .dec p.fvarId 1 (!(p.type == ImpureType.object)) false none code
  code := .let res code
  for p in d.params, q in new.params do
    if counted p.type && p.borrow && !q.borrow then
      code := .inc p.fvarId 1 (!(p.type == ImpureType.object)) false code
  modifyEnv (impureExt.modifyState · (·.insert f { d with value := .code code }))

open Compiler.LCNF in
/-- Is `p` an argument of this value? -/
def mentions (p : FVarId) (e : LetValue .impure) : Bool :=
  let arg (a : Arg .impure) := match a with | .fvar x => x == p | _ => false
  match e with
  | .lit _ | .erased => false
  | .fap _ args _ | .ctor _ args _ | .pap _ args _ => args.any arg
  | .reuse x _ _ args _ => x == p || args.any arg
  | .oproj _ x _ | .uproj _ x _ | .sproj _ _ x _ | .reset _ x _ | .box _ x _ | .unbox x _ | .isShared x _ => x == p
  | .fvar x args => x == p || args.any arg
  | _ => true

open Compiler.LCNF in
/-- `code` without its releases of the owned parameter `p`, if every path lends `p` to calls that borrow it, then releases
it exactly once and does nothing else with it. `lent g i`: does `g` borrow its argument `i`? -/
partial def withoutRelease (lent : Name → Nat → Bool) (p : FVarId) (code : Code .impure) (released : Bool := false) :
    Option (Code .impure) := do
  let go (c : Code .impure) (r : Bool) := withoutRelease lent p c r
  match code with
  | .let l k =>
    if mentions p l.value then
      let .fap g args _ := l.value | none
      guard (!released)
      for i in [0:args.size] do
        if let some (.fvar x) := args[i]? then guard (x != p || lent g i)
    return .let l (← go k released)
  | .jp d k =>
    -- A join point that uses `p` is not followed.
    guard (withoutRelease lent p d.value true |>.isSome)
    return .jp d (← go k released)
  | .jmp _ args => guard (released && !args.any fun | .fvar x => x == p | _ => false); return code
  | .cases c =>
    guard (c.discr != p)
    let alts ← c.alts.mapM fun a => return a.updateCode (← go a.getCode released)
    return .cases (c.updateAlts alts)
  | .return x => guard (released && x != p); return code
  | .unreach _ => return code
  | .inc x n c q k _ => guard (x != p); return .inc x n c q (← go k released)
  | .dec x n c q o k _ =>
    if x == p then
      guard (!released && n == 1)
      go k true
    else return .dec x n c q o (← go k released)
  | _ => none

open Compiler.LCNF in
/-- Release argument `i` after every call of `g`. -/
partial def releaseAfter (g : Name) (i : Nat) (check : Bool) (code : Code .impure) : Code .impure :=
  let go := releaseAfter g i check
  match code with
  | .let l k =>
    let k := go k
    match l.value with
    | .fap h args _ =>
      match args[i]? with
      | some (.fvar x) => if h == g then .let l (.dec x 1 check false none k) else .let l k
      | _ => .let l k
    | _ => .let l k
  | .jp d k => .jp (d.updateCore d.type d.params (go d.value)) (go k)
  | .cases c => .cases (c.updateAlts (c.alts.map fun a => a.updateCode (go a.getCode)))
  | .oset x j y k _ => .oset x j y (go k)
  | .uset x j y k _ => .uset x j y (go k)
  | .sset x j o y t k _ => .sset x j o y t (go k)
  | .setTag x j k _ => .setTag x j (go k)
  | .inc x n c q k _ => .inc x n c q (go k)
  | .dec x n c q o k _ => .dec x n c q o (go k)
  | .del x k _ => .del x (go k)
  | .jmp .. | .return _ | .unreach _ => code
  | _ => code

open Compiler.LCNF in
/-- The functions a compiled function calls, and those it makes closures of. -/
def callees (d : Decl .impure) : CoreM (List Name × List Name) := do
  let .code c := d.value | return ([], [])
  let r ← (c.forM fun
    | .let l _ => match l.value with
      | .fap g _ _ => modify fun (a, b) => (g :: a, b)
      | .pap g _ _ => modify fun (a, b) => (a, g :: b)
      | _ => pure ()
    | _ => pure () : StateT (List Name × List Name) CoreM Unit).run ([], [])
  return r.2

open Compiler.LCNF in
/-- Stock Lean lets a function borrow an argument it only reads; the caller releases it. The redirected functions were
compiled when they still consumed theirs, so the same step is made up for here: first for them, then for callers that
now only read. A function keeps its signature if it is exported, used in a closure, recursive or `main`. -/
def lend (done : Array Name) : CoreM Unit := do
  let env ← getEnv
  let mut graph : Std.HashMap Name (List Name) := {}
  let mut closures : NameSet := {}
  for (n, d) in (impureExt.getState env).toList do
    let (calls, paps) ← callees d
    graph := graph.insert n (calls ++ paps)
    closures := paps.foldl .insert closures
  let recursive (f : Name) : Bool := Id.run do
    let mut todo := graph.getD f []
    let mut seen : NameSet := {}
    while true do
      let n :: rest := todo | break
      if n == f then return true
      todo := rest
      unless seen.contains n do
        seen := seen.insert n
        todo := graph.getD n [] ++ todo
    return false
  let mut todo := done.toList
  while true do
    let f :: rest := todo | break
    todo := rest
    if f == `main || closures.contains f || isExport env f || isExtern env f || recursive f then continue
    if f matches .str _ "_boxed" then continue
    if (getInitFnNameFor? env f).isSome || isIOUnitInitFn env f || isIOUnitBuiltinInitFn env f then continue
    let some d := impureExt.getState (← getEnv) |>.find? f | continue
    for i in [0:d.params.size] do
      let all := impureExt.getState (← getEnv)
      let some d := all.find? f | continue
      let .code code := d.value | continue
      let some p := d.params[i]? | continue
      if p.borrow || !counted p.type then continue
      let sigs ← (← callees d).1.mapM fun g => return (g, ← getImpureSignature? g)
      let lent (g : Name) (j : Nat) : Bool :=
        let ps := match all.find? g with
          | some d => some d.params
          | none => (sigs.lookup g).join.map fun (s : Signature .impure) => s.params
        match ps.bind (fun (ps : Array (Param .impure)) => ps[j]?) with
        | some q => q.borrow
        | none => false
      let some code := withoutRelease lent p.fvarId code | continue
      let d' := { d with params := d.params.modify i ({ · with borrow := true }), value := .code code }
      let mut new := all.insert f d'
      for (n, c) in all.toList do
        unless (graph.getD n []).contains f do continue
        let .code body := c.value | continue
        new := new.insert n { c with value := .code (releaseAfter f i (!(p.type == ImpureType.object)) body) }
        todo := todo ++ [n]
      modifyEnv (impureExt.modifyState · fun _ => new)
      modifyEnv (impureSigExt.addEntry · d'.toSignature)
      say s!"{f}: borrows argument {i + 1}"

open Compiler.LCNF in
/-- Remove library code that nothing calls. -/
def dropUnused (stock : Environment) : CoreM Unit := do
  let all := impureExt.getState (← getEnv)
  let mut todo := (impureExt.getState stock).toList.map (·.1)
  let mut keep : NameSet := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if keep.contains n then continue
    let some d := all.find? n | continue
    keep := keep.insert n
    let .code c := d.value | continue
    let used ← (c.forM fun
      | .let l _ => match l.value with
        | .fap g _ _ | .pap g _ _ => modify (g :: ·)
        | _ => pure ()
      | _ => pure () : StateT (List Name) CoreM Unit).run []
    todo := used.2.flatMap (fun g => [g, g ++ `_boxed]) ++ todo
  modifyEnv (impureExt.modifyState · fun s => s.foldl (init := s) fun s n _ => if keep.contains n then s else s.erase n)

/-- Compiled functions the engine added or changed in the last run. The driver leaves their code generation to stock Lean:
in LNIR every array access is a call into the runtime module, and clang vectorises none of the loops. -/
initialize engineCode : IO.Ref NameSet ← IO.mkRef {}

/-- Apply the rules to a finished program. On any failure the result is `env`. -/
def run (env : Environment) (fileName : String) (fileMap : FileMap) (sysroot : System.FilePath) : IO Environment := do
  if env.header.isModule then
    say "not used for files with a `module` header"
    return env
  if env.constants.map₂.toList.any (·.2.type.isConstOf ``Compiler.LCNF.PassInstaller) then
    say "not used for programs that change the compiler"
    return env
  let t0 ← IO.monoMsNow
  let ctx : Core.Context := { fileName, fileMap, options := {}, maxHeartbeats := 400000000 }
  let act : CoreM Unit := do
    let p ← Program.ofEnv env sysroot
    let lib ← importModules #[{ module := rulesModule }] {}
    withOptions (debug.skipKernelTC.set · true) (bringLibrary lib)
    let t1 ← IO.monoMsNow
    let names := (env.constants.map₂.foldl (init := #[]) fun acc n _ => acc.push n).qsort Name.lt
    let done ← names.filterM (processDecl p)
    if done.isEmpty then
      setEnv env
      return
    let t2 ← IO.monoMsNow
    discard <| recheck (done.map (· ++ `_eq_fast))
    let t3 ← IO.monoMsNow
    for f in done do
      try redirect f; say s!"{f}: replaced by {f}._fast"
      catch e => say s!"{f}: not replaced, {← e.toMessageData.toString}"
    dropUnused env
    lend done
    let stock := Compiler.LCNF.impureExt.getState env
    engineCode.set <| (Compiler.LCNF.impureExt.getState (← getEnv)).foldl (init := NameSet.ofArray done) fun s n _ =>
      if stock.contains n then s else s.insert n
    say s!"library {t1 - t0} ms, definitions {t2 - t1} ms, second kernel check {t3 - t2} ms"
  try
    let ((), s) ← act.toIO ctx { env }
    return s.env
  catch e =>
    say s!"original program kept, {e}"
    return env

end LeanNative.Driver.RuleEngine
