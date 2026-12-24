import LeanNative.Driver.TreeReuse
import LeanNative.Driver.CompilerPasses
import Lean
import LeanNative.Rewrite.Rules
import LeanNative.Driver.FilterKernel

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
   A rule that may use a proof stored in the program's data also needs a program without `sorry` or axioms (`distrust`).
4. `f` is kept as it is if compiled code reachable from it need not be the code of its definition (`checkCone`).
5. The kernel checks `f = f._fast` again, with everything below it, on top of a fresh import of the program's own imports
   (`recheck`).
6. The compiled code of `f` becomes a call of `f._fast` (`redirect`). All other code stays what stock Lean generated,
   except that arguments which are now only read are borrowed, as stock Lean does (`lend`).

If anything fails, or the program itself uses the C name of a generated function (`checkNames`), the finished
environment is used unchanged.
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
  `LeanNative.Rules.Stages.rule,
  `LeanNative.Rules.Matmul.rule,
  `LeanNative.Rules.Crc.rule
]

/-- Rules whose fast side runs the naive form whenever that could panic, so that both print the same. They may be used in
functions that read with `a[i]!`; see `Program.exact`. -/
def exactRules : List Name := [`LeanNative.Rules.Matmul.rule]

/-- Rules whose fast side interleaves independent searches. clang must not turn their loads into gathers; see
`engineCode`. -/
def scalarRules : List Name := [`LeanNative.Rules.Search.rule]

/-- Fast sides that also exist for a packed array: `reader … a = reader' … (pack a)`. The first that fits is used. -/
def packReaders : List Name := [`LeanNative.Rules.Packed.sum_pack, `LeanNative.Rules.Packed.fused_pack, `LeanNative.Rules.Matmul.rule_pack]

/-- `a.filter p = filter p (pack a)`. Used only where a proved kernel then takes the place of the right side, see
`filterCall?`. -/
def filterReader : Name := `LeanNative.Rules.Packed.filter_pack

/-- What `pack` of an array under construction is equal to. -/
def packBuilders : List Name := [
  `LeanNative.Rules.Packed.pack_fold,
  `LeanNative.Rules.Packed.pack_fold_empty,
  `LeanNative.Rules.Packed.pack_empty,
  `LeanNative.Rules.Packed.pack_push,
  `LeanNative.Rules.Packed.pack_ite
]

/-- The class of element types that can be packed, and its instances. -/
def wordClass : Name := `LeanNative.Rules.Packed.Word
def wordInstances : List Name := [`LeanNative.Rules.Packed.wordUInt32, `LeanNative.Rules.Packed.wordInt32]

/-- All classes and instances of the library; the compiler specialises code only for registered ones. -/
def libraryClasses : List Name := [wordClass, `LeanNative.Rules.Matmul.Src]
def libraryInstances : List Name := wordInstances ++ [`LeanNative.Rules.Matmul.srcArray, `LeanNative.Rules.Matmul.srcPacked]

def libraryRoots : List Name := ruleTable ++ packReaders ++ [filterReader] ++ packBuilders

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
  /-- `distrust`, once a rule has asked for it: the reason, or the declarations looked at -/
  trust : IO.Ref (Option (Except String (Array Name)))
  /-- functions whose only noise is `a[i]!` inside terms that `exactRules` replaced: the fast form prints the same -/
  exact : IO.Ref NameSet
  /-- functions of the program that another part of the driver replaces: they keep the code and the signature stock Lean
  gave them, and no second version of them is made -/
  taken : NameSet := {}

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
  let p : Program := { env, toolchain := (← IO.FS.realPath (sysroot / "lib" / "lean")).toString, replaced := {}, trust := ← IO.mkRef none, exact := ← IO.mkRef {} }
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
  let exact ← p.exact.get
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
        if let some d := used.find? fun d => isNoisy d && !silent.contains d && !(d == ``getElem! && exact.contains n) then return some s!"{n} uses {d}, which writes to the error stream"
      todo := used ++ todo
    | some (.opaqueInfo c) => todo := c.value.getUsedConstants.toList ++ todo
    | _ => pure ()
  return none

/-! ## Facts stored in data

A function may be handed data with a proof inside, as `x.sorted`. The equation `f = f._fast` is true for all such data, but
if the program made the proof with `sorry` or an axiom of its own, the data need not be as the proof says, and `f` and
`f._fast` may compute different things. So a rule that may use a stored fact is applied only if everything the compiled
program reaches rests on the three standard axioms. -/

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Types whose values cannot bring a proof along. Those named here consist of machine words or numbers at run time. -/
def plainTypes : List Name := [``Nat, ``Int, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32,
  ``Int64, ``ISize, ``Float, ``Float32, ``ByteArray, ``FloatArray]

/-- `true` only if no value of type `t` contains a proof, at any depth. Unknown types count as if they did. -/
partial def isPlain (t : Expr) (seen : List Expr := []) : MetaM Bool := do
  if seen.length > 30 then return false
  if ← isProp t then return false
  let t ← whnf t
  if seen.contains t then return true
  match t with
  | .sort _ => return true
  | .forallE n d b _ => return (← isPlain d seen) && (← withLocalDeclD n d fun x => isPlain (b.instantiate1 x) seen)
  | _ =>
    let .const c us := t.getAppFn | return false
    if plainTypes.contains c then return true
    let some (.inductInfo i) := (← getEnv).find? c | return false
    if i.numIndices != 0 || i.ctors.isEmpty then return false
    for k in i.ctors do
      let ty ← instantiateForall ((← getConstInfoCtor k).instantiateTypeLevelParams us) (t.getAppArgs.extract 0 i.numParams)
      let ok ← forallTelescope ty fun xs _ => xs.allM fun x => do isPlain (← inferType x) (t :: seen)
      unless ok do return false
    return true

/-- Something in `es` that may bring a proof along: a variable, or a type the rule was instantiated with. -/
partial def factSource? (es : Array Expr) : MetaM (Option String) := do
  let mut todo := es.toList
  let mut seen : FVarIdSet := {}
  while true do
    let e :: rest := todo | break
    todo := rest
    for x in (collectFVars {} (← instantiateMVars e)).fvarIds do
      if seen.contains x then continue
      seen := seen.insert x
      let d ← x.getDecl
      if let some v := d.value? then todo := v :: todo
      else unless ← isPlain d.type do return some s!"`{d.userName.eraseMacroScopes}`"
  return none

/-- Why a proof stored in the program's data may be false. Everything reachable from `main` and all other compiled
definitions is looked at, also through `implemented_by`. Code that is not the code of its definition can produce such data
without any axiom, so it counts as well. -/
def distrust (p : Program) : CoreM (Option String) := do
  if let some r := ← p.trust.get then return match r with | .error why => some why | .ok _ => none
  let env := p.env
  let cache ← IO.mkRef {}
  let compiled := env.constants.map₂.toList.filterMap fun (n, c) => match c with
    | .defnInfo _ | .opaqueInfo _ => if isNoncomputable env n then none else some n
    | _ => none
  let mut seen : NameSet := {}
  let mut own : Array Name := #[]
  let mut why : Option String := none
  for root in `main :: ((compiled.filter (· != `main)).toArray.qsort Name.lt).toList do
    let mut todo := [root]
    while why.isNone do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | continue
      let toolchain ← match env.getModuleIdxFor? n with
        | some i => ofToolchain p cache i
        | none => pure false
      if let .axiomInfo _ := c then
        unless allowedAxioms.contains n do why := some s!"{root} rests on the axiom {n}"
      unless toolchain do
        if (env.getModuleIdxFor? n).isSome then why := some s!"{root} reaches {n} of an imported module outside the toolchain"
        else if (Compiler.getImplementedBy? env n).isSome && !env.contains (Compiler.mkUnsafeRecName n) then
          why := some s!"{root} reaches {n}, which is implemented_by another function"
        else if isExtern env n then why := some s!"{root} reaches {n}, which is extern"
        else if c.isUnsafe && (Compiler.isUnsafeRecName? n).isNone then why := some s!"{root} reaches {n}, which is unsafe"
        else if p.replaced.contains n then why := some s!"{root} reaches {n}, which may have been replaced by a csimp lemma"
        unless c.isUnsafe || c.isPartial do own := own.push n
      todo := c.getUsedConstantsAsSet.toList ++ (match c with | .inductInfo i => i.ctors | _ => []) ++ todo
    if why.isSome then break
  p.trust.set (some (match why with | some w => .error w | none => .ok own))
  return why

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

def tryRule (p : Program) (rule : Name) (e : Expr) : MetaM Outcome := withNewMCtxDepth do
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
  if let some x ← source? ms e proof then
    if let some why ← distrust p then return .refused s!"it may use a fact stored in {x}, and {why}"
  return .hit { rule, guard?, fast, proof }
where
  /-- Where a fact used by the proof can come from, other than the program text itself. -/
  source? (ms : Array Expr) (e proof : Expr) : MetaM (Option String) := do
    if let some x ← factSource? #[e, proof] then return some x
    for m in ms do
      let ty ← instantiateMVars (← inferType m)
      let v ← instantiateMVars m
      if (← whnf ty).isSort then
        unless ← isPlain v do return some s!"values of type {← ppExpr v}"
      else if ← isProp ty then
        -- the variables of a side condition
        let bad? ← forallTelescope ty fun xs _ => xs.findSomeM? fun x => do
          let t ← inferType x
          if (← isProp t) || (← isPlain t) then return none
          return some s!"values of type {← ppExpr t}"
        if bad?.isSome then return bad?
    return none

/-! ## One definition -/

structure Search where
  hits : Array Hit := #[]
  refusals : Array String := #[]
  matchNs : Nat := 0

/-- The name the report gives to the rule whose theorem is generated, see `TreeFusion`. -/
def treeRule : Name := `LeanNative.Driver.TreeFusion

/-- `LEAN_NATIVE_E8` selects the parts of the tree experiment: `a` fusion, `b` reuse in place, `ab` both (default), `none`. -/
def e8 (part : String) : BaseIO Bool := do
  match ← IO.getEnv "LEAN_NATIVE_E8" with
  | none | some "" | some "ab" => return true
  | some v => return v == part

/-- Look for rule instances in `body` from the outside in and return `(new body, proof of body = new body)`.
Guards stay with the term they belong to: `if guard then fast else term`. -/
def rewriteBody (p : Program) (f : Name) (body : Expr) (st : IO.Ref Search) : MetaM (Option (Expr × Expr)) := do
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars || !e.isApp then return .continue
    if ← e8 "a" then
      let env ← getEnv
      -- not the reduction settings of the simplifier
      match ← (withNewMCtxDepth (withConfig (fun _ => {}) (TreeFusion.fuse? f e)) : MetaM _) with
      | none => pure ()
      | some (.error why) =>
        setEnv env
        st.modify fun s => { s with refusals := s.refusals.push s!"fusion of structural maps: {why}" }
      | some (.ok h) =>
        st.modify fun s => { s with hits := s.hits.push { rule := treeRule, guard? := none, fast := h.fast, proof := h.proof } }
        return .done { expr := h.fast, proof? := some h.proof }
    for r in ruleTable do
      unless (← getEnv).contains r do continue
      match ← (tryRule p r e : MetaM Outcome) with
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
partial def rewriteSteps (p : Program) (f : Name) (body : Expr) (st : IO.Ref Search) : MetaM (Option (Expr × Expr)) := do
  match body with
  | .mdata _ b => rewriteSteps p f b st
  | .letE n t v b _ =>
    let v' ← rewriteBody p f v st
    withLetDecl n t v fun x => do
      let b := b.instantiate1 x
      match v', ← rewriteSteps p f b st with
      | none, none => return none
      | none, some (new, pf) => return some (← mkLetFVars #[x] new (usedLetOnly := false), ← mkLetFVars #[x] pf (usedLetOnly := false))
      | some _, _ => rewriteBody p f (← mkLetFVars #[x] b (usedLetOnly := false)) st
  | _ => rewriteBody p f body st

def say (s : String) : IO Unit := IO.eprintln s!"[lean-native] rules: {s}"

/-- Try to define `f._fast` and to prove `f = f._fast`; the rules used, if that works. All changes to the environment are undone if anything fails. -/
def processDecl (p : Program) (f : Name) : CoreM (Option (Array Name)) := do
  if p.taken.contains f then return none
  let env0 ← getEnv
  let some (.defnInfo info) := env0.find? f | return none
  if info.safety != .safe || f.isInternalDetail || isNoncomputable env0 f then return none
  if ← Meta.MetaM.run' (isProp info.type <||> isTypeFormerType info.type) then return none
  if info.value.getUsedConstants.contains f then return none
  let st ← IO.mkRef ({} : Search)
  let t0 ← IO.monoNanosNow
  let ok ← try
    Meta.MetaM.run' <| lambdaTelescope info.value fun xs body => do
      let some (new, pf) ← rewriteSteps p f body st | return false
      let hits := (← st.get).hits
      let us := info.levelParams.map mkLevelParam
      let fast := f ++ `_fast
      let value ← instantiateMVars (← mkLambdaFVars xs new)
      -- all of `a[i]!` has to be gone from `f` itself; what is left, also in the parameters of the rules, must be quiet
      if hits.all (exactRules.contains ·.rule) && !value.getUsedConstants.any isNoisy then p.exact.modify (·.insert f)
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
  unless ok do
    setEnv env0
    p.exact.modify (·.erase f)
    return none
  return some ((← st.get).hits.map (·.rule))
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
  let mut todo : List (Name × Bool) := (`LeanNative.Rules.guarded :: libraryRoots ++ TreeFusion.lemmas ++ wordInstances).map (·, false)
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
      if let some i := lib.getProjectionFnInfo? o then
        modifyEnv (addProjectionFnInfo · n i.ctorName i.numParams i.i i.fromClass)
      if libraryInstances.contains o then Meta.MetaM.run' <| Meta.addInstance n .global 1000
    | some (.thmInfo t) => addDecl (.thmDecl { t with name := n, type := publicExpr t.type, value := publicExpr t.value, all := [n] })
    | some (.inductInfo i) =>
      unless i.all == [i.name] do throwError "mutual inductive type in the rules library"
      let ctors := i.ctors.filterMap fun c => (lib.find? c).map fun k => { name := publicName c, type := publicExpr k.type }
      addDecl (.inductDecl i.levelParams i.numParams [{ name := n, type := publicExpr i.type, ctors }] false)
      unless ← Meta.MetaM.run' (Meta.isPropFormerType i.type) do compileDecls #[n]
      if libraryClasses.contains o then
        match addClass (← getEnv) n with
        | .ok env => setEnv env
        | .error e => throwError e
    | some (.ctorInfo _) | some (.recInfo _) => pure ()
    | _ => throwError "unexpected constant {n} in the rules library"
  -- code: everything the right sides reach
  let mut roots : List (Name × Bool) := wordInstances.map (·, false)
  for r in libraryRoots do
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

/-! ## Packed arrays

An array the program builds itself and hands to a reader with a packed version is built packed. Let `F x` use its array
`x` only through such readers. Then `F x = F._packed (pack x)`, and so on up to the function that calls `F` with an array
under construction, `F (setup n)`. There `pack (setup n)` is `setup._stored n`, which builds the packed array directly.
A function is changed only if every `pack` goes away like that: nothing is converted at run time. -/

/-- `f xs = new ys`, where `ys` has `pack x` at `positions`. -/
structure Reader where
  arity : Nat
  positions : Array Nat
  new : Name
  thm : Name

/-- `pack (h xs) = new xs`. -/
structure Builder where
  arity : Nat
  new : Name
  thm : Name

structure Packing where
  program : Program
  /-- functions that already have a fast form -/
  done : Array Name
  readers : IO.Ref (NameMap (Option Reader))
  builders : IO.Ref (NameMap (Option Builder))
  /-- may filters be taken? -/
  useFilters : Bool := false
  /-- the tests of the filters taken so far; number `i` is the function `FilterKernel.nameOf i` -/
  filters : IO.Ref (Array LeanNative.Loop.Compact.Pred)

def packFn : Name := `LeanNative.Rules.Packed.pack

/-- `S._pack`, for a structure `S` of the program with arrays of words among its fields. -/
def isRecordPack (n : Name) : Bool := n matches .str _ "_pack"

/-- `pack t`, if `t` is an array of words. -/
def mkPackArray? (t : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType t)
  unless ty.isAppOfArity ``Array 1 do return none
  let α := ty.appArg!
  unless (← getLevel α) == .succ .zero do return none
  let some i ← synthInstance? (mkApp (mkConst wordClass) α) | return none
  return some (mkApp3 (mkConst packFn) α i t)

/-- The structure `S`, if `t` has such a type: no parameters, and fields of simple types which do not depend on each other. -/
def record? (t : Expr) : MetaM (Option (Name × ConstructorVal)) := do
  let .const s [] ← whnfR (← inferType t) | return none
  let env ← getEnv
  unless isStructure env s && !isClass env s && (env.getModuleIdxFor? s).isNone do return none
  let some (.inductInfo i) := env.find? s | return none
  unless i.type == .sort (.succ .zero) && i.numParams == 0 && i.numIndices == 0 && !i.isRec do return none
  let [c] := i.ctors | return none
  let some (.ctorInfo c) := env.find? c | return none
  let mut ty := c.type
  while true do
    let .forallE _ d b _ := ty | break
    if b.hasLooseBVars || !(← inferType d) == .sort (.succ .zero) then return none
    ty := b
  return some (s, c)

/-- The tuple of `fields`, arrays replaced by `f array`; `none` if there is no array of words. -/
def recordTuple? (fields : Array Expr) (f : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let mut parts := #[]
  let mut found := false
  for x in fields do
    if (← mkPackArray? x).isSome then
      let some y ← f x | return none
      parts := parts.push y
      found := true
    else parts := parts.push x
  unless found do return none
  let mut r := parts.back!
  for x in parts.pop.reverse do r ← mkAppM ``Prod.mk #[x, r]
  return some r

/-- `pack t` for an array of words, `S._pack t` for a structure that holds some. -/
def mkPack? (t : Expr) : MetaM (Option Expr) := do
  if let some p ← mkPackArray? t then return some p
  let some (s, c) ← record? t | return none
  let n := s ++ `_pack
  unless (← getEnv).contains n do
    let some value ← withLocalDeclD `x (mkConst s) fun x => do
        let fields := (Array.range c.numFields).map fun i => Expr.proj s i x
        let some r ← recordTuple? fields mkPackArray? | return none
        return some (← mkLambdaFVars #[x] r)
      | return none
    addDecl <| .defnDecl { name := n, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
  return some (mkApp (mkConst n) t)

def isPack? (e : Expr) : Option Expr :=
  if e.isAppOfArity packFn 3 then some e.appArg!
  else match e with
    | .app (.const n []) t => if isRecordPack n then some t else none
    | _ => none

/-- `(x, i)` for field `i` of the variable `x`. -/
def fieldOf? (env : Environment) (t : Expr) : Option (Expr × Nat) := do
  match t with
  | .proj _ i x => guard x.isFVar; return (x, i)
  | .app (.const n _) x =>
    guard x.isFVar
    let info ← env.getProjectionFnInfo? n
    guard (info.numParams == 0 && !info.fromClass)
    return (x, info.i)
  | _ => none

/-- Field `i` of the tuple `y` of `n` fields. -/
def tupleField (y : Expr) (i n : Nat) : Expr := Id.run do
  let mut e := y
  for _ in [0:i] do e := .proj ``Prod 1 e
  return if i + 1 < n then .proj ``Prod 0 e else e

/-- Visit `e` with `pre`; the proof is assembled by the simplifier. -/
def visitWith (pre : Expr → MetaM (Option Simp.Step)) (e : Expr) : MetaM (Expr × Expr) := do
  let config : Simp.Config := {
    zeta := false, zetaUnused := false, zetaHave := false, beta := false, eta := false, proj := false, iota := false
    dsimp := false, implicitDefEqProofs := false, letToHave := false }
  let ctx ← Simp.mkContext config
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars then return .continue
    return (← (pre e : MetaM _)).getD .continue
  let (r, _) ← Simp.main e ctx (methods := { pre, post := (fun _ => return .continue), discharge? := (fun _ => return none) })
  return (r.expr, ← r.getProof)

/-- Definitions of the program that can get a second version. -/
def Packing.definition? (s : Packing) (f : Name) : CoreM (Option DefinitionVal) := do
  let env := s.program.env
  if s.program.taken.contains f then return none
  if (env.getModuleIdxFor? f).isSome || f.isInternalDetail then return none
  let some (.defnInfo info) := env.find? f | return none
  if info.safety != .safe || isNoncomputable env f || isRecursive env f || info.value.getUsedConstants.contains f then return none
  if ← Meta.MetaM.run' (isProp info.type <||> isTypeFormerType info.type) then return none
  return some info

/-- Add a definition with the compiler attributes of the program's `like`. -/
def addVersion (like : Name) (name : Name) (levels : List Name) (type value : Expr) : MetaM Unit := do
  let old ← getEnv
  addDecl <| .defnDecl { name, levelParams := levels, type, value, hints := .abbrev, safety := .safe }
  if let some k := Compiler.getInlineAttribute? old like then
    match Compiler.setInlineAttribute (← getEnv) name k with
    | .ok env => setEnv env
    | .error e => throwError e
  if let some ps := Compiler.specializeAttr.getParam? old like then
    match Compiler.specializeAttr.setParam (← getEnv) name ps with
    | .ok env => setEnv env
    | .error e => throwError e
  compileDecls #[name]

def addThm (name : Name) (levels : List Name) (type value : Expr) : MetaM Unit := do
  addDecl <| .thmDecl { name, levelParams := levels, type, value := ← instantiateMVars value }

/-- Undo everything if `x` fails. -/
def attempt {β : Type} (f : Name) (x : MetaM (Option β)) : MetaM (Option β) := do
  let env ← getEnv
  let r ← try x catch e =>
    say s!"{f}: no version for packed arrays, {← e.toMessageData.toString}"
    pure none
  if r.isNone then setEnv env
  return r

/-- `pack x` becomes `y`; if `x` is a structure, `pack x.field` and other fields become components of `y`. -/
def replacePacked (xs ys : Array Expr) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let sizes ← xs.mapM fun x => return (← record? x).map (·.2.numFields)
  let component (t : Expr) (packed : Bool) : MetaM (Option Expr) := do
    let some (x, i) := fieldOf? env t | return none
    let some k := xs.idxOf? x | return none
    let some n := sizes[k]?.join | return none
    if !packed && (← mkPackArray? t).isSome then return none
    return some (tupleField ys[k]! i n)
  Meta.transform e (pre := fun e => do
    if let some t := isPack? e then
      if let some i := xs.idxOf? t then return .done ys[i]!
      if let some r ← component t true then return .done r
    else if let some r ← component e false then return .done r
    return .continue)

/-- The value to start from: that of `f._fast` if a rule applied. -/
def startValue (s : Packing) (f : Name) (info : DefinitionVal) : MetaM Expr := do
  if s.done.contains f then return (← getConstInfoDefn (f ++ `_fast)).value else return info.value

/-- From `value xs = new` to `f xs = new`. -/
def startProof (s : Packing) (f : Name) (us : List Level) (xs : Array Expr) (pf : Expr) : MetaM Expr := do
  unless s.done.contains f do return pf
  let mut h := mkConst (f ++ `_eq_fast) us
  for x in xs do h ← mkCongrFun h x
  mkEqTrans h pf

/-- A version made on the way to something that failed is gone with it, and is made again when needed. -/
def stillThere (thm : Option Name) : MetaM Bool := do
  let env ← getEnv
  return thm.all env.contains

/-- `filter p (pack a)`, the fast side of `filterReader`, as `f (pack a)` with a function `f := fun b => filter p b` of its
own. Only for a test that `FilterKernel` knows: the driver replaces the code of `f` by a kernel. By definition both are the
same. -/
def filterCall? (s : Packing) (e : Expr) : MetaM (Option Expr) := do
  let .app g a := e | return none
  let some p ← FilterKernel.pred? g.appArg! | return none
  let i ← match (← s.filters.get).findIdx? (· == p) with
    | some i => pure i
    | none => s.filters.modifyGet fun ps => (ps.size, ps.push p)
  let f := FilterKernel.nameOf i
  unless (← getEnv).contains f do
    let ty := mkConst ``ByteArray
    let value := Expr.lam `b ty (mkApp g (.bvar 0)) .default
    addDecl <| .defnDecl { name := f, levelParams := [], type := ← inferType g, value, hints := .abbrev, safety := .safe }
    match Compiler.setInlineAttribute (← getEnv) f .noinline with
    | .ok env => setEnv env
    | .error e => throwError e
    compileDecls #[f]
  return some (mkApp (mkConst f) a)

mutual

/-- `(t', pack t = t')` with no call of `pack` in `t'` other than `pack x` for `x` in `keep`. -/
partial def packArg (s : Packing) (keep : Array FVarId) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let t ← instantiateMVars t
  if t.isHeadBetaTarget then return ← packArg s keep t.headBeta
  match t with
  | .mdata _ t => packArg s keep t
  | .fvar x =>
    unless keep.contains x do return none
    let some p ← mkPack? t | return none
    return some (p, ← mkEqRefl p)
  | .letE n ty v b _ =>
    withLetDecl n ty v fun x => do
      let some (b, pf) ← packArg s keep (b.instantiate1 x) | return none
      return some (← mkLetFVars #[x] b (usedLetOnly := false), ← mkLetFVars #[x] pf (usedLetOnly := false))
  | _ =>
    let some p ← mkPack? t | return none
    if let some (.fvar x, _) := fieldOf? (← getEnv) t then
      if keep.contains x then return some (p, ← mkEqRefl p)
    if let some (_, c) ← record? t then
      if t.getAppFn.isConstOf c.name && t.getAppNumArgs == c.numFields then
        -- by definition the tuple of the fields
        let some r ← recordTuple? t.getAppArgs mkPackArray? | return none
        let some (new, pf) ← packAll s keep r | return none
        return some (new, ← mkExpectedTypeHint pf (← mkEq p new))
    for r in packBuilders do
      let .hit h ← tryRule s.program r p | continue
      if h.guard?.isSome then continue
      let some (fast, pf) ← packAll s keep h.fast | continue
      return some (fast, ← mkEqTrans h.proof pf)
    let .const f us := t.getAppFn | return none
    let some b ← builderOf s f | return none
    unless b.arity == t.getAppNumArgs do return none
    return some (mkAppN (mkConst b.new us) t.getAppArgs, mkAppN (mkConst b.thm us) t.getAppArgs)

/-- Treat every `pack t` in `e`. -/
partial def packAll (s : Packing) (keep : Array FVarId) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let bad ← IO.mkRef false
  let (new, pf) ← visitWith (e := e) fun e => do
    let some t := isPack? e | return none
    match ← packArg s keep t with
    | some (expr, pf) => return some (.done { expr, proof? := some pf })
    | none => bad.set true; return some (.done { expr := e })
  if ← bad.get then return none
  return some (new, pf)

partial def builderOf (s : Packing) (f : Name) : MetaM (Option Builder) := do
  if let some b := (← s.builders.get).find? f then
    if ← stillThere (b.map (·.thm)) then return b
  s.builders.modify (·.insert f none)
  let some info ← s.definition? f | return none
  let r ← attempt f <| lambdaTelescope info.value fun xs body => do
    let some (new, pf) ← packArg s #[] body | return none
    let us := info.levelParams.map mkLevelParam
    let b : Builder := { arity := xs.size, new := f ++ `_stored, thm := f ++ `_stored_eq }
    addVersion f b.new info.levelParams (← mkForallFVars xs (← inferType new)) (← mkLambdaFVars xs new)
    let some lhs ← mkPack? (mkAppN (mkConst f us) xs) | return none
    let type ← mkForallFVars xs (← mkEq lhs (mkAppN (mkConst b.new us) xs))
    addThm b.thm info.levelParams type (← mkLambdaFVars xs pf)
    return some b
  s.builders.modify (·.insert f r)
  return r

/-- Use packed readers in `e` wherever their arrays are under construction or in `keep`. `none` if there are none. -/
partial def packReads (s : Packing) (keep : Array FVarId) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let hit ← IO.mkRef false
  let (new, pf) ← visitWith (e := e) fun e => do
    if let .letE n ty v b _ := e then
      unless (← mkPack? v).isSome do return none
      let some (v', pfv) ← packArg s keep v | return none
      let r ← attempt n <| withLocalDeclD n ty fun x => do
        let some (b, pfb) ← packReads s (keep.push x.fvarId!) (b.instantiate1 x) | return none
        let some px ← mkPack? x | return none
        let tyy ← inferType px
        withLocalDeclD n tyy fun y => do
          let b ← replacePacked #[x] #[y] b
          if b.containsFVar x.fvarId! then return none
          let f ← mkLambdaFVars #[y] b
          let some pv ← mkPack? v | return none
          let pfb ← mkExpectedTypeHint ((← mkLambdaFVars #[x] pfb).beta #[v]) (← mkEq (mkApp (← mkLambdaFVars #[x] (e.letBody!.instantiate1 x)) v) (mkApp f pv))
          let pf ← mkEqTrans pfb (← mkCongrArg f pfv)
          return some (Expr.letE n tyy v' f.bindingBody! false, pf)
      let some (expr, pf) := r | return none
      hit.set true
      return some (.done { expr, proof? := some pf })
    unless e.isApp do return none
    if (isPack? e).isSome then return some (.done { expr := e })
    let .const f us := e.getAppFn | return none
    for r in packReaders do
      let .hit h ← tryRule s.program r e | continue
      if h.guard?.isSome then continue
      let some (expr, pf) ← packAll s keep h.fast | continue
      say s!"packed arrays are read by {r}"
      hit.set true
      return some (.visit { expr, proof? := some (← mkEqTrans h.proof pf) })
    if s.useFilters then
      if let .hit h ← tryRule s.program filterReader e then
        let env ← getEnv
        if let some call ← filterCall? s h.fast then
          if let some (expr, pf) ← packAll s keep call then
            hit.set true
            let proof ← mkExpectedTypeHint h.proof (← mkEq e call)
            return some (.done { expr, proof? := some (← mkEqTrans proof pf) })
        setEnv env
    let some g ← readerOf s f | return none
    let args := e.getAppArgs
    unless g.arity == args.size do return none
    let mut new := args
    for i in g.positions do
      let some p ← mkPack? args[i]! | return none
      new := new.set! i p
    let some (expr, pf) ← packAll s keep (mkAppN (mkConst g.new us) new) | return none
    hit.set true
    return some (.visit { expr, proof? := some (← mkEqTrans (mkAppN (mkConst g.thm us) args) pf) })
  unless ← hit.get do return none
  return some (new, pf)

/-- The version of `f` that takes packed arrays. -/
partial def readerOf (s : Packing) (f : Name) : MetaM (Option Reader) := do
  if let some r := (← s.readers.get).find? f then
    if ← stillThere (r.map (·.thm)) then return r
  s.readers.modify (·.insert f none)
  let some info ← s.definition? f | return none
  let us := info.levelParams.map mkLevelParam
  let r ← attempt f <| lambdaTelescope info.value fun xs _ => do
    let body := (← startValue s f info).beta xs
    let mut keep ← xs.filterM fun x => return (← mkPack? x).isSome
    -- no other argument may speak about the array
    for x in xs do
      let ty ← inferType x
      keep := keep.filter fun y => !ty.containsFVar y.fvarId!
    let _ : Inhabited (Array Expr ⊕ Reader) := ⟨.inl #[]⟩
    while !keep.isEmpty do
      let some (new, pf) ← packReads s (keep.map (·.fvarId!)) body | return none
      let r : Array Expr ⊕ Reader ← withLocalDeclsD (← keep.mapM fun x => return (← x.fvarId!.getUserName, fun _ => do
          let some p ← mkPack? x | throwError "cannot be packed"
          inferType p)) fun ys => do
        let new ← replacePacked keep ys new
        let bad := keep.filter fun x => new.containsFVar x.fvarId!
        unless bad.isEmpty do return Sum.inl (keep.filter (!bad.contains ·))
        let mut used := #[]
        for x in keep, y in ys do
          if new.containsFVar y.fvarId! then used := used.push x
        if used.size < keep.size then return .inl used
        let mut params := xs
        let mut args := xs
        let mut positions := #[]
        for x in keep, y in ys do
          let some i := xs.idxOf? x | throwError "not a parameter"
          let some p ← mkPack? x | throwError "not an array of words"
          params := params.set! i y
          args := args.set! i p
          positions := positions.push i
        let g : Reader := { arity := xs.size, positions, new := f ++ `_packed, thm := f ++ `_packed_eq }
        addVersion f g.new info.levelParams (← mkForallFVars params (← inferType new)) (← mkLambdaFVars params new)
        let type ← mkForallFVars xs (← mkEq (mkAppN (mkConst f us) xs) (mkAppN (mkConst g.new us) args))
        addThm g.thm info.levelParams type (← mkLambdaFVars xs (← startProof s f us xs pf))
        return .inr g
      match r with
      | .inl k => keep := k
      | .inr g => return some g
    return none
  s.readers.modify (·.insert f r)
  return r

end

/-- Give `f` a version that builds an array packed: `f = f._direct`. -/
def packDecl (s : Packing) (f : Name) : CoreM Bool := do
  let env0 ← getEnv
  let some info ← s.definition? f | return false
  let us := info.levelParams.map mkLevelParam
  let ok ← try
    Meta.MetaM.run' <| lambdaTelescope info.value fun xs _ => do
      let some (new, pf) ← packReads s #[] ((← startValue s f info).beta xs) | return false
      let value ← instantiateMVars (← mkLambdaFVars xs new)
      if let some why ← checkCone s.program [mkConst f us, value] then
        say s!"{f}: arrays not packed, {why}"
        return false
      -- no conversion at run time
      let mut todo := value.getUsedConstants.toList
      let mut seen : NameSet := {}
      while true do
        let n :: rest := todo | break
        todo := rest
        if seen.contains n || s.program.env.contains n then continue
        seen := seen.insert n
        if n == packFn || isRecordPack n then throwError "an array would be converted"
        if let some (.defnInfo c) := (← getEnv).find? n then todo := c.value.getUsedConstants.toList ++ todo
      let name := f ++ `_direct
      addVersion f name info.levelParams info.type value
      let mut p ← startProof s f us xs pf
      for x in xs.reverse do p ← mkAppM ``funext #[← mkLambdaFVars #[x] p]
      let thm := f ++ `_eq_direct
      addThm thm info.levelParams (← mkEq (mkConst f us) (mkConst name us)) p
      for a in ← collectAxioms thm do
        unless allowedAxioms.contains a do throwError "the equation depends on the axiom {a}"
      return true
  catch e =>
    say s!"{f}: arrays not packed, {← e.toMessageData.toString}"
    pure false
  unless ok do setEnv env0
  return ok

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
/-- Make the compiled code of `f` a call of `fast`. Callers were compiled against the signature of `f`, so that stays:
an argument `f` borrows and `f._fast` consumes gets a new reference, one that `f` consumes and `f._fast` borrows is
released after the call. -/
def redirect (f fast : Name) : CoreM Unit := do
  let some d := impureExt.getState (← getEnv) |>.find? f | throwError "{f} has no code of its own"
  let some new := impureExt.getState (← getEnv) |>.find? fast | throwError "{fast} has no code"
  let .code _ := d.value | throwError "{f} has no code of its own"
  if d.params.isEmpty then throwError "{f} is a constant"
  unless d.type == new.type && d.params.map (·.type) == new.params.map (·.type) do
    throwError "{f} and {fast} have different types in the compiler"
  let res : LetDecl .impure := {
    fvarId := ← mkFreshFVarId, binderName := `r, type := d.type,
    value := .fap fast (d.params.map (.fvar ·.fvarId)) }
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
now only read. A function keeps its signature if it is exported, used in a closure, recursive, `main` or in `taken`. -/
def lend (done : Array Name) (taken : NameSet := {}) : CoreM Unit := do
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
    if f == `main || taken.contains f || closures.contains f || isExport env f || isExtern env f || recursive f then continue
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

/-- C names chosen by the program and its modules: the names given to `export`, and names and patterns given to `extern`. -/
def chosenNames (p : Program) : IO (Array (Name × String)) := do
  let env := p.env
  let of (n : Name) : List (Name × String) :=
    let exported := match getExportNameFor? env n with
      | some c => [(n, c.toString (escape := false))]
      | none => []
    let external := match getExternAttrData? env n with
      | some d => d.entries.filterMap fun
        | .standard _ c | .inline _ c => some (n, c)
        | _ => none
      | none => []
    exported ++ external
  let mut r : Array (Name × String) := env.constants.map₂.toList.toArray.flatMap fun (n, _) => (of n).toArray
  let cache ← IO.mkRef {}
  for i in [0:env.header.moduleData.size] do
    unless ← ofToolchain p cache i do
      for n in env.header.moduleData[i]!.constNames do r := r ++ of n
  return r

/-- Refuse if the program uses the C name of a function the engine added. Lean's own check compares Lean names only, and
the driver removes the C text of every function LNIR replaces, by C name: the program's function would be lost and its
callers would run ours. A chosen name that merely contains one of ours is refused as well; that covers `_boxed`, `_once`,
`_init_` and the like, and `inline` patterns. `more`: functions still to be added. -/
def checkNames (p : Program) (more : Array Name) : CoreM Unit := do
  let chosen ← chosenNames p
  if chosen.isEmpty then return
  let stock := Compiler.LCNF.impureExt.getState p.env
  for n in (Compiler.LCNF.impureExt.getState (← getEnv)).toList.map (·.1) ++ more.toList do
    if stock.contains n then continue
    let c := n.mangle "l_"
    for (f, s) in chosen do
      if s.contains c then throwError "{f} uses the C name {s}, which the rules need for {n}"

/-- Compiled functions the engine added or changed in the last run and whose loops are to be vectorised. The driver leaves
their code generation to stock Lean: in LNIR every array access is a call into the runtime module, and clang vectorises
none of the loops. That is right for `scalarRules`, so code which only they use goes through LNIR. -/
initialize engineCode : IO.Ref NameSet ← IO.mkRef {}

/-- Functions of the program whose compiled code calls a new version after the last run. -/
initialize replacedCode : IO.Ref NameSet ← IO.mkRef {}

/-- The functions made for filters in the last run, with their tests. Their code has to be replaced by the kernel. -/
initialize filterFns : IO.Ref (Array (Name × LeanNative.Loop.Compact.Pred)) ← IO.mkRef #[]

/-- Structural maps to run in place: functions of the program, and those `TreeFusion` made for the functions in `done`. -/
def reusePlans (p : Program) (names done : Array Name) : CoreM (Array TreeReuse.Plan) := do
  unless ← e8 "b" do return #[]
  let mut all := names
  for f in done do
    let mut k := 1
    while (← getEnv).contains (f ++ Name.mkSimple s!"_fusion{k}" ++ `map_eq) do
      all := all.push (f ++ Name.mkSimple s!"_fusion{k}" ++ `map)
      k := k + 1
  let mut plans := #[]
  for f in all do
    let env ← getEnv
    if p.taken.contains f || (f.isInternalDetail && names.contains f) then continue
    try
      match ← Meta.MetaM.run' (TreeReuse.plan? f) with
      | .error why =>
        setEnv env
        if let some why := why then say s!"{f}: not run in place, {why}"
      | .ok plan =>
        if let some why ← checkCone p (mkConst f :: plan.thms.toList.map mkConst) then
          setEnv env
          say s!"{f}: not run in place, {why}"
        else plans := plans.push plan
    catch e =>
      setEnv env
      say s!"{f}: not run in place, {← e.toMessageData.toString}"
  return plans

/-- Apply the rules to a finished program, except to the functions in `taken`. On any failure the result is `env`.
With `useFilters` the caller has to put kernels in the place of `filterFns`. -/
def run (env : Environment) (fileName : String) (fileMap : FileMap) (sysroot : System.FilePath) (taken : NameSet := {})
    (useFilters : Bool := false) : IO Environment := do
  engineCode.set {}
  filterFns.set #[]
  replacedCode.set {}
  if env.header.isModule then
    say "not used for files with a `module` header"
    return env
  if let some why := CompilerPasses.changed? env then
    say s!"not used for programs that change the compiler: {why}"
    return env
  let t0 ← IO.monoMsNow
  let ctx : Core.Context := { fileName, fileMap, options := {}, maxHeartbeats := 400000000 }
  let act : CoreM Unit := do
    let p := { ← Program.ofEnv env sysroot with taken }
    let lib ← importModules #[{ module := rulesModule }] {}
    withOptions (debug.skipKernelTC.set · true) (bringLibrary lib)
    let t1 ← IO.monoMsNow
    let names := (env.constants.map₂.foldl (init := #[]) fun acc n _ => acc.push n).qsort Name.lt
    let mut done : Array Name := #[]
    let mut vector : List Name := []
    for f in names do
      let some rules ← processDecl p f | continue
      done := done.push f
      unless rules.all scalarRules.contains do vector := f :: vector
    let plans ← reusePlans p names done
    let useFilters := useFilters && names.any fun f => match env.find? f with
      | some (.defnInfo c) => c.value.getUsedConstants.contains ``Array.filter
      | _ => false
    if done.isEmpty && plans.isEmpty && !useFilters then
      setEnv env
      return
    let s : Packing := { program := p, done, readers := ← IO.mkRef {}, builders := ← IO.mkRef {}, useFilters, filters := ← IO.mkRef #[] }
    let direct ← names.filterM (packDecl s)
    if done.isEmpty && plans.isEmpty && direct.isEmpty then
      setEnv env
      return
    checkNames p (plans.flatMap (·.newNames))
    let t2 ← IO.monoMsNow
    -- if a stored fact was used, its proof is checked as well
    let own := match ← p.trust.get with | some (.ok own) => own | _ => #[]
    discard <| recheck (done.map (· ++ `_eq_fast) ++ direct.map (· ++ `_eq_direct) ++ plans.flatMap (·.thms) ++ own)
    let t3 ← IO.monoMsNow
    for f in done do
      if direct.contains f then continue
      try redirect f (f ++ `_fast); replacedCode.modify (·.insert f); say s!"{f}: replaced by {f}._fast"
      catch e => say s!"{f}: not replaced, {← e.toMessageData.toString}"
    for f in direct do
      try redirect f (f ++ `_direct); replacedCode.modify (·.insert f); say s!"{f}: replaced by {f}._direct, which stores four bytes per element"
      catch e => say s!"{f}: not replaced, {← e.toMessageData.toString}"
    vector := direct.toList ++ vector
    done := done ++ direct.filter (!done.contains ·)
    let mut inPlace : List Name := []
    for q in plans do
      let env ← getEnv
      try
        inPlace := q.fn :: (← TreeReuse.install q).toList ++ inPlace
        replacedCode.modify (·.insert q.fn)
        say s!"{q.fn}: trees with a single owner are changed in place"
      catch e => setEnv env; say s!"{q.fn}: not run in place, {← e.toMessageData.toString}"
    -- nothing may have been missed above
    checkNames p #[]
    dropUnused env
    lend done p.taken
    done := done ++ inPlace
    vector := inPlace ++ vector
    let stock := Compiler.LCNF.impureExt.getState env
    let all := Compiler.LCNF.impureExt.getState (← getEnv)
    let mut todo := vector
    let mut own : NameSet := {}
    let made := (← s.filters.get).mapIdx fun i p => (FilterKernel.nameOf i, p)
    filterFns.set (made.filter fun f => all.contains f.1)
    let mut seen : NameSet := {}
    let exported (n : Name) := (getExportNameFor? env n).isSome || (n matches .str _ "_boxed" && (getExportNameFor? env n.getPrefix).isSome)
    while true do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n || (stock.contains n && !done.contains n) then continue
      -- replaced by a kernel, so it has to be a function of the native part
      if made.any (·.1 == n) then continue
      let some d := all.find? n | continue
      -- LNIR code calls a function by its mangled name. The C text of an exported function has another name, so it cannot
      -- be left to stock Lean: LNIR gets it. It is short, the loops are in the functions it calls.
      unless exported n do own := own.insert n
      seen := seen.insert n
      let (calls, paps) ← callees d
      todo := calls ++ paps ++ (paps.map (· ++ `_boxed)) ++ todo
    engineCode.set own
    say s!"library {t1 - t0} ms, definitions {t2 - t1} ms, second kernel check {t3 - t2} ms"
  try
    let ((), s) ← act.toIO ctx { env }
    return s.env
  catch e =>
    engineCode.set {}
    filterFns.set #[]
    replacedCode.set {}
    say s!"original program kept, {e}"
    return env

end LeanNative.Driver.RuleEngine
