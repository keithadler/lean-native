import Lean

/-!
# Fusion of repeated structural maps

A structural map is a function `p : T → T` on an inductive type with, for every constructor `C`,

  `p (C y₁ … yₙ) = C z₁ … zₙ`,  `zᵢ = p y_π(i)` for a subterm, `zᵢ = eᵢ y₁ … yₙ` for other fields,

where `π` permutes the subterms of `C`. Everything here is read off the definition of `p` by reducing `p (C y₁ … yₙ)`, for
any `T`; the equations are checked by the kernel.

`fuse?` finds compositions and repetitions of such maps, `Nat.fold n (fun _ _ t => p t) t`, `p (q t)`, …, if each `eᵢ` is
the identity or affine on a machine word, `y * a + b`. The composition of two such maps `a (b t)` is again one: the
permutations compose and so do the affine maps, with literals as coefficients. The function and the theorem
`∀ t, a (b t) = g t` (induction on `t`) are generated from the two descriptions. `n` repetitions take about `2 log₂ n` such steps.

No constant of the program is mentioned by name.
-/

open Lean Meta

namespace LeanNative.Driver.TreeFusion

/-- The value of a closed `Nat` that is a literal, possibly behind reducible definitions. -/
def natLit? (e : Expr) : MetaM (Option Nat) := do
  match ← whnfR (← instantiateMVars e) with
  | .lit (.natVal n) => return some n
  | e => getNatValue? e

/-! ## Descriptions -/

/-- How a field that is not a subterm changes. -/
inductive Field where
  | keep
  /-- `y * a + b`, of the same field -/
  | affine (a b : Nat)
  /-- anything else: a function of all fields, closed -/
  | other (f : Expr)
  deriving Inhabited, BEq

inductive Slot where
  /-- the image of subterm `j` (an index into all fields of the constructor) -/
  | sub (j : Nat)
  | field (f : Field)
  deriving Inhabited, BEq

structure Arm where
  ctor : Name
  slots : Array Slot
  deriving Inhabited

/-- `T`, a closed inductive type without indices, applied to its parameters. -/
structure Shape where
  type : Expr
  info : InductiveVal
  levels : List Level
  params : Array Expr

structure Map where
  /-- closed, of type `T → T` -/
  fn : Expr
  arms : Array Arm
  /-- for each constructor `∀ ys, fn (C ys) = C zs` -/
  eqs : Array Expr

def isIdentity (arms : Array Arm) : Bool :=
  arms.all fun a => Id.run do
    for s in a.slots, i in [0:a.slots.size] do
      match s with
      | .sub j => if j != i then return false
      | .field .keep => pure ()
      | _ => return false
    return true

def shape? (type : Expr) : MetaM (Option Shape) := do
  let type ← whnf (← instantiateMVars type)
  if type.hasFVar || type.hasMVar || type.hasLevelParam || type.hasLevelMVar then return none
  let .const n us := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.isUnsafe || !info.isRec || info.numIndices != 0 || info.numNested != 0 || info.all.length != 1 then return none
  if type.getAppNumArgs != info.numParams then return none
  let s : Shape := { type, info, levels := us, params := type.getAppArgs }
  unless (← getLevel type).dec.isSome do return none
  -- fields: subterms, or data whose type does not depend on other fields
  for c in info.ctors do
    let ok ← forallTelescope (← inferType (mkAppN (.const c us) s.params)) fun ys _ => ys.allM fun y => do
      let t ← inferType y
      if ← isDefEq t type then return true
      return !t.hasFVar && !(t.getUsedConstants.contains n) && !(← isProp t)
    unless ok do return none
  return some s

def Shape.ctor (s : Shape) (c : Name) : Expr := mkAppN (.const c s.levels) s.params

def Shape.withFields {β : Type} [Inhabited β] (s : Shape) (c : Name) (k : Array Expr → MetaM β) : MetaM β := do
  forallTelescope (← inferType (s.ctor c)) fun ys _ => k ys

def isSub (s : Shape) (y : Expr) : MetaM Bool := do return (← whnf (← inferType y)) == s.type

/-! ## Affine maps on words -/

/-- Word types: the number of values (0 for `Nat`), and the two lemmas about them. -/
def word? (t : Expr) : MetaM (Option (Nat × Name)) := do
  let t ← whnfR t
  match t with
  | .const ``UInt8 _ => return some (2 ^ 8, `LeanNative.Rules.Trees.affineUInt8)
  | .const ``UInt16 _ => return some (2 ^ 16, `LeanNative.Rules.Trees.affineUInt16)
  | .const ``UInt32 _ => return some (2 ^ 32, `LeanNative.Rules.Trees.affineUInt32)
  | .const ``UInt64 _ => return some (2 ^ 64, `LeanNative.Rules.Trees.affineUInt64)
  | .const ``Nat _ => return some (0, `LeanNative.Rules.Trees.affineNat)
  | .app (.const ``BitVec _) n =>
    let some n ← natLit? n | return none
    if n == 0 || n > 4096 then return none
    return some (2 ^ n, `LeanNative.Rules.Trees.affineBitVec)
  | _ => return none

def red (m x : Nat) : Nat := if m == 0 then x else x % m

/-- `e = y * a + b`? Only a proposal; the equation is proved afterwards. -/
partial def affine? (m : Nat) (y e : Expr) : MetaM (Option (Nat × Nat)) := do
  let e ← whnfCore (← instantiateMVars e)
  if e == y then return some (red m 1, 0)
  unless e.containsFVar y.fvarId! do
    if e.hasFVar then return none
    let some n ← literal? e | return none
    return some (0, red m n)
  let bin (f : Nat × Nat → Nat × Nat → Option (Nat × Nat)) := do
    let args := e.getAppArgs
    let some p ← affine? m y args[args.size - 2]! | return none
    let some q ← affine? m y args[args.size - 1]! | return none
    return f p q
  match e.getAppFn with
  | .const ``HAdd.hAdd _ | .const ``Add.add _ => bin fun (a, b) (c, d) => some (red m (a + c), red m (b + d))
  | .const ``HSub.hSub _ | .const ``Sub.sub _ =>
    if m == 0 then return none
    bin fun (a, b) (c, d) => some (red m (a + (m - c)), red m (b + (m - d)))
  | .const ``HMul.hMul _ | .const ``Mul.mul _ =>
    bin fun (a, b) (c, d) =>
      if a == 0 then some (red m (b * c), red m (b * d)) else if c == 0 then some (red m (a * d), red m (b * d)) else none
  | .const ``Neg.neg _ =>
    if m == 0 then return none
    let some (a, b) ← affine? m y e.appArg! | return none
    return some (red m (m - a), red m (m - b))
  | .const ``HShiftLeft.hShiftLeft _ | .const ``ShiftLeft.shiftLeft _ =>
    bin fun (a, b) (c, d) =>
      if c == 0 && d < 64 && (m == 0 || 2 ^ d < m) then some (red m (a * 2 ^ d), red m (b * 2 ^ d)) else none
  | _ =>
    let some e' ← unfoldDefinition? e | return none
    affine? m y e'
where
  /-- the value of a closed word -/
  literal? (e : Expr) : MetaM (Option Nat) := do
    if e.getUsedConstants.any (fun c => c == ``USize) then return none
    let t ← whnfR (← inferType e)
    let n ← match t with
      | .const ``Nat _ => pure e
      | .const ``UInt8 _ => mkAppM ``UInt8.toNat #[e]
      | .const ``UInt16 _ => mkAppM ``UInt16.toNat #[e]
      | .const ``UInt32 _ => mkAppM ``UInt32.toNat #[e]
      | .const ``UInt64 _ => mkAppM ``UInt64.toNat #[e]
      | .app (.const ``BitVec _) _ => mkAppM ``BitVec.toNat #[e]
      | _ => return none
    match ← whnfD n with
    | .lit (.natVal k) => return some k
    | .const ``Nat.zero _ => return some 0
    | _ => return none

def affineExpr (y : Expr) (a b : Nat) : MetaM Expr := do
  let t ← whnfR (← inferType y)
  mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[y, ← mkNumeral t a], ← mkNumeral t b]

/-- The value of a field after the map. -/
def Field.apply (f : Field) (ys : Array Expr) (i : Nat) : MetaM Expr :=
  match f with
  | .keep => return ys[i]!
  | .affine a b => affineExpr ys[i]! a b
  | .other f => return f.beta ys

/-- `∀ x, g (f x) = h x` for one field: `h` and the proof at `x`. -/
def composeField (g f : Field) (x : Expr) : MetaM (Option (Field × Expr)) := do
  match g, f with
  | .keep, f => return some (f, ← mkEqRefl (← f.apply #[x] 0))
  | g, .keep => return some (g, ← mkEqRefl (← g.apply #[x] 0))
  | .affine c d, .affine a b =>
    let t ← whnfR (← inferType x)
    let some (m, thm) ← word? t | return none
    let e := red m (a * c)
    let k := red m (b * c + d)
    if m == 0 && (e.log2 > 4096 || k.log2 > 4096) then return none
    let lit (n : Nat) : MetaM Expr := mkNumeral t n
    let rfl' (l r : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl r) (← mkEq l r)
    let (la, lb, lc, ld, le, lk) := (← lit a, ← lit b, ← lit c, ← lit d, ← lit e, ← lit k)
    let he ← rfl' (← mkAppM ``HMul.hMul #[la, lc]) le
    let hk ← rfl' (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[lb, lc], ld]) lk
    let pf ← mkAppM thm #[he, hk, x]
    if e == red m 1 && k == 0 then
      return some (.keep, ← mkEqTrans pf (← mkAppM (thm.appendAfter "_id") #[x]))
    return some (.affine e k, pf)
  | _, _ => return none

/-! ## Reading a definition -/

/-- The fields of the image of `C ys`. -/
def images (fn : Expr) (arm : Arm) (ys : Array Expr) : MetaM (Array Expr) := do
  let mut zs := #[]
  for s in arm.slots, i in [0:ys.size] do
    zs := zs.push <| ← match s with
      | .sub j => pure (.app fn ys[j]!)
      | .field f => f.apply ys i
  return zs

/-- `fn (C ys) = C (images fn arm ys)`. -/
def armEq (s : Shape) (fn : Expr) (arm : Arm) (ys : Array Expr) : MetaM Expr := do
  let c := s.ctor arm.ctor
  mkEq (.app fn (mkAppN c ys)) (mkAppN c (← images fn arm ys))

/-- Congruence for a constructor: `C xs = C zs` from `xsᵢ = zsᵢ`. -/
def congrCtor (c : Expr) (pfs : Array Expr) : MetaM Expr := do
  let mut p ← mkEqRefl c
  for q in pfs do p ← mkCongr p q
  return p

/-- Unfold the program's own helpers, not the toolchain's. -/
def withoutHelpers (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let own (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => !([`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot)
    | none => true
  zetaReduce (← Core.betaReduce (← deltaExpand e own))

/-- Prove a ring equation `∀ y, z = y * a + b` of words. -/
def proveAffine (goal : Expr) : MetaM (Option Expr) := do
  try
    let pf ← Elab.Term.TermElabM.run' do
      let pf ← Elab.Term.elabTermEnsuringType (← `(term| by intros; grind)) goal
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars pf
    if pf.hasSorry || pf.hasExprMVar then return none
    return some pf
  catch _ => return none

/-- Describe the closed function `fn : T → T`. Without `affine`, changed fields are described by the program's own terms. -/
def describe? (s : Shape) (fn : Expr) (affine := true) : MetaM (Option Map) := do
  let .const f us := fn.getAppFn | return none
  if fn.hasFVar || fn.hasMVar || fn.hasLevelParam then return none
  let some (.defnInfo _) := (← getEnv).find? f | return none
  let some eqn ← getUnfoldEqnFor? f (nonRec := false) | return none
  let eqn := mkAppN (.const eqn us) fn.getAppArgs
  let mut arms := #[]
  let mut eqs := #[]
  for c in s.info.ctors do
    let some (arm, pf) ← s.withFields c fun ys => (do
      let x := mkAppN (s.ctor c) ys
      let pf := .app eqn x
      let ty ← whnfCore (← inferType pf)
      let some (_, _, rhs) := ty.eq? | return none
      let rhs ← whnfCore rhs
      unless rhs.getAppFn == .const c s.levels && rhs.getAppNumArgs == s.params.size + ys.size do return none
      let zs := rhs.getAppArgs.extract s.params.size rhs.getAppNumArgs
      let subs ← ys.mapM (isSub s)
      let mut slots : Array Slot := #[]
      let mut pfs := #[]
      let mut used : Array Nat := #[]
      for z in zs, y in ys, sub in subs do
        let z ← zetaReduce z
        if sub then
          let z ← whnfCore z
          let .app g a := z | return none
          unless g == fn do return none
          let some j := ys.idxOf? (← whnfCore a) | return none
          -- a permutation: no subterm is dropped or copied
          if used.contains j then return none
          used := used.push j
          slots := slots.push (.sub j)
          pfs := pfs.push (← mkEqRefl z)
        else
          if (z.getUsedConstants.contains f) then return none
          for y' in ys, sub' in subs do if sub' && z.containsFVar y'.fvarId! then return none
          if (← whnfCore z) == y then
            slots := slots.push (.field .keep); pfs := pfs.push (← mkEqRefl z)
            continue
          let mut done := false
          if let some (m, _) ← (do if affine then word? (← inferType y) else return none) then
            if let some (a, b) ← affine? m y z then
              let e ← affineExpr y a b
              if let some h ← proveAffine (← mkForallFVars #[y] (← mkEq (← withoutHelpers z) e)) then
                let h ← mkExpectedTypeHint h (← mkForallFVars #[y] (← mkEq z e))
                slots := slots.push (.field (.affine a b)); pfs := pfs.push (.app h y); done := true
          unless done do
            slots := slots.push (.field (.other (← mkLambdaFVars ys z))); pfs := pfs.push (← mkEqRefl z)
      let arm : Arm := { ctor := c, slots }
      let goal ← armEq s fn arm ys
      let pf ← mkExpectedTypeHint (← mkEqTrans (← mkExpectedTypeHint pf (← mkEq (.app fn x) rhs)) (← congrCtor (s.ctor c) pfs)) goal
      return some (arm, ← mkLambdaFVars ys pf) : MetaM (Option (Arm × Expr))) | return none
    arms := arms.push arm
    eqs := eqs.push pf
  return some { fn, arms, eqs }

/-! ## Generated functions -/

def recursor (s : Shape) (motive : Expr) (level : Level) : Expr :=
  .app (mkAppN (.const (mkRecName s.info.name) (level :: s.levels)) s.params) motive

/-- `fun t => T.rec … t`, with the minor premise for constructor `k` given by `minor k ys ihs`; `ihs` has an entry for
every field, `none` for data. -/
def byRec (s : Shape) (motive : Expr) (level : Level) (minor : Nat → Array Expr → Array (Option Expr) → MetaM Expr) : MetaM Expr := do
  let mut r := recursor s motive level
  for k in [0:s.info.ctors.length] do
    let .forallE _ dom _ _ ← whnfCore (← inferType r) | throwError "unexpected recursor"
    let n := (← getConstInfoCtor s.info.ctors[k]!).numFields
    let m ← forallTelescope dom fun xs _ => do
      let xs := xs.extract 0 (max xs.size n)
      let ys := xs.extract 0 n
      let mut ihs := #[]
      let mut next := n
      for y in ys do
        if ← isSub s y then ihs := ihs.push (some xs[next]!); next := next + 1
        else ihs := ihs.push none
      mkLambdaFVars xs (← minor k ys ihs)
    r := .app r m
  return r

/-- A new map with the given description. Without code it is defined by the recursor. With code it is an ordinary
structurally recursive definition, so stock Lean compiles it. -/
def define (s : Shape) (name : Name) (arms : Array Arm) (code : Bool) : MetaM Map := do
  let type ← mkArrow s.type s.type
  let fn := .const name []
  if code then
    let value ← withLocalDeclD `t s.type fun t => do
      let u ← getLevel s.type
      let motive := .lam `t s.type s.type .default
      let mut r : Expr := .app (mkAppN (.const (mkCasesOnName s.info.name) (u :: s.levels)) s.params) motive
      r := .app r t
      for arm in arms do
        r := .app r (← s.withFields arm.ctor fun ys => do mkLambdaFVars ys (mkAppN (s.ctor arm.ctor) (← images fn arm ys)))
      mkLambdaFVars #[t] r
    let d : Elab.PreDefinition := {
      ref := .missing, kind := .def, levelParams := [], modifiers := {}, declName := name, binders := .missing, type, value
      termination := .none }
    withLCtx {} {} <| withOptions (Elab.async.set · false) <| Elab.Term.TermElabM.run' do
      Elab.structuralRecursion ({}, {}) #[d] #[none]
  else
    let u ← getLevel s.type
    let value ← byRec s (.lam `t s.type s.type .default) u fun k ys ihs => do
      let arm := arms[k]!
      let mut zs := #[]
      for sl in arm.slots, i in [0:ys.size] do
        zs := zs.push <| ← match sl with
          | .sub j => pure (ihs[j]!.get!)
          | .field f => f.apply ys i
      return mkAppN (s.ctor arm.ctor) zs
    addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let eqs ← arms.mapM fun arm => s.withFields arm.ctor fun ys => do
    let goal ← armEq s fn arm ys
    let some (_, _, r) := goal.eq? | unreachable!
    mkLambdaFVars ys (← mkExpectedTypeHint (← mkEqRefl r) goal)
  return { fn, arms, eqs }

/-- `∀ t, lhs t = rhs t` by induction, as a theorem `name`. -/
def induct (s : Shape) (name : Name) (lhs rhs : Expr → Expr) (step : Nat → Array Expr → Array (Option Expr) → MetaM Expr) :
    MetaM Expr := do
  let motive ← withLocalDeclD `t s.type fun t => do mkLambdaFVars #[t] (← mkEq (lhs t) (rhs t))
  let pf ← byRec s motive .zero step
  let type ← withLocalDeclD `t s.type fun t => do mkForallFVars #[t] (← mkEq (lhs t) (rhs t))
  addDecl <| .thmDecl { name, levelParams := [], type, value := ← instantiateMVars pf }
  return .const name []

/-- `g` with `∀ t, a (b t) = g t`. -/
def compose? (s : Shape) (name : Name) (a b : Map) : MetaM (Option (Map × Expr)) := do
  let mut arms : Array Arm := #[]
  for x in a.arms, y in b.arms do
    let some slots ← s.withFields x.ctor fun ys => (do
      let mut slots := #[]
      for sx in x.slots, i in [0:ys.size] do
        match sx, y.slots[i]! with
        | .sub j, .sub _ =>
          let .sub k := y.slots[j]! | return none
          slots := slots.push (.sub k)
        | .field f, .field g =>
          let some (h, _) ← composeField f g ys[i]! | return none
          slots := slots.push (.field h)
        | _, _ => return none
      return some slots : MetaM (Option (Array Slot))) | return none
    arms := arms.push { ctor := x.ctor, slots }
  let g ← define s name arms false
  let thm ← induct s (name.appendAfter "_eq") (fun t => .app a.fn (.app b.fn t)) (fun t => .app g.fn t) fun k ys ihs => do
    let c := s.ctor arms[k]!.ctor
    -- a (b (C ys)) = a (C zs) = C ws = C us = g (C ys)
    let zs ← images b.fn b.arms[k]! ys
    let e1 ← mkCongrArg a.fn (b.eqs[k]!.beta ys)
    let e2 := a.eqs[k]!.beta zs
    let mut pfs := #[]
    for sl in arms[k]!.slots, i in [0:ys.size] do
      match sl with
      | .sub j => pfs := pfs.push ihs[j]!.get!
      | .field _ =>
        let (.field f, .field h) := (a.arms[k]!.slots[i]!, b.arms[k]!.slots[i]!) | throwError "unexpected field"
        let some (_, p) ← composeField f h ys[i]! | throwError "unexpected field"
        pfs := pfs.push p
    mkEqTrans e1 (← mkEqTrans e2 (← mkEqTrans (← congrCtor c pfs) (← mkEqSymm (g.eqs[k]!.beta ys))))
  return some (g, thm)

/-- The same map with code, or the identity: `(fast, ∀ t, m t = fast t)`. -/
def finish (s : Shape) (name : Name) (m : Map) : MetaM ((Expr → Expr) × Expr) := do
  let id := isIdentity m.arms
  let g ← if id then pure m else define s name m.arms true
  let rhs (t : Expr) := if id then t else .app g.fn t
  let thm ← induct s (name.appendAfter "_eq") (.app m.fn) rhs fun k ys ihs => do
    let mut pfs := #[]
    for sl in m.arms[k]!.slots, i in [0:ys.size] do
      match sl with
      | .sub j => pfs := pfs.push ihs[j]!.get!
      | .field f => pfs := pfs.push (← mkEqRefl (← f.apply ys i))
    let e ← mkEqTrans (m.eqs[k]!.beta ys) (← congrCtor (s.ctor m.arms[k]!.ctor) pfs)
    if id then return e else mkEqTrans e (← mkEqSymm (g.eqs[k]!.beta ys))
  return (rhs, thm)

/-! ## Finding compositions -/

/-- `t ↦ …`, a composition. -/
inductive Steps where
  | map (fn : Expr)
  | comp (outer inner : Steps)
  /-- `Nat.fold n (fun _ _ t => F t) t`; with `rep` it was written `Nat.repeat F n t` -/
  | times (n : Nat) (F : Expr) (body : Steps) (rep : Bool)
  deriving Inhabited

def Steps.count : Steps → Nat
  | .map _ => 1
  | .comp a b => a.count + b.count
  | .times n _ b _ => n * b.count

def Steps.maps : Steps → List Expr
  | .map f => [f]
  | .comp a b => a.maps ++ b.maps
  | .times _ _ b _ => b.maps

/-- Write `e` as `steps base`, with as many steps as possible. `none` if there is no step. -/
partial def steps? (T : Expr) (e : Expr) : MetaM (Option (Steps × Expr)) := do
  let e ← whnfCore (← instantiateMVars e)
  if let .fvar x := e then
    if let some v ← x.getValue? then return ← steps? T v
  let more (st : Steps) (inner : Expr) : MetaM (Option (Steps × Expr)) := do
    match ← steps? T inner with
    | some (st', base) => return some (.comp st st', base)
    | none => return some (st, inner)
  let body (n F : Expr) (arity : Nat) (rep : Bool) : MetaM (Option Steps) := do
    let some n ← natLit? n | return none
    if n == 0 then return none
    let F ← etaExpand F
    lambdaBoundedTelescope F arity fun xs b => do
      let b := b.headBeta
      unless xs.size == arity do return none
      let t := xs.back!
      let some (st, base) ← steps? T b | return none
      unless base == t do return none
      if (xs.pop.any fun x => b.containsFVar x.fvarId!) then return none
      let F ← mkLambdaFVars #[t] b
      if F.hasFVar then return none
      return some (.times n F st rep)
  match e.getAppFn, e.getAppArgs with
  | .const ``Nat.fold _, #[_, n, F, init] =>
    let some st ← body n F 3 false | return none
    more st init
  | .const ``Nat.repeat _, #[_, F, n, init] =>
    let some st ← body n F 1 true | return none
    more st init
  | .const f _, args =>
    if args.isEmpty then return none
    let fn := e.appFn!
    if fn.hasFVar || fn.hasMVar || fn.hasLevelParam || (← getEnv).isConstructor f then return none
    let some (.defnInfo _) := (← getEnv).find? f | return none
    unless (← whnf (← inferType e.appArg!)) == T do return none
    more (.map fn) e.appArg!
  | _, _ => return none

structure Fused where
  fast : Expr
  proof : Expr
  passes : Nat

/-- The combined map and `∀ t, steps t = g t`. -/
partial def build (s : Shape) (names : IO.Ref Nat) (pre : Name) (maps : List (Expr × Map)) (st : Steps) : MetaM (Option (Map × Expr)) := do
  let fresh : MetaM Name := do
    let k ← names.modifyGet fun k => (k, k + 1)
    return pre ++ Name.mkSimple s!"_maps{k}"
  let refl (f : Expr) : MetaM Expr := withLocalDeclD `t s.type fun t => do mkLambdaFVars #[t] (← mkEqRefl (.app f t))
  match st with
  | .map f =>
    let some m := maps.lookup f | return none
    return some (m, ← refl f)
  | .comp a b =>
    let some (a, ha) ← build s names pre maps a | return none
    let some (b, hb) ← build s names pre maps b | return none
    let some (g, h) ← compose? s (← fresh) a b | return none
    return some (g, ← mkAppM `LeanNative.Rules.Trees.comp #[ha, hb, h])
  | .times n F b rep =>
    let some (g, h) ← build s names pre maps b | return none
    -- powers by repeated squaring; `go k` handles exactly `k` repetitions
    let rec go (k : Nat) : MetaM (Option (Map × Expr)) := do
      if k ≤ 1 then return some (g, ← mkAppOptM `LeanNative.Rules.Trees.fold_one #[s.type, F, g.fn, h])
      let add (m₁ m₂ : Nat) (p q : Map × Expr) : MetaM (Option (Map × Expr)) := do
        let some (r, hr) ← compose? s (← fresh) p.1 q.1 | return none
        let sum ← mkExpectedTypeHint (← mkEqRefl (mkNatLit (m₁ + m₂)))
          (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit m₁, mkNatLit m₂]) (mkNatLit (m₁ + m₂)))
        return some (r, ← mkAppOptM `LeanNative.Rules.Trees.fold_add
          #[s.type, F, p.1.fn, q.1.fn, r.fn, mkNatLit m₁, mkNatLit m₂, mkNatLit (m₁ + m₂), p.2, q.2, hr, sum])
      let some half ← go (k / 2) | return none
      let some full ← add (k / 2) (k / 2) half half | return none
      if k % 2 == 0 then return some full
      let some one ← go 1 | return none
      add (2 * (k / 2)) 1 full one
    let some (r, hr) ← go n | return none
    if rep then
      let hr ← withLocalDeclD `t s.type fun t => do
        mkLambdaFVars #[t] (← mkEqTrans (← mkAppM `LeanNative.Rules.Trees.repeat_fold #[F, mkNatLit n, t]) (.app hr t))
      return some (r, hr)
    return some (r, hr)

/-- The lemmas the proofs use. -/
def lemmas : List Name := [
  `LeanNative.Rules.Trees.fold_one, `LeanNative.Rules.Trees.fold_add, `LeanNative.Rules.Trees.repeat_fold, `LeanNative.Rules.Trees.comp
] ++ [`Nat, `BitVec, `UInt8, `UInt16, `UInt32, `UInt64].flatMap fun t =>
  let n := `LeanNative.Rules.Trees ++ Name.mkSimple s!"affine{t}"
  [n, n.appendAfter "_id"]

/-- Is `e` a composition of at least two structural maps? If so: one map, and the proof. New constants start with `pre`. -/
def fuse? (pre : Name) (e : Expr) : MetaM (Option (Except String Fused)) := do
  -- cheap tests first
  let .const h _ := e.getAppFn | return none
  if e.getAppNumArgs == 0 || (← getEnv).isConstructor h then return none
  let some s ← shape? (← inferType e) | return none
  let some (st, base) ← steps? s.type e | return none
  -- one call of a function, even a call `f (g x)` of two that are no maps, is not worth a message
  if st.count < 2 then return none
  if st.count.log2 > 64 then return some (.error "too many passes")
  let mut maps : List (Expr × Map) := []
  for f in st.maps do
    if (maps.lookup f).isSome then continue
    let some m ← describe? s f | 
      return if st matches .comp .. then none else some (.error s!"{f.getAppFn.constName!} is not a structural map")
    if m.arms.any (·.slots.any fun | .field (.other _) => true | _ => false) then
      return some (.error s!"{f.getAppFn.constName!} changes a field in a way that is not affine")
    maps := (f, m) :: maps
  let mut k := 1
  while (← getEnv).contains (pre ++ Name.mkSimple s!"_fusion{k}" ++ `map_eq) do k := k + 1
  let pre := pre ++ Name.mkSimple s!"_fusion{k}"
  let names ← IO.mkRef 1
  let some (m, h) ← build s names pre maps st | return some (.error "the maps do not compose")
  let (rhs, thm) ← finish s (pre ++ `map) m
  let fast := rhs base
  let proof ← mkEqTrans (mkApp h base).headBeta (.app thm base)
  return some (.ok { fast, proof := ← mkExpectedTypeHint proof (← mkEq e fast), passes := st.count })

end LeanNative.Driver.TreeFusion
