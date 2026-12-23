import Lean
import LeanNative.Driver.AlgoRules.Prelude
import LeanNative.Driver.AlgoRules.Proofs
import LeanNative.Driver.AlgoRules.Kernels

/-!
# Algorithm rules on elaborated definitions (experiment E1)

Runs between two commands of the frontend. Each new local definition `f` is matched by structure. On a
match the stage adds, in Lean,
* `LNE1.r<k>.kernel` : an instance of a reference definition of the prelude, applied to the matched parts,
* `LNE1.r<k>.impl` : same type as `f`; it checks run-time assumptions and otherwise calls `f`,
* `LNE1.r<k>.eq`     : `@f = @impl`, a theorem checked by the kernel and registered with `@[csimp]`, so that all later
  code calls `impl`. No proof, no rewrite: the rule is abandoned.
What stays trusted is that the C text of `kernel` computes the Lean body of `kernel`.
-/

namespace LeanNative.Driver.AlgoRules
open Lean Meta Elab

/-! ## Recognising expressions -/

/-- Inline `let`/`have`, drop metadata, beta reduce. -/
def norm (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  Core.transform e
    (pre := fun e => match e with
      | .mdata _ b => return .visit b
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | .app .. =>
        let e' := e.headBeta
        return if e' == e then .continue else .visit e'
      | _ => return .continue)
    (post := fun e => return .done e.headBeta)

/-- All constants of an instance come from Lean's own `Init`: a user instance may mean anything. -/
def instOk (env : Environment) (inst : Expr) : Bool :=
  inst.getUsedConstants.all fun c =>
    match env.getModuleIdxFor? c with
    | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Init
    | none => false

def binOps : List (Name × String) :=
  [(``HAdd.hAdd, "+"), (``HSub.hSub, "-"), (``HMul.hMul, "*"), (``HAnd.hAnd, "&"), (``HOr.hOr, "|"),
   (``HXor.hXor, "^"), (``HMod.hMod, "%"), (``HShiftLeft.hShiftLeft, "<<"), (``HShiftRight.hShiftRight, ">>")]

/-- `(op, a, b)` for a homogeneous binary operation on type `ty` with an `Init` instance. -/
def binOp? (env : Environment) (ty : Name) (e : Expr) : Option (String × Expr × Expr) := do
  let args := e.getAppArgs
  let .const c _ := e.getAppFn | none
  let op ← binOps.lookup c
  guard (args.size == 6 && args[0]!.isConstOf ty && args[1]!.isConstOf ty && args[2]!.isConstOf ty)
  guard (instOk env args[3]!)
  return (op, args[4]!, args[5]!)

/-- `(greater, smaller, strict)` for an order test on `ty`. -/
def gtOp? (env : Environment) (ty : Name) (e : Expr) : Option (Expr × Expr × Bool) := do
  let args := e.getAppArgs
  let .const c _ := e.getAppFn | none
  guard (args.size == 4 && args[0]!.isConstOf ty && instOk env args[1]!)
  if c == ``GT.gt then some (args[2]!, args[3]!, true)
  else if c == ``GE.ge then some (args[2]!, args[3]!, false)
  else if c == ``LT.lt then some (args[3]!, args[2]!, true)
  else if c == ``LE.le then some (args[3]!, args[2]!, false)
  else none

/-- Equality test on `ty`, as a proposition or as a coerced `==`. -/
def eqOp? (env : Environment) (ty : Name) (e : Expr) : Option (Expr × Expr) := do
  let some (t, a, b) := e.eq? | none
  if t.isConstOf ty then return (a, b)
  guard (t.isConstOf ``Bool && b.isConstOf ``Bool.true && a.isAppOfArity ``BEq.beq 4)
  guard (a.getArg! 0 |>.isConstOf ty)
  guard (instOk env (a.getArg! 1))
  return (a.getArg! 2, a.getArg! 3)

def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat then
      match e.getArg! 1 with | .lit (.natVal n) => some n | _ => none
    else none

partial def intLit? (env : Environment) (ty : Name) (e : Expr) : Option Int := do
  if e.isAppOfArity ``OfNat.ofNat 3 then
    guard ((e.getArg! 0).isConstOf ty && instOk env (e.getArg! 2))
    match e.getArg! 1 with | .lit (.natVal n) => some n | _ => none
  else if e.isAppOfArity ``Neg.neg 3 then
    guard ((e.getArg! 0).isConstOf ty && instOk env (e.getArg! 1))
    (- ·) <$> intLit? env ty (e.getArg! 2)
  else none

/-- Value of a literal of an unsigned type: literals wrap. -/
def uLit? (env : Environment) (ty : Name) (e : Expr) : Option Nat := do
  let bits ← [(``UInt8, 8), (``UInt16, 16), (``UInt32, 32), (``UInt64, 64)].lookup ty
  let v ← intLit? env ty e
  return (v % (2^bits : Nat)).toNat

/-- `max`/`min` of two values, written with `if` or with `max`/`min`: `(isMax, a, b)`. -/
def maxOp? (env : Environment) (ty : Name) (e : Expr) : Option (Bool × Expr × Expr) := do
  if e.isAppOfArity ``ite 5 then
    let (g, l, _) ← gtOp? env ty (e.getArg! 1)
    let t := e.getArg! 3
    let f := e.getArg! 4
    if t == g && f == l then some (true, g, l)
    else if t == l && f == g then some (false, g, l)
    else none
  else if (e.isAppOfArity ``Max.max 4 || e.isAppOfArity ``Min.min 4) then
    guard ((e.getArg! 0).isConstOf ty && instOk env (e.getArg! 1))
    some (e.isAppOf ``Max.max, e.getArg! 2, e.getArg! 3)
  else none

/-- `(c, a)` for `Nat.fold` over `0 ≤ i < n` with a body `fun i h acc => _`. -/
structure Fold where
  n : Expr
  i : Expr
  h : Expr
  acc : Expr
  body : Expr
  init : Expr

def withFold {α} (e : Expr) (k : Fold → MetaM (Option α)) : MetaM (Option α) := do
  unless e.isAppOfArity ``Nat.fold 4 do return none
  let args := e.getAppArgs
  let ft ← whnfCore (← inferType args[2]!)
  let some (_, _) := ft.arrow?.orElse (fun _ => if ft.isForall then some (ft, ft) else none) | return none
  lambdaTelescope args[2]! fun xs b => do
    unless xs.size == 3 do return none
    k { n := args[1]!, i := xs[0]!, h := xs[1]!, acc := xs[2]!, body := (← norm b), init := args[3]! }

/-- `c.size` of an array or byte array. -/
def sizeOf? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Array.size 2 then some (e.getArg! 1)
  else if e.isAppOfArity ``ByteArray.size 1 then some (e.getArg! 0)
  else none

/-- Replace every `a[i]` (any bounds proof) in `e` by `x`. -/
def abstractElem (env : Environment) (a i x e : Expr) : Expr :=
  e.replace fun s =>
    if s.isAppOfArity ``GetElem.getElem 8 && s.getArg! 5 == a && s.getArg! 6 == i && instOk env (s.getArg! 4)
    then some x else none

def freeOf (e : Expr) (xs : List Expr) : Bool := !e.hasAnyFVar fun f => xs.any (·.fvarId! == f)

/-! ## Scalar expressions of the kernels -/

/-- `Int64` expression over one narrow element. -/
partial def reifyI (env : Environment) (x : Expr) (e : Expr) : Option SE := do
  if let some v := intLit? env ``Int64 e then return .lit v
  if e.isAppOfArity ``Int32.toInt64 1 && e.getArg! 0 == x then return .x
  if let some (op, a, b) := binOp? env ``Int64 e then
    guard (op ∈ ["+", "-", "*"])
    return .bin op (← reifyI env x a) (← reifyI env x b)
  if e.isAppOfArity ``Neg.neg 3 then
    guard ((e.getArg! 0).isConstOf ``Int64 && instOk env (e.getArg! 1))
    return .bin "-" (.lit 0) (← reifyI env x (e.getArg! 2))
  if let some (mx, a, b) := maxOp? env ``Int64 e then
    return .bin (if mx then "max" else "min") (← reifyI env x a) (← reifyI env x b)
  none

/-- Wrapping expression on the unsigned type `ty` over one value. -/
partial def reifyU (env : Environment) (ty : Name) (x : Expr) (e : Expr) : Option SE := do
  if e == x then return .x
  if let some v := uLit? env ty e then return .lit v
  let (op, a, b) ← binOp? env ty e
  guard (op ∈ ["+", "-", "*", "&", "|", "^"])
  return .bin op (← reifyU env ty x a) (← reifyU env ty x b)

/-! ## Rules -/

/-- The user chose other compiled code for `g`: leave it alone. -/
def overridden (env : Environment) (g : Name) : Bool :=
  (Compiler.getImplementedBy? env g).isSome || isExtern env g || (Compiler.CSimp.ext.getState env).map.contains g

/-- What a rule hands to the driver, over the parameters of `f`. -/
structure Hit where
  rule : String
  /-- closed Lean term: the kernel's reference meaning -/
  spec : Expr
  /-- which arguments of the kernel are borrowed objects -/
  specArgs : Array Expr
  /-- run-time assumption, `none` when unconditional -/
  guard? : Option Expr
  /-- proof of `body = spec specArgs`, under a hypothesis when there is a run-time assumption -/
  proof : Expr
  /-- C text of the kernel for a symbol name -/
  code : Option (String → String)

/-! ### Proofs -/

/-- A theorem of the prelude, as syntax. -/
def lem (n : String) : Term := mkCIdent (`LNE1 ++ n.toName)

/-- Elaborate a proof of `goal`; throws when it fails. The user's `open`s and namespace play no part. -/
def prove (goal : Expr) (stx : TermElabM Term) : MetaM Expr :=
  withTheReader Core.Context ({ · with currNamespace := .anonymous, openDecls := [] }) do
    let e ← (Term.withoutErrToSorry do
      let stx ← stx
      let e ← Term.elabTermEnsuringType stx goal
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e).run'
    if e.hasSorry || e.hasMVar then throwError "no proof of{indentExpr goal}"
    return e

def lamN (xs : Array Expr) (goal : Expr) (stx : TermElabM Term) : MetaM Expr := do
  mkLambdaFVars xs (← prove goal stx)

/-- `cond ↔ (x = y)`, however the test was written. -/
def iffTac : TermElabM Term :=
  `(by first
    | with_reducible exact Iff.rfl | with_reducible exact eq_comm | with_reducible exact beq_iff_eq
    | with_reducible exact Iff.trans beq_iff_eq eq_comm)

/-- `m = if x > y then x else y` (or `<`), however the maximum was written. -/
def maxTac (isMax : Bool) : TermElabM Term := do
  let l := fun k => lem (if isMax then s!"max_{k}" else s!"min_{k}")
  `(by first
    | with_reducible rfl | with_reducible exact $(l "a") _ _ | with_reducible exact $(l "b") _ _
    | with_reducible exact $(l "c") _ _ | with_reducible exact $(l "d") _ _ | with_reducible exact $(l "e") _ _)

/-- `In lo hi e` for the expression `e` that `se` was read from. -/
partial def rangeProof (se : SE) : TermElabM Term := do
  let some (lo, hi) := se.interval (-(2^31)) (2^31 - 1) (2^62) | throwError "no interval"
  let int (v : Int) : TermElabM Term := if v < 0 then `(-$(quote v.natAbs)) else `($(quote v.toNat))
  let t ← match se with
    | .x => `($(lem "in_x") _)
    | .lit _ => `((by decide : _ ∧ _))
    | .bin op a b => do
      let pa ← rangeProof a
      let pb ← rangeProof b
      match op with
      | "+" => `($(lem "in_add") $pa $pb (by decide) (by decide) (by decide) (by decide))
      | "*" => `($(lem "in_mul") $pa $pb (by decide) (by decide) (by decide) (by decide))
      | "-" => `(by first
          | exact $(lem "in_sub") $pa $pb (by decide) (by decide) (by decide) (by decide)
          | exact $(lem "in_neg") (x := 0) $pa $pb (by decide) (by decide) (by decide) (by decide) (by decide))
      | "max" => `($(lem "in_max") $(← maxTac true) $pa $pb (by decide) (by decide))
      | "min" => `($(lem "in_min") $(← maxTac false) $pa $pb (by decide) (by decide))
      | _ => throwError "no range lemma for {op}"
  `((show $(lem "In") $(← int lo) $(← int hi) _ from $t))

def unfoldApp (e : Expr) : MetaM (Option Expr) := do
  let .const g us := e.getAppFn | return none
  let env ← getEnv
  if (env.getModuleIdxFor? g).isSome || overridden env g then return none
  let some thm ← getUnfoldEqnFor? g (nonRec := true) | return none
  let ty ← instantiateForall ((← getConstInfo thm).instantiateTypeLevelParams us) e.getAppArgs
  let some (_, _, rhs) := ty.eq? | return none
  return some (← norm rhs)

/-- `fold i < a.size, b ↦ go a i c b` with `go a j s b = if j < a.size then go a (j + 1) s1 b1 else b`,
arguments of `go` in any order. The summary has type `S`, the elements type `α`. -/
structure Seg where
  a : Expr
  α : Name
  S : Name
  c : Expr
  b0 : Expr
  /-- `go` as a function of `j s b`, and its unfolding equation -/
  G : Expr
  E : Expr
  /-- parameters of the equation, and the two updates -/
  pa : Expr
  pj : Expr
  ps : Expr
  pb : Expr
  s1 : Expr
  b1 : Expr

def withSeg (e : Expr) (k : Fold → Seg → MetaM (Option Hit)) : MetaM (Option Hit) := withFold e fun o => do
  let env ← getEnv
  let some a := sizeOf? o.n | return none
  let .app (.const ``Array _) (.const α _) := (← inferType a) | return none
  let .const S _ := (← inferType o.init) | return none
  let .const g us := o.body.getAppFn | return none
  let args := o.body.getAppArgs
  let some ja := args.findIdx? (· == o.i) | return none
  let some ba := args.findIdx? (· == o.acc) | return none
  let some aa := args.findIdx? (· == a) | return none
  let some sa := (Array.range args.size).find? (fun q => q != ja && q != ba && q != aa) | return none
  unless args.size == 4 && freeOf args[sa]! [o.i, o.h, o.acc] do return none
  if (env.getModuleIdxFor? g).isSome || overridden env g then return none
  let some thm ← getUnfoldEqnFor? g (nonRec := true) | return none
  forallTelescope ((← getConstInfo thm).instantiateTypeLevelParams us) fun ps eq => do
    unless ps.size == 4 do return none
    let some (_, lhs, rhs) := eq.eq? | return none
    unless lhs == mkAppN (.const g us) ps do return none
    unless (← inferType ps[sa]!).isConstOf S && (← inferType ps[ba]!).isConstOf S do return none
    let rhs ← norm rhs
    let (pa, pj, pb) := (ps[aa]!, ps[ja]!, ps[ba]!)
    unless rhs.isAppOfArity ``dite 5 do return none
    let some (hi, lo, true) := gtOp? env ``Nat (rhs.getArg! 1) | return none
    unless lo == pj && sizeOf? hi == some pa do return none
    let lam1 (e : Expr) : MetaM (Option Expr) := lambdaTelescope e fun hs b => do
      return if hs.size == 1 then some (b.replaceFVar hs[0]! (mkConst ``True.intro)) else none
    let some f ← lam1 (rhs.getArg! 4) | return none
    unless f == pb do return none
    let some t ← lam1 (rhs.getArg! 3) | return none
    unless t.getAppFn == .const g us && t.getAppNumArgs == 4 do return none
    let ta := t.getAppArgs
    unless ta[aa]! == pa do return none
    let some ("+", j0, one) := binOp? env ``Nat ta[ja]! | return none
    unless j0 == pj && natLit? one == some 1 do return none
    let sty := mkConst S
    let (G, E) ← withLocalDeclD `j (mkConst ``Nat) fun j => withLocalDeclD `s sty fun s => withLocalDeclD `b sty fun b => do
      let app (h : Name) := mkAppN (.const h us) (((args.set! ja j).set! sa s).set! ba b)
      return (← mkLambdaFVars #[j, s, b] (app g), ← mkLambdaFVars #[j, s, b] (app thm))
    k o { a, α, S, c := args[sa]!, b0 := o.init, G, E, pa, pj, ps := ps[sa]!, pb, s1 := ta[sa]!, b1 := ta[ba]! }

/-- Best running sum over all starts and ends: `max`/`min` of `Int64` sums that provably do not wrap. -/
def ruleSegments (e : Expr) : MetaM (Option Hit) := withSeg e fun o q => do
    let env ← getEnv
    unless q.α == ``Int32 && q.S == ``Int64 do return none
    let some b0 := intLit? env ``Int64 q.b0 | return none
    let some c := intLit? env ``Int64 q.c | return none
    let (a, pa, pj, ps', pb, s1) := (q.a, q.pa, q.pj, q.ps, q.pb, q.s1)
    let some (isMax, u, v) := maxOp? env ``Int64 q.b1 | return none
    unless (u == s1 && v == pb) || (u == pb && v == s1) do return none
    let some ("+", l, r) := binOp? env ``Int64 s1 | return none
    let some el := (if l == ps' then some r else if r == ps' then some l else none) | return none
    withLocalDeclD `x (mkConst ``Int32) fun x => do
      let el := abstractElem env pa pj x el
      unless freeOf el [pa, pj, ps', pb] do return none
      let some se := reifyI env x el | return none
      -- No wrap-around for up to `len` elements, and the empty segment changes nothing.
      let some (lo, hi) := se.interval (-(2^31)) (2^31 - 1) (2^62) | return none
      let big := max 1 (max lo.natAbs hi.natAbs)
      let len := min (2^30) (2^61 / big)
      unless big ≤ 2^40 && c.natAbs ≤ 2^61 && b0.natAbs ≤ 2^61 do return none
      unless (if isMax then b0 ≥ c else b0 ≤ c) do return none
      let elLam ← mkLambdaFVars #[x] el
      let spec ← mkAppM (if isMax then `LNE1.segMax else `LNE1.segMin) #[elLam, q.c, o.init]
      let guard := mkNatLE o.n (mkNatLit len)
      let goal ← mkEq e (mkApp spec a)
      let proof ← withLocalDeclD `small guard fun small => do
        lamN #[small] goal do
          let (G, E) := (← Term.exprToSyntax q.G, ← Term.exprToSyntax q.E)
          let max ← maxTac isMax
          let best ← if isMax then `(fun z => (if z > b then z else b)) else `(fun z => (if z < b then z else b))
          `($(lem (if isMax then "segmentsMax_eq" else "segmentsMin_eq")) $(← Term.exprToSyntax elLam) _ _ $(quote big) $(quote len)
            (fun x => $(lem "in_abs") $(← rangeProof se) (by decide) (by decide)) (by decide) (by decide) (by decide) _
            $(← Term.exprToSyntax small) $G
            (fun j s b h => Eq.trans ($E j s b) (Eq.trans (dite_eq_left h) (by
              have key : ∀ (s1 s2 b1 b2 : Int64), s1 = s2 → b1 = b2 → $G (j + 1) s1 b1 = $G (j + 1) s2 b2 := by
                intro _ _ _ _ h1 h2; rw [h1, h2]
              first
                | (refine key _ _ _ _ (by with_reducible rfl) ?_
                   exact $max)
                | (refine key _ _ _ _ (Int64.add_comm _ _) ?_
                   refine Eq.trans ?_ (congrArg $best (Int64.add_comm _ _))
                   exact $max))))
            (fun j s b h => Eq.trans ($E j s b) (dite_eq_right h)))
      return some { rule := "segments", spec, specArgs := #[a], guard? := some guard, proof
                    code := some (segmentsC se isMax c b0) }

/-- `op a b` on `S`, however written: the name used in the prelude. -/
def opOf? (env : Environment) (S : Name) (e : Expr) : Option (String × Expr × Expr) :=
  match maxOp? env S e with
  | some (isMax, a, b) => some (if isMax then "max" else "min", a, b)
  | none => do
    let (o, a, b) ← binOp? env S e
    let o ← [("+", "add"), ("*", "mul"), ("&", "and"), ("|", "or"), ("^", "xor")].lookup o
    return (o, a, b)

/-- Only arithmetic of `Init` on machine integers: no effect, no panic, nothing the user could override. -/
def scalarOnly (env : Environment) (e : Expr) : Bool :=
  instOk env e && e.getUsedConstants.all fun c =>
    c.getRoot ∈ [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Int8, ``Int16, ``Int32, ``Int64, ``OfNat, ``HAdd, ``HSub,
      ``HMul, ``HAnd, ``HOr, ``HXor, ``Complement, ``Neg, ``ite, `GT, `GE, ``LT, ``LE, ``Eq, ``Max, ``Min] ||
    (c.isAtomic && c.toString.startsWith "inst")

/-- Any summary `s ← mul s (e x)` combined over all segments by an `op` that `mul` distributes over:
one pass that keeps the combined summary of the segments still open. The output is a Lean term only. -/
def ruleSummary (e : Expr) : MetaM (Option Hit) := withSeg e fun o q => do
  let env ← getEnv
  let S := q.S
  let some (op, u, v) := opOf? env S q.b1 | return none
  unless (u == q.s1 && v == q.pb) || (u == q.pb && v == q.s1) do return none
  let some (mul, l, r) := opOf? env S q.s1 | return none
  let law := s!"{op}_{mul}_{S}"
  unless env.contains (`LNE1 ++ law.toName) do return none
  let some el := (if l == q.ps then some r else if r == q.ps then some l else none) | return none
  withLocalDeclD `x (mkConst q.α) fun x => do
    let el := abstractElem env q.pa q.pj x el
    unless freeOf el [q.pa, q.pj, q.ps, q.pb] && !(el.hasAnyFVar (· != x.fvarId!)) && scalarOnly env el do return none
    let opE (n : String) := mkConst (`LNE1 ++ s!"{n}_{S}".toName)
    let elLam ← mkLambdaFVars #[x] el
    let closed := !q.c.hasFVar && !q.b0.hasFVar
    let pre ← mkAppM `LNE1.segAny #[opE op, opE mul, elLam]
    let (spec, specArgs) := if closed then (mkApp2 pre q.c q.b0, #[q.a]) else (pre, #[q.c, q.b0, q.a])
    let guard := mkNatLE o.n (mkNatLit (2^31))
    let proof ← withLocalDeclD `small guard fun small => do lamN #[small] (← mkEq e (mkAppN spec specArgs)) do
      let (G, E) := (← Term.exprToSyntax q.G, ← Term.exprToSyntax q.E)
      let lin := lem s!"lin_{S}"
      -- `t = n a b`, however `t` was written
      let same (n : String) : TermElabM Term := do
        if n == "max" || n == "min" then
          let f := lem (if n == "max" then "mx_forms" else "mn_forms")
          `(by first
            | with_reducible_and_instances exact ($f $lin _ _).1.symm | with_reducible_and_instances exact ($f $lin _ _).2.1.symm
            | with_reducible_and_instances exact ($f $lin _ _).2.2.1.symm | with_reducible_and_instances exact ($f $lin _ _).2.2.2.1.symm
            | with_reducible_and_instances exact ($f $lin _ _).2.2.2.2.symm)
        else
          `(by first | with_reducible rfl | with_reducible exact $(mkCIdent (S ++ (n ++ "_comm").toName)) _ _)
      `($(lem "segAny_eq") _ _ $(lem law) $(← Term.exprToSyntax elLam) _ _ _
        (Nat.lt_of_le_of_lt $(← Term.exprToSyntax small) (by decide)) $G
        (fun j s b h => Eq.trans ($E j s b) (Eq.trans (dite_eq_left h) (by
          have key : ∀ (s1 s2 b1 : $(mkCIdent S)), s1 = s2 → b1 = $(← Term.exprToSyntax (opE op)) b s1 →
              $G (j + 1) s1 b1 = $G (j + 1) s2 ($(← Term.exprToSyntax (opE op)) b s2) := by
            intro _ _ _ h1 h2; rw [h2, h1]
          exact key _ _ _ $(← same mul) $(← same op))))
        (fun j s b h => Eq.trans ($E j s b) (dite_eq_right h)))
    return some { rule := "summary", spec, specArgs, guard? := some guard, proof, code := none }

/-- Sum over the divisors of `n` by trial division. -/
def ruleDivisors (e : Expr) : MetaM (Option Hit) := withFold e fun o => do
  let env ← getEnv
  unless o.n.isAppOfArity ``UInt64.toNat 1 do return none
  let n := o.n.getArg! 0
  unless o.body.isAppOfArity ``ite 5 && o.body.getArg! 4 == o.acc do return none
  let some (m, z) := eqOp? env ``UInt64 (o.body.getArg! 1) | return none
  unless intLit? env ``UInt64 z == some 0 do return none
  let some ("%", n', d) := binOp? env ``UInt64 m | return none
  unless n' == n do return none
  let some ("+", d0, one) := binOp? env ``UInt64 d | return none
  unless intLit? env ``UInt64 one == some 1 && d0.isAppOfArity ``Nat.toUInt64 1 && d0.getArg! 0 == o.i do return none
  let some (op, l, r) := binOp? env ``UInt64 (o.body.getArg! 3) | return none
  unless op ∈ ["+", "^", "|", "&", "*"] do return none
  let some g := (if l == o.acc then some r else if r == o.acc then some l else none) | return none
  let some init := uLit? env ``UInt64 o.init | return none
  withLocalDeclD `d (mkConst ``UInt64) fun x => do
    let g := g.replace fun s => if s == d then some x else none
    let some se := reifyU env ``UInt64 x g | return none
    unless freeOf g [o.i, o.h, o.acc] do return none
    let opLam ← withLocalDeclD `a (mkConst ``UInt64) fun a => withLocalDeclD `b (mkConst ``UInt64) fun b => do
      mkLambdaFVars #[a, b] (mkAppN (o.body.getArg! 3).getAppFn
        ((o.body.getArg! 3).getAppArgs.extract 0 4 ++ #[a, b]))
    let spec ← mkAppM `LNE1.divPairs #[opLam, ← mkLambdaFVars #[x] g, o.init]
    let (as, cm) := match op with
      | "+" => (``UInt64.add_assoc, ``UInt64.add_comm)
      | "*" => (``UInt64.mul_assoc, ``UInt64.mul_comm)
      | "^" => (``UInt64.xor_assoc, ``UInt64.xor_comm)
      | "|" => (``UInt64.or_assoc, ``UInt64.or_comm)
      | _ => (``UInt64.and_assoc, ``UInt64.and_comm)
    let proof ← prove (← mkEq e (mkApp spec n)) do
      `(Eq.trans
        ($(lem "fold_glue") _ _ _ _ fun i hi c => $(lem "ite_glue") $(← iffTac)
          (by first | with_reducible rfl | exact $(mkCIdent cm) _ _) rfl)
        ($(lem "divisors_eq") $(← Term.exprToSyntax opLam)
          ($(lem "rc_of") _ (fun a b c => $(mkCIdent as) a b c) (fun a b => $(mkCIdent cm) a b))
          $(← Term.exprToSyntax (← mkLambdaFVars #[x] g)) _ _))
    return some { rule := "divisors", spec, specArgs := #[n], guard? := none, proof
                  code := some (divisorsC se op init) }

/-- `map` over the keys `0 ≤ b < k` of a count of the bytes equal to the key. -/
def ruleCounts (e : Expr) : MetaM (Option Hit) := do
  let env ← getEnv
  unless e.isAppOfArity ``Array.map 4 do return none
  let rg := e.getArg! 3
  unless rg.isAppOfArity ``Array.range 1 do return none
  let k := rg.getArg! 0
  lambdaTelescope (e.getArg! 2) fun bs body => do
    unless bs.size == 1 do return none
    let b := bs[0]!
    let mut body ← norm body
    unless body.isAppOf ``Nat.fold do
      let some b' ← unfoldApp body | return none
      body := b'
    withFold body fun o => do
      let some a := sizeOf? o.n | return none
      unless (← inferType a).isConstOf ``ByteArray && freeOf a [b] do return none
      unless o.body.isAppOfArity ``ite 5 && o.body.getArg! 4 == o.acc do return none
      let some (p, q) := eqOp? env ``UInt8 (o.body.getArg! 1) | return none
      let conv := mkApp (mkConst ``Nat.toUInt8) b
      let some key := (if q == conv then some p else if p == conv then some q else none) | return none
      let some ("+", l, r) := binOp? env ``UInt32 (o.body.getArg! 3) | return none
      let some w := (if l == o.acc then some r else if r == o.acc then some l else none) | return none
      let some wv := uLit? env ``UInt32 w | return none
      let some z := uLit? env ``UInt32 o.init | return none
      withLocalDeclD `x (mkConst ``UInt8) fun x => do
        let key := abstractElem env a o.i x key
        let some se := reifyU env ``UInt8 x key | return none
        unless freeOf key [b, o.i, o.h, o.acc] do return none
        let spec ← mkAppM `LNE1.tableMap #[← mkLambdaFVars #[x] key, ← mkLambdaFVars #[x] w, o.init,
          mkConst ``Nat.toUInt8]
        let guard := mkNatLE (← mkAppM ``ByteArray.size #[a]) (mkNatLit (2^31))
        let proof ← withLocalDeclD `small guard fun small => do lamN #[small] (← mkEq e (mkApp2 spec k a)) do
          `($(lem "counts_eq") $(← Term.exprToSyntax (← mkLambdaFVars #[x] key)) $(← Term.exprToSyntax (← mkLambdaFVars #[x] w)) _ _ _ _
            (Nat.lt_of_le_of_lt $(← Term.exprToSyntax small) (by decide)) _ (fun b => $(lem "fold_glue") _ _ _ _ fun i hi c => $(lem "ite_glue") $(← iffTac)
              (by first | with_reducible rfl | exact UInt32.add_comm _ _) rfl))
        return some { rule := "counts", spec, specArgs := #[k, a], guard? := some guard, proof
                      code := some (countsC se wv z) }

/-- A proof that `keys` is sorted, from the parameters of `f` or the fields of a structure parameter. -/
def findSorted (ps : Array Expr) (keys : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let mut cands : Array Expr := ps
  for p in ps do
    let t ← whnfR (← inferType p)
    if let .const s us := t.getAppFn then
      if let some info := getStructureInfo? env s then
        for f in info.fieldInfo do
          cands := cands.push (mkApp (mkAppN (.const f.projFn us) t.getAppArgs) p)
  for p in cands do
    let t ← inferType p
    if ← isProp t then
      for s in [`LNE1.Sorted, `LNE1.SortedLt, `LNE1.SortedPair] do
        let some want ← unfoldDefinition? (← mkAppM s #[keys]) | continue
        if ← withReducibleAndInstances (isDefEq (← norm t) (← norm want)) then return some (← mkAppM (s ++ `pair) #[p])
  return none

/-- First index of a sorted array that passes `keys[i] ≥ q` or `keys[i] > q`, for each query. -/
def ruleFirstIndex (ps : Array Expr) (e : Expr) : MetaM (Option Hit) := do
  let env ← getEnv
  let arrU32 := mkApp (mkConst ``Array [.zero]) (mkConst ``UInt32)
  unless e.isAppOfArity ``Array.map 4 do return none
  let queries := e.getArg! 3
  unless (← whnfR (← inferType queries)) == arrU32 do return none
  lambdaTelescope (e.getArg! 2) fun qs body => do
    unless qs.size == 1 do return none
    let q := qs[0]!
    let body ← norm body
    unless body.isAppOfArity ``Nat.toUInt32 1 do return none
    let call := body.getArg! 0
    let .const g us := call.getAppFn | return none
    let args := call.getAppArgs
    unless args.size == 3 && (env.getModuleIdxFor? g).isNone && !overridden env g do return none
    let some qa := args.findIdx? (· == q) | return none
    let some ia := args.findIdx? (natLit? · == some 0) | return none
    let some ka := (Array.range 3).find? (fun p => p != qa && p != ia) | return none
    let keys := args[ka]!
    unless freeOf keys [q] && (← whnfR (← inferType keys)) == arrU32 do return none
    let some thm ← getUnfoldEqnFor? g (nonRec := true) | return none
    let strict? ← forallTelescope ((← getConstInfo thm).instantiateTypeLevelParams us) fun xs eq => do
      unless xs.size == 3 do return none
      let some (_, lhs, rhs) := eq.eq? | return none
      unless lhs == mkAppN (.const g us) xs do return none
      let rhs ← norm rhs
      let (pk, pi, pq) := (xs[ka]!, xs[ia]!, xs[qa]!)
      unless rhs.isAppOfArity ``dite 5 do return none
      let some (hi, lo, true) := gtOp? env ``Nat (rhs.getArg! 1) | return none
      unless lo == pi && sizeOf? hi == some pk do return none
      let f ← lambdaTelescope (rhs.getArg! 4) fun hs b => return if hs.size == 1 then b else default
      unless sizeOf? f == some pk do return none
      lambdaTelescope (rhs.getArg! 3) fun hs t => do
        unless hs.size == 1 && t.isAppOfArity ``ite 5 do return none
        unless t.getArg! 3 == pi do return none
        let next := t.getArg! 4
        unless next.getAppFn == .const g us && next.getAppNumArgs == 3 do return none
        let na := next.getAppArgs
        unless na[ka]! == pk && na[qa]! == pq do return none
        let some ("+", i0, one) := binOp? env ``Nat na[ia]! | return none
        unless i0 == pi && natLit? one == some 1 do return none
        let some (big, small, strict) := gtOp? env ``UInt32 (t.getArg! 1) | return none
        unless small == pq do return none
        withLocalDeclD `x (mkConst ``UInt32) fun x => do
          unless abstractElem env pk pi x big == x do return none
          return some strict
    let some strict := strict? | return none
    let some sorted ← findSorted ps keys | return none
    let spec ← mkAppM `LNE1.bisectMap #[mkConst (if strict then `LNE1.gtQ else `LNE1.geQ)]
    let at_ (h : Name) : MetaM Expr := withLocalDeclD `i (mkConst ``Nat) fun i => do
      mkLambdaFVars #[q, i] (mkAppN (.const h us) (args.set! ia i))
    let mono := lem (if strict then "gtQ_mono" else "geQ_mono")
    let guard := mkNatLE (← mkAppM ``Array.size #[keys]) (mkNatLit (2^31))
    let proof ← withLocalDeclD `small guard fun small => do lamN #[small] (← mkEq e (mkApp2 spec keys queries)) do
      let (G, E) := (← Term.exprToSyntax (← at_ g), ← Term.exprToSyntax (← at_ thm))
      `(congrArg (fun F => Array.map F $(← Term.exprToSyntax queries)) (funext fun q =>
        ($(lem "firstIndex_eq") $(← Term.exprToSyntax keys) _
          (Nat.lt_of_le_of_lt $(← Term.exprToSyntax small) (by decide)) ($mono $(← Term.exprToSyntax sorted) q) ($G q)
          (fun i h ht => Eq.trans ($E q i) (Eq.trans (dite_eq_left h) (ite_eq_left (of_decide_eq_true ht))))
          (fun i h ht => Eq.trans ($E q i) (Eq.trans (dite_eq_left h) (ite_eq_right (of_decide_eq_false ht))))
          (fun i h => Eq.trans ($E q i) (dite_eq_right h)))))
    return some { rule := "first-index", spec, specArgs := #[keys, queries], guard? := some guard, proof
                  code := some (firstIndexC strict) }

/-! ## Driver -/

structure Config where
  /-- `false`: compile the Lean reference definitions instead of the generated C (differential tests). -/
  kernels : Bool := true
  cpu : Option String := none

structure State where
  next : Nat := 0
  code : String := ""

def Config.fromEnv? : IO (Option Config) := do
  unless (← IO.getEnv "LEAN_NATIVE_E1") == some "1" do return none
  return some { kernels := (← IO.getEnv "LEAN_NATIVE_E1_KERNELS") != some "off"
                cpu := ← IO.getEnv "LEAN_NATIVE_TARGET_CPU" }

def match? (f : Name) : MetaM (Option (Hit × Array Expr × Expr)) := do
  let some (.defnInfo info) := (← getEnv).find? f | return none
  unless info.levelParams.isEmpty && info.safety == .safe && !overridden (← getEnv) f do return none
  let v ← norm info.value
  lambdaTelescope v fun ps b => do
    let hit? ← (do
      for r in [ruleSegments, ruleSummary, ruleDivisors, ruleCounts, ruleFirstIndex ps] do
        if let some h ← r b then return some h
      return none)
    let some h := hit? | return none
    -- close over `f`'s parameters
    let guard? ← h.guard?.mapM (mkLambdaFVars ps ·)
    let args ← h.specArgs.mapM (mkLambdaFVars ps ·)
    return some ({ h with guard?, specArgs := args, proof := ← mkLambdaFVars ps h.proof }, ps.map (fun _ => default), default)

def addDef (cfg : Config) (name : Name) (value : Expr) (extern? : Option String) (borrow : Bool) : MetaM Unit := do
  let mut type ← inferType value
  if borrow then
    type ← forallTelescope type fun xs r => do
      let mut out := r
      for x in xs.reverse do
        let t ← inferType x
        let t' := if t.isAppOf ``Array || t.isConstOf ``ByteArray || t.isConstOf ``Nat then markBorrowed t else t
        out := .forallE (← x.fvarId!.getUserName) t' (out.abstract #[x]) .default
      return out
  addDecl <| .defnDecl
    { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  if let some sym := extern? then
    let stx ← `(Parser.Term.attrInstance| extern $(quote sym):str)
    Attribute.add name `extern stx.raw[1]
  else if borrow then
    Attribute.add name `noinline (← `(Parser.Term.attrInstance| noinline)).raw[1]
  compileDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- Try all rules on `f`; on a match add the new definitions and redirect later uses of `f`. -/
def rewriteDef (cfg : Config) (st : State) (f : Name) : MetaM State := do
  let some (h, _, _) ← match? f | return st
  let base := `LNE1 ++ .mkSimple s!"r{st.next}"
  let sym := s!"lean_native_e1_k{st.next}"
  let spec ← if h.specArgs.size > 0 then etaExpand h.spec else pure h.spec
  addDef cfg (base ++ `kernel) spec (if cfg.kernels && h.code.isSome then some sym else none) true
  let info ← getConstInfo f
  let impl ← lambdaTelescope (← norm info.value!) fun ps _ => do
    let k ← mkAppOptM (base ++ `kernel) (h.specArgs.map fun a => some (a.beta ps))
    let b ← match h.guard? with
      | none => pure k
      | some g =>
        let p := g.beta ps
        let dec := mkApp2 (mkConst ``Nat.decLe) (p.getArg! 2) (p.getArg! 3)
        mkAppOptM ``ite #[none, some p, some dec, some k, some (mkAppN (mkConst f) ps)]
    mkLambdaFVars ps b
  addDef cfg (base ++ `impl) impl none false
  let value ← lambdaTelescope impl fun ps _ => do
    let mut pr := h.proof.beta ps
    let lhs := mkAppN (mkConst f) ps
    if h.guard?.isSome then
      pr ← mkAppOptM `LNE1.guard_eq #[none, none, none, lhs, none, some pr]
    pr ← mkExpectedTypeHint pr (← mkEq lhs (mkAppN (mkConst (base ++ `impl)) ps))
    ps.foldrM (init := pr) fun x pr => do mkFunExt (← mkLambdaFVars #[x] pr)
  let eqn := base ++ `eq
  addDecl <| .thmDecl { name := eqn, levelParams := [], type := ← mkEq (mkConst f) (mkConst (base ++ `impl)), value }
  -- The user's `f` may itself rest on `sorry` or on other axioms: then nothing was proved.
  let axioms ← collectAxioms eqn
  unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
    throwError "the proof depends on {axioms}"
  Compiler.CSimp.add eqn .global
  IO.eprintln s!"[lean-native] E1 rule '{h.rule}' rewrote {f}; {eqn} : @{f} = @{base ++ `impl} checked, axioms {axioms}"
  return { next := st.next + 1, code := st.code ++ (h.code.map (· sym)).getD "" }

def runMeta {α} (x : MetaM α) : Frontend.FrontendM α :=
  Frontend.runCommandElabM (Command.liftTermElabM x)

/-- Names of new local definitions, oldest first. -/
def newDefs (old new : Environment) : Array Name :=
  let r := new.constants.foldStage2 (s := (#[] : Array Name)) fun acc n c =>
    match c with
    | .defnInfo _ => if old.constants.map₂.contains n || n.isInternal then acc else acc.push n
    | _ => acc
  r.qsort (fun a b => a.toString < b.toString)

/-- One command. `Frontend.processCommand` alone loses errors: `elabCommandTopLevel` empties the message log, parser
messages included, at the start of each command. So parse here, and return every message of this command. -/
def step : Frontend.FrontendM (Bool × MessageLog) := do
  Frontend.updateCmdPos
  let cs ← Frontend.getCommandState
  let scope := cs.scopes.head!
  let pmctx := { env := cs.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, parseMsgs) := Parser.parseCommand (← Frontend.getInputContext) pmctx (← Frontend.getParserState) {}
  Frontend.setParserState ps
  Frontend.setCommandState { cs with messages := {}, snapshotTasks := #[] }
  Frontend.elabCommandAtFrontend cmd
  let cs ← Frontend.getCommandState
  let mut msgs := parseMsgs ++ cs.messages
  for t in cs.snapshotTasks do
    for snap in t.get.getAll do msgs := msgs ++ snap.diagnostics.msgLog
  Frontend.setCommandState { cs with messages := {}, snapshotTasks := #[] }
  return (Parser.isTerminalCommand cmd, msgs)

partial def steps (msgs : MessageLog := {}) : Frontend.FrontendM MessageLog := do
  let (done, m) ← step
  if done then return msgs ++ m else steps (msgs ++ m)

/-- Elaborate the reference definitions; `false` (rules off) if the program's imports do not support them. -/
def addPrelude : Frontend.FrontendM Bool := do
  let s ← get
  let (msgs, s2) ← (steps {} { inputCtx := Parser.mkInputContext (preludeSource ++ preludeProofs) "<LNE1>" }).run
    { s with parserState := {}, cmdPos := 0 }
  if msgs.hasErrors then return false
  Frontend.setCommandState { s2.commandState with scopes := s.commandState.scopes, messages := s.commandState.messages }
  return true

partial def loop (cfg : Config) (st : State) (msgs : MessageLog) : Frontend.FrontendM (State × MessageLog) := do
  let old := (← Frontend.getCommandState).env
  let (done, m) ← step
  let cs ← Frontend.getCommandState
  let mut st := st
  let msgs := msgs ++ m
  unless msgs.hasErrors do
    for d in newDefs old cs.env do
      let saved ← get
      -- A rule that fails half way leaves the program as it was.
      match ← runMeta (tryCatchRuntimeEx (Except.ok <$> rewriteDef cfg st d) fun e => return Except.error (← (← addMessageContext e.toMessageData).toString)) with
      | .ok st' => st := st'
      | .error msg =>
        set saved
        IO.eprintln s!"[lean-native] E1 rule on {d} abandoned: {msg}"
  if done then return (st, msgs) else loop cfg st msgs

/-- Elaborate `src` with the rules on. Returns the environment and the C text of the generated kernels. -/
def elaborate (cfg : Config) (src fileName : String) (modName : Name) : IO (Option Environment × String) := do
  let inputCtx := Parser.mkInputContext src fileName
  let (header, ps, msgs) ← Parser.parseHeader inputCtx
  let opts : Options := Elab.async.set {} false
  let (env, msgs) ← processHeader header opts msgs inputCtx
  let env := env.setMainModule modName
  let cs := Command.mkState env msgs opts
  let start : Frontend.FrontendM (State × MessageLog) := do
    if ← addPrelude then loop cfg {} msgs else return ({}, ← steps msgs)
  let ((st, msgs), s) ← start.run { inputCtx } |>.run { commandState := cs, parserState := ps, cmdPos := ps.pos }
  let mut bad := false
  for m in msgs.toList do
    if m.severity == .error then bad := true
    IO.eprint (← m.toString)
  if bad then return (none, "")
  return (some s.commandState.env, if st.code.isEmpty || !cfg.kernels then "" else wrapC cfg.cpu st.code)

end LeanNative.Driver.AlgoRules
