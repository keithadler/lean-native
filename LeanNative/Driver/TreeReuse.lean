import LeanNative.Driver.TreeFusion

/-!
# Structural maps in place

Stock Lean compiles a structural map `f : T → T` (see `TreeFusion`) into code that takes every cell apart and builds it again,
testing twice per cell whether the memory can be reused, and that writes all fields, changed or not. If the cell has a
single owner, the same can be done by walking over the tree:

* `f x`      if `x` is shared: `f._stock x`, the code stock Lean generated. Otherwise `f._walk x`, and the result is `x`.
* `f._walk x`, for a cell `x` with a single owner: overwrite the changed data; for every subterm, if it is shared store
  `f._stock` of it, otherwise store it if it moves, and walk it. The last subterm is a loop. Constructors that are
  treated alike are not told apart.

What `f` does to each constructor is proved: `f._arm_k : ∀ ys, f (C ys) = C (f y_π(i)) … (f._data y …)`, by the kernel. That
the compiled code implements these equations is not: like stock Lean's own reuse of memory it rests on reference counts. The
fact used is the one stock Lean uses, that a cell with count 1 that is reached through cells with count 1 from an owned
reference has no other user. New is only that `f._walk` writes to the cell of a parameter that is marked borrowed.
`experiments/e8/Heap.lean` proves the walk correct in a small model of the heap, for one type and one map, with ownership
assumed instead of counts; it says nothing about the code generated here.
The code only uses instructions and printed forms that stock Lean generates as well.
-/

open Lean Meta Compiler.LCNF

namespace LeanNative.Driver.TreeReuse

/-- A changed data field: `x[offset] := helper (fields at reads)`. -/
structure Write where
  helper : Name
  /-- `(n, offset, type)`, as in `sproj` -/
  reads : Array (Nat × Nat × Expr)
  target : Nat × Nat × Expr
  deriving BEq, Inhabited

structure CtorPlan where
  info : CtorInfo
  writes : Array Write
  /-- object field `i` becomes the image of object field `j` -/
  kids : Array (Nat × Nat)
  deriving Inhabited

structure Plan where
  fn : Name
  type : Name
  ctors : Array CtorPlan
  /-- theorems, for the second kernel check -/
  thms : Array Name

/-- Describe `f` and compile its data functions. `.error none`: not a structural map. -/
def plan? (f : Name) : MetaM (Except (Option String) Plan) := do
  let some (.defnInfo info) := (← getEnv).find? f | return .error none
  if info.safety != .safe || !info.levelParams.isEmpty || isNoncomputable (← getEnv) f then return .error none
  let .forallE _ dom cod _ ← whnf info.type | return .error none
  if cod.hasLooseBVars then return .error none
  let some s ← TreeFusion.shape? dom | return .error none
  unless (← whnf cod) == s.type do return .error none
  let some m ← TreeFusion.describe? s (.const f []) (affine := false) | return .error none
  if TreeFusion.isIdentity m.arms then return .error none
  let mut helpers : Array (Expr × Name) := #[]
  let mut ctors := #[]
  let mut thms := #[]
  for arm in m.arms, eq in m.eqs, k in [0:m.arms.size] do
    let layout ← getCtorLayout arm.ctor
    let numFields := (← getConstInfoCtor arm.ctor).numFields
    unless layout.fieldInfo.size == numFields do return .error (some "unexpected layout")
    let ci := layout.ctorInfo
    let mut writes := #[]
    let mut kids := #[]
    let mut named : Array TreeFusion.Slot := #[]
    for sl in arm.slots, i in [0:numFields] do
      if layout.fieldInfo[i]! matches .spilled .. then return .error (some "a constructor has too many fields")
      match sl with
      | .sub j =>
        let (.object a _, .object b _) := (layout.fieldInfo[i]!, layout.fieldInfo[j]!) | return .error (some "unexpected layout")
        kids := kids.push (a, b)
        named := named.push sl
      | .field .keep => named := named.push sl
      | .field (.other g) =>
        let .scalar _ off ty := layout.fieldInfo[i]! | return .error (some "it changes a field that is not a machine word")
        -- a function of the data it uses
        let (used, value) ← lambdaTelescope g fun ys b => do
          let used := (Array.range ys.size).filter fun i => b.containsFVar ys[i]!.fvarId!
          return (used, ← mkLambdaFVars (used.map (ys[·]!)) b)
        let mut reads := #[]
        for u in used do
          let .scalar _ off ty := layout.fieldInfo[u]! | return .error (some "changed data depends on a field that is not a machine word")
          reads := reads.push (ci.size + ci.usize, off, ty)
        if value.hasFVar then return .error (some "changed data depends on a proof or type")
        let helper ← match helpers.find? (·.1 == value) with
          | some (_, h) => pure h
          | none =>
            let h := f ++ Name.mkSimple s!"_data{helpers.size + 1}"
            addAndCompile <| .defnDecl {
              name := h, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
            helpers := helpers.push (value, h)
            pure h
        let some d := impureExt.getState (← getEnv) |>.find? helper | return .error (some "a data function has no code")
        unless d.type == ty && d.params.map (·.type) == reads.map (·.2.2) && !d.params.isEmpty do
          return .error (some "a data function has an unexpected type in the compiler")
        writes := writes.push { helper, reads, target := (ci.size + ci.usize, off, ty) }
        let g' ← lambdaTelescope g fun ys _ => mkLambdaFVars ys (mkAppN (.const helper []) (used.map (ys[·]!)))
        named := named.push (.field (.other g'))
      | .field (.affine ..) => return .error (some "unexpected field")
    ctors := ctors.push { info := ci, writes, kids }
    -- the kernel's word for this constructor, in terms of the helpers
    let thm := f ++ Name.mkSimple s!"_arm{k + 1}"
    let type ← s.withFields arm.ctor fun ys => do mkForallFVars ys (← TreeFusion.armEq s (.const f []) { arm with slots := named } ys)
    addDecl <| .thmDecl { name := thm, levelParams := [], type, value := ← mkExpectedTypeHint eq type }
    thms := thms.push thm
  return .ok { fn := f, type := s.info.name, ctors, thms }

/-! ## Code -/

abbrev C := Code .impure

def bind (type : Expr) (value : LetValue .impure) (k : FVarId → CoreM C) : CoreM C := do
  let x ← mkFreshFVarId
  return .let { fvarId := x, binderName := `x, type, value } (← k x)

def u8 : Expr := ImpureType.uint8

def ifShared (x : FVarId) (result : Expr) (yes no : C) : CoreM C :=
  bind u8 (.isShared x) fun b =>
    return .cases <| .mk ``Bool result b #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } no,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } yes]

/-- Calls of `f` become calls of `g`. -/
partial def rename (f g : Name) (code : C) : C :=
  let go := rename f g
  match code with
  | .let l k =>
    match l.value with
    | .fap h args _ => .let (if h == f then { l with value := .fap g args } else l) (go k)
    | _ => .let l (go k)
  | .jp d k => .jp (d.updateCore d.type d.params (go d.value)) (go k)
  | .cases c => .cases (c.updateAlts (c.alts.map fun a => a.updateCode (go a.getCode)))
  | .oset x j y k _ => .oset x j y (go k)
  | .uset x j y k _ => .uset x j y (go k)
  | .sset x j o y t k _ => .sset x j o y t (go k)
  | .setTag x j k _ => .setTag x j (go k)
  | .inc x n c q k _ => .inc x n c q (go k)
  | .dec x n c q o k _ => .dec x n c q o (go k)
  | .del x k _ => .del x (go k)
  | code => code

/-- Return from `f._walk`. -/
def done : CoreM C := bind u8 (.lit (.uint8 0)) fun r => return .return r

/-- The code of `f._walk x` for one constructor. -/
partial def walkCtor (p : Plan) (obj : Expr) (stock walk : Name) (x : FVarId) (c : CtorPlan) : CoreM C :=
  data 0 #[]
where
  /-- all data is computed before any is written -/
  data (i : Nat) (vals : Array FVarId) : CoreM C := do
    if h : i < c.writes.size then
      read c.writes[i] 0 #[] fun args => bind c.writes[i].target.2.2 (.fap c.writes[i].helper (args.map .fvar)) fun v => data (i + 1) (vals.push v)
    else
      let mut k ← load
      for w in c.writes, v in vals do
        let (n, off, ty) := w.target
        k := .sset x n off v ty k
      return k
  read (w : Write) (i : Nat) (args : Array FVarId) (k : Array FVarId → CoreM C) : CoreM C := do
    if h : i < w.reads.size then
      let (n, off, ty) := w.reads[i]
      bind ty (.sproj n off x) fun a => read w (i + 1) (args.push a) k
    else k args
  /-- If subterms move, all are read before one is written; else each is read when its turn comes. -/
  load : CoreM C := do
    if c.kids.all fun (i, j) => i == j then kids 0 none else loadAll 0 #[]
  loadAll (i : Nat) (ys : Array FVarId) : CoreM C := do
    if h : i < c.kids.size then bind obj (.oproj c.kids[i].2 x) fun y => loadAll (i + 1) (ys.push y)
    else kids 0 (some ys)
  kids (n : Nat) (ys : Option (Array FVarId)) : CoreM C := do
    if h : n < c.kids.size then
      let (i, j) := c.kids[n]
      match ys with
      | some ys => kid n i j ys[n]! (kids (n + 1) (some ys))
      | none => bind obj (.oproj j x) fun y => kid n i j y (kids (n + 1) none)
    else done
  /-- field `i` of `x` becomes the image of `y`, now in field `j` -/
  kid (n i j : Nat) (y : FVarId) (rest : CoreM C) : CoreM C := do
    let last := n + 1 == c.kids.size
    let move (k : C) : C := if i == j then k else .oset x i (.fvar y) k
    let build (next : CoreM C) : CoreM C := do
      let shared ← do
        let k ← next
        bind obj (.fap stock #[.fvar y]) fun r => return .oset x i (.fvar r) k
      let own ← if last then bind u8 (.fap walk #[.fvar y]) fun r => return .return r
        else do let k ← next; bind u8 (.fap walk #[.fvar y]) fun _ => return k
      let test ← ifShared y u8 shared (move own)
      -- constants are not cells and stay as they are
      let consts := p.ctors.filter (!·.info.isRef)
      if consts.isEmpty then return test
      let alts ← consts.mapM fun c => return Alt.ctorAlt c.info (move (← next))
      return .cases <| .mk p.type u8 y (alts.push (.default test))
    if last then build rest
    else
      let j ← mkFreshFVarId
      return .jp (.mk j `next #[] u8 (← rest)) (← build (return .jmp j #[]))

/-- The names of the functions `install` adds: they exist in the compiler only. -/
def stockName (f : Name) : Name := f ++ `_stock
def walkName (f : Name) : Name := f ++ `_walk
def Plan.newNames (p : Plan) : Array Name := #[stockName p.fn, walkName p.fn]

/-- Replace the compiled code of the planned function. The new functions are returned. -/
def install (p : Plan) : CoreM (Array Name) := do
  let env ← getEnv
  let some d := impureExt.getState env |>.find? p.fn | throwError "it has no code"
  let .code code := d.value | throwError "it has no code"
  let #[x] := d.params | throwError "it does not have one argument in the compiler"
  let isObj (t : Expr) := t == ImpureType.object || t == ImpureType.tobject
  unless isObj x.type && isObj d.type && !x.borrow do throwError "it borrows its argument"
  let (stock, walk) := (stockName p.fn, walkName p.fn)
  let used ← p.newNames.anyM fun n => return env.contains n || (← getImpureSignature? n).isSome
  if used then throwError "name in use"
  let obj := x.type
  let new (d : Decl .impure) : CoreM Unit := do
    modifyEnv (impureExt.modifyState · (·.insert d.name d))
    modifyEnv (impureSigExt.addEntry · d.toSignature)
    unless d.name == p.fn do modifyEnv (recordFinalImpureDecl · d.name)
  new { d with name := stock, value := .code (rename p.fn stock code), inlineAttr? := none }
  -- one alternative for all constructors that are treated alike; the most frequent treatment is the default
  let cells := p.ctors.filter (·.info.isRef)
  let mut groups : Array (Array CtorPlan) := #[]
  for c in cells do
    match groups.findIdx? fun g => g[0]!.writes == c.writes && g[0]!.kids == c.kids with
    | some i => groups := groups.modify i (·.push c)
    | none => groups := groups.push #[c]
  let y : Param .impure := { fvarId := ← mkFreshFVarId, binderName := `x, type := obj, borrow := true }
  let codeOf (c : CtorPlan) := walkCtor p obj stock walk y.fvarId c
  let largest := groups.foldl (fun n g => max n g.size) 0
  let some main := groups.findIdx? (·.size == largest) | throwError "no constructor with fields"
  let mut alts : Array (Alt .impure) := #[]
  for g in groups, i in [0:groups.size] do
    if i != main then for c in g do alts := alts.push (.ctorAlt c.info (← codeOf c))
  let last ← codeOf groups[main]![0]!
  let body : C := if alts.isEmpty then last else .cases <| .mk p.type u8 y.fvarId (alts.push (.default last))
  new { name := walk, levelParams := [], type := u8, params := #[y], value := .code body, recursive := true, inlineAttr? := none }
  let shared ← bind d.type (.fap stock #[.fvar x.fvarId]) fun r => return .return r
  let own ← bind u8 (.fap walk #[.fvar x.fvarId]) fun _ => return .return x.fvarId
  let test ← ifShared x.fvarId d.type shared own
  let consts := p.ctors.filter (!·.info.isRef)
  let top : C := if consts.isEmpty then test else
    .cases <| .mk p.type d.type x.fvarId ((consts.map fun c => .ctorAlt c.info (.return x.fvarId)).push (.default test))
  new { d with value := .code top, recursive := false }
  return p.newNames

end LeanNative.Driver.TreeReuse
