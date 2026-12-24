import LeanNative.Dataflow.ArrayLoops
import Lean.Compiler.LCNF.SplitSCC
import Lean.Compiler.LCNF.Passes

/-!
# Whole-program packed `Array UInt32` (`LeanNative.Dataflow.PackArrays`)

Gives every `Array UInt32` of the program 4-byte slots (a scalar array object) instead of Lean's
8-byte boxed slots. The pass runs on the program's mono LCNF: each primitive on `Array UInt32` is
replaced by the same primitive with a packed implementation, and the impure pipeline runs again.

The representation is changed for the whole program or not at all. It is refused as soon as a value
whose type mentions `Array UInt32` can reach code that was not rewritten, or when the types no
longer identify such values:
* an imported or foreign function other than the packed primitives, constructors and references,
  when an argument or the result shows an `Array UInt32`; any function of a library other than
  Lean's own; a library function whose own type names `Array UInt32`;
* a field of an imported structure declared as `Array UInt32`, or a field whose type is hidden by
  the type of its structure;
* an `@[export]` or `@[extern]` declaration of the program;
* a call, assignment or return whose two types differ and one of them mentions `Array UInt32`
  (this is what `unsafeCast` leaves behind);
* an array whose element type was erased.
-/

namespace LeanNative.Dataflow.PackArrays

open Lean Meta Compiler LCNF
open LeanNative.Dataflow

/-- Array primitives with a packed implementation, its C symbol, and the position of the array among
    the arguments (none: the result is the array). -/
def primitives : List (Name × String × Option Nat) := [
  (``Array.push, "lean_native_e3_push", some 1),
  (``Array.uget, "lean_native_e3_uget", some 1),
  (``Array.get!Internal, "lean_native_e3_get_bang", some 2),
  (``Array.getInternal, "lean_native_e3_fget", some 1),
  (``Array.size, "lean_native_e3_size", some 1),
  (``Array.usize, "lean_native_e3_usize", some 1),
  (``Array.emptyWithCapacity, "lean_native_e3_empty", none),
  (``Array.mkEmpty, "lean_native_e3_empty", none),
  (``Array.uset, "lean_native_e3_uset", some 1),
  (``Array.set, "lean_native_e3_fset", some 1),
  (``Array.set!, "lean_native_e3_set_bang", some 1),
  (``Array.pop, "lean_native_e3_pop", some 1),
  (``Array.replicate, "lean_native_e3_replicate", none),
  (``Array.append, "lean_native_e3_append", some 1),
  (``Array.extract, "lean_native_e3_extract", some 1),
  (``Array.swap, "lean_native_e3_swap", some 1),
  (``Array.swapIfInBounds, "lean_native_e3_swap_in_bounds", some 1),
  (``Array.reverse, "lean_native_e3_reverse", some 1),
  (``Array.toList, "lean_native_e3_to_list", some 1),
  (``Array.mk, "lean_native_e3_of_list", none)]

/-- Imported functions that store or return a value without looking at it. -/
def opaqueUsers : List Name :=
  [``ST.Prim.mkRef, ``ST.Prim.Ref.get, ``ST.Prim.Ref.set, ``ST.Prim.Ref.swap, ``ST.Prim.Ref.take,
   ``ST.Prim.Ref.put]

def packedName (op : Name) : Name := `LeanNative.Packed ++ op

/-- `packedName op := @op UInt32`, implemented by the packed C symbol. -/
def addPrimitive (op : Name) (sym : String) : MetaM Unit := do
  let word := mkConst ``UInt32
  let value := mkApp (mkConst op [Level.zero]) word
  let .forallE _ _ body _ := (← getConstInfo op).type | throwError "unexpected type of {op}"
  let type := (body.instantiate1 word).instantiateLevelParams (← getConstInfo op).levelParams [Level.zero]
  let name := packedName op
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  match externAttr.setParam (← getEnv) name { entries := [.standard `all sym] } with
  | .ok env => setEnv env
  | .error e => throwError e
  compileDecls #[name]

private def isWordArray (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Array 1 && e.appArg!.isConstOf ``UInt32

private def mentions (e : Expr) : Bool := (e.find? isWordArray).isSome

private def hasErasedArray (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOfArity ``Array 1 &&
    (s.appArg!.isErased || s.appArg!.isConstOf ``lcAny || s.appArg!.isFVar)).isSome

structure Ctx where
  decls : Std.HashMap Name (Decl .pure)
  current : Name

abbrev PackM := ReaderT Ctx (StateRefT (Std.HashMap FVarId Expr) CoreM)

private def refuse {α} (why : String) : PackM α := do
  throwError "{(← read).current}: {why}"

private def bind (x : FVarId) (ty : Expr) : PackM Unit := do
  if hasErasedArray ty then refuse s!"array with erased element type {ty}"
  modify (·.insert x ty)

private def typeOf (x : FVarId) : PackM Expr := do
  match (← get)[x]? with
  | some t => return t
  | none => refuse "unknown variable"

private def flow (what : String) (src dst : Expr) : PackM Unit := do
  if src.consumeMData != dst.consumeMData && (mentions src || mentions dst) then
    refuse s!"{what}: {src} flows into {dst}"

private def argType? (a : Arg .pure) : PackM (Option Expr) := do
  match a with
  | .fvar x => some <$> typeOf x
  | _ => return none

/-- Number of arguments of `op`, its proofs included. -/
private def arityOf (op : Name) : PackM Nat := do
  return (← getConstInfo op).type.getForallBinderNames.length

private def flowArgs (what : String) (args : Array (Arg .pure)) (params : Array (Param .pure)) : PackM Unit := do
  for a in args, p in params do
    if let some t ← argType? a then flow what t p.type

private def codomain (ty : Expr) : Nat → Expr
  | 0 => ty
  | n + 1 => match ty with
    | .forallE _ _ b _ => codomain b n
    | _ => ty

/-- A type that says nothing about the representation. -/
private def isUnknown (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isErased || e.isConstOf ``lcAny || e.isFVar

private def isLocal (n : Name) : PackM Bool := return ((← getEnv).getModuleIdxFor? n).isNone

/-- Reading or building field `i` (parameters not counted) of `ctor`: `whole` is the type of the
    structure, `field` that of the field. Compiled library code only sees `Array UInt32` through a
    field that its own declaration gives this type; everywhere else the parameter must show it.
    Returns the type of the field, which Lean may have erased although the parameter is known. -/
private def flowField (ctor : Name) (i : Nat) (whole field : Expr) : PackM Expr := do
  let some (.ctorInfo c) := (← getEnv).find? ctor | refuse s!"{ctor} is not a constructor"
  let declared := match codomain c.type (c.numParams + i) with
    | .forallE _ dom _ _ => dom
    | e => e
  if mentions declared then
    unless ← isLocal ctor do refuse s!"field of the imported constructor {ctor}"
    if isUnknown field then refuse s!"field of {ctor} with erased type"
  else
    -- a field of parameter type: that parameter alone has to agree with it
    let param? := match declared with
      | .bvar b => if b ≥ i then whole.consumeMData.getAppArgs[c.numParams + i - 1 - b]? else none
      | _ => none
    let shown := param?.getD whole
    if mentions field && !mentions shown then refuse s!"field of {ctor}: {field} hidden in {whole}"
    if mentions shown && isUnknown field then
      if param?.isNone then refuse s!"field of {ctor}: {field} in {whole}"
      return shown
  return field

private def structureCtor? (env : Environment) (s : Name) : Option Name :=
  match env.find? s with
  | some (.inductInfo i) => i.ctors.head?
  | _ => none

/-- An imported function may handle a word array it does not know about (a reference has lost its
    content type here), as long as it is library code for any type. -/
private def checkImported (f : Name) : PackM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? f | return
  let root := env.header.moduleNames[idx]!.getRoot
  unless [`Init, `Std, `Lean].contains root do refuse s!"reaches {f} of another library"
  if let some info := env.find? f then
    if (info.type.find? fun e => e.isAppOfArity ``Array 1 && e.appArg!.isConstOf ``UInt32).isSome then
      refuse s!"reaches imported {f} on Array UInt32"

private def packValue (d : LetDecl .pure) : PackM (LetValue .pure) := do
  match d.value with
  | .const f us args _ =>
    let argTys ← args.filterMapM (argType? ·)
    let touches := mentions d.type || argTys.any mentions
    if let some callee := (← read).decls[f]? then
      if args.size > callee.params.size && touches then refuse s!"over-application of {f}"
      flowArgs s!"argument of {f}" args callee.params
      if args.size == callee.params.size then
        flow s!"result of {f}" (codomain callee.type callee.params.size) d.type
      return .const f us args
    checkImported f
    if !touches then return .const f us args
    -- `f._redArg` is `f` without its type argument
    let reduced := f.getPrefix != .anonymous && f == f.getPrefix ++ `_redArg
    let op := if reduced then f.getPrefix else f
    if let some (_, _, pos) := primitives.find? (·.1 == op) then
      let arity ← arityOf op
      let dropped := if reduced then 1 else 0
      unless args.size + dropped == arity do refuse s!"partial application of {f}"
      let array ← match pos with
        | none => pure d.type
        | some i =>
          let some t ← argType? args[i - dropped]! | refuse s!"{f}: erased array"
          pure t
      if isWordArray array then return .const (packedName op) [] (args.extract (1 - dropped) args.size)
      -- an array of something else: its slots hold packed arrays as plain objects, `op` never looks inside
      unless array.consumeMData.isAppOfArity ``Array 1 do refuse s!"{f}: unexpected array type {array}"
      return .const f us args
    if let some (.ctorInfo c) := (← getEnv).find? f then
      for h : i in [c.numParams:args.size] do
        if let some t ← argType? args[i] then
          flow s!"field of {f}" t (← flowField f (i - c.numParams) d.type t)
      return .const f us args
    if opaqueUsers.contains f then return .const f us args
    refuse s!"reaches imported {f}"
  | .fvar f args =>
    let mut ty := (← typeOf f).consumeMData
    for a in args do
      let some t ← argType? a | ty := (codomain ty 1).consumeMData; continue
      let .forallE _ dom b _ := ty
        | if mentions t || mentions d.type then refuse "call of a function with erased type"
          break
      flow "argument of a local function" t dom
      ty := b.consumeMData
    flow "result of a local function" ty d.type
    return .fvar f args
  | .proj s i x =>
    let some ctor := structureCtor? (← getEnv) s | refuse s!"projection from {s}"
    discard <| flowField ctor i (← typeOf x) d.type
    return d.value
  | v => return v

/-- `f._redArg` has lost the element type of its result; the packed primitive states it. -/
private def resultType (v : LetValue .pure) (type : Expr) : PackM Expr := do
  if let .proj s i x _ := v then
    if let some ctor := structureCtor? (← getEnv) s then return ← flowField ctor i (← typeOf x) type
  let .const f _ args _ := v | return type
  unless primitives.any (packedName ·.1 == f) do return type
  let result := codomain (← getConstInfo f).type args.size
  return if isWordArray result then .app (.const ``Array []) (.const ``UInt32 []) else type

mutual
private partial def packFun (d : FunDecl .pure) : PackM (FunDecl .pure) := do
  for p in d.params do bind p.fvarId p.type
  bind d.fvarId d.type
  return .mk d.fvarId d.binderName d.params d.type (← packCode (codomain d.type d.params.size) d.value)

private partial def packCode (ret : Expr) (c : Code .pure) : PackM (Code .pure) := do
  match c with
  | .let d k =>
    let v ← packValue d
    let type ← resultType v d.type
    bind d.fvarId type
    return .let { d with value := v, type } (← packCode ret k)
  | .fun d k _ =>
    let d ← packFun d
    return .fun d (← packCode ret k)
  | .jp d k =>
    let d ← packFun d
    return .jp d (← packCode ret k)
  | .jmp j args =>
    let mut ty ← typeOf j
    for a in args do
      let .forallE _ dom b _ := ty | refuse "jump arity"
      if let some t ← argType? a then flow "jump" t dom
      ty := b
    return .jmp j args
  | .cases (.mk t r x alts) =>
    let whole ← typeOf x
    let alts ← alts.mapM fun
      | .alt ctor ps k _ => do
        for h : i in [0:ps.size] do
          bind ps[i].fvarId (← flowField ctor i whole ps[i].type)
        return .alt ctor ps (← packCode ret k)
      | .default k => return .default (← packCode ret k)
    return .cases (.mk t r x alts)
  | .return x =>
    flow "return" (← typeOf x) ret
    return c
  | c => return c
end

private def packDecl (decls : Std.HashMap Name (Decl .pure)) (d : Decl .pure) : CoreM (Decl .pure) := do
  let act : PackM (Decl .pure) := do
    for p in d.params do bind p.fvarId p.type
    let .code c := d.value | return d
    let env ← getEnv
    if (getExportNameFor? env d.name).isSome && mentions d.type then refuse "exported"
    return { d with value := .code (← packCode (codomain d.type d.params.size) c) }
  (act.run { decls, current := d.name }).run' {}

/-- Run Lean's pipeline from closed-term extraction to the final impure code. Declarations read back
    from `monoExt` can share variable identifiers, and closed-term extraction looks a variable up by
    identifier alone, so every declaration first gets fresh ones. -/
private def lower (decls : Array (Decl .pure)) : CoreM Unit := CompilerM.run do
  let manager ← getPassManager
  let tail := manager.monoPassesNoLambda.toList.dropWhile (·.name != `extractClosed)
  for scc in ← splitScc decls do
    let scc ← scc.mapM (·.internalize)
    let mut state : (pu : Purity) × Array (Decl pu) := ⟨.pure, scc⟩
    for pass in tail ++ manager.impurePasses.toList do
      let next ← withPhase pass.phase do
        state.fst.withAssertPurity pass.phase.toPurity fun h => pass.run (h ▸ state.snd)
      state := ⟨_, next⟩
    let out := state.fst.withAssertPurity .impure fun h => h ▸ state.snd
    discard <| IR.compile (← IR.toIR out)

/-- Declarations reachable from `main`, `@[export]` and initializers: what the executable can run. -/
private partial def reachable (env : Environment) (table : Std.HashMap Name (Decl .pure)) : NameSet :=
  let roots := table.keys.filter fun n =>
    n == `main || (getExportNameFor? env n).isSome || (getInitFnNameFor? env n).isSome ||
      isIOUnitInitFn env n
  let roots := roots ++ roots.filterMap (getInitFnNameFor? env)
  let rec visit (seen : NameSet) (n : Name) : NameSet := Id.run do
    if seen.contains n then return seen
    let some d := table[n]? | return seen
    let mut seen := seen.insert n
    for c in calls d do seen := visit seen c
    return seen
  roots.foldl visit {}
where
  calls (d : Decl .pure) : Array Name :=
    let act : StateM (Array Name) Unit := d.value.forCodeM fun c => c.forM fun c => do
      let .let { value := .const f .., .. } _ := c | return
      modify (·.push f)
    (act.run #[]).2

/-- Change the representation of the whole program; throws, leaving the reason, when refused. -/
def run (fresh : Environment) : CoreM Unit := do
  let env₀ ← getEnv
  let mono := (monoExt.getState env₀).toList.map (·.2) |>.toArray
  let live := reachable env₀ (mono.foldl (init := {}) fun m d => m.insert d.name d)
  let mono := mono.filter fun d => live.contains d.name
  for d in mono do
    if let .extern _ := d.value then
      if mentions d.type then throwError "{d.name}: foreign function on Array UInt32"
  for (op, sym, _) in primitives do (addPrimitive op sym).run'
  let table := mono.foldl (init := {}) fun m d => m.insert d.name d
  let packed ← mono.mapM (packDecl table)
  let monos := (monoExt.getState (← getEnv)).toList.map (·.2) |>.toArray
  let prims := monos.filter fun d => primitives.any (packedName ·.1 == d.name)
  modifyEnv (ArrayLoops.resetImpure fresh)
  for d in packed do d.saveMono
  lower (prims ++ packed)

end LeanNative.Dataflow.PackArrays
