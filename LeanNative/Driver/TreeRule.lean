import LeanNative.Driver.Wrapped
import LeanNative.IR.LCNFIngest
import LeanNative.Roadmap.Loop.TreeOnceDesc

/-!
# Functions on trees that become one walk in place

For a function `f : U → U` of the program, where `U` is an inductive type with one constructor for a leaf with a
`UInt32` and constructors with two children, the rule looks for passes that rewrite each leaf with arithmetic and keep
or swap the children, and for compositions and repetitions of passes. If all swaps cancel, `f` is one rewriting of the
leaves, and the functions of `Roadmap/Loop/TreeDesc.lean` compute it.

* `find` proposes: `Meta` reads the definitions and builds a proof term from the lemmas of `Roadmap/Loop/TreeUser.lean`.
  If the function on the data has an inverse (`invert`), the theorem is about the one walk of `TreeOnceDesc.lean`.
* `certify` sends `f._native : ComputesTrees f._tree f <symbol> <data>` (or `ComputesTreesOnce`, `ComputesTreesAlone`) to the kernel of Lean, about the user's `f`, on
  a fresh import of the program's imports and of the library. Without this theorem nothing is changed.
* There is no copying walk by default: a tree with a shared object goes to the function that Lean compiled, and the theorem
  (`ComputesTreesAlone`) assumes nothing about the runtime. `LEAN_NATIVE_TREE_COPY=1` allows the copying walk for experiments;
  its theorems have the premise `Makes` about the allocation of a byte array.
* `place` puts the functions into the module. `Walk.placed` of the module that is printed is the premise of the theorem.
-/

namespace LeanNative.TreeRule

open Lean Meta LeanNative.Backend.LLVMAst LeanNative.Driver
open LeanNative.IR
open LeanNative.Loop (BinOp Exp ssaCheck)
open LeanNative.Loop.Tree.Two.Checked (Walk Front invert)

/-- The function of the runtime that the copying walk calls. -/
def alloc : List LLVMExtern := [⟨Loop.mkBytes, .ptr 0, [.ptr 0], none, []⟩]

/-- The expressions that can stand for the data of a leaf. -/
inductive Data where
  | var
  | lit (n : Nat)
  | bin (op : BinOp) (a b : Data)

def Data.size : Data → Nat
  | .bin _ a b => a.size + b.size + 1
  | _ => 1

def Data.exp : Data → Exp .i32
  | .var => .var 0
  | .lit n => .lit (BitVec.ofNat 32 n)
  | .bin op a b => .bin op a.exp b.exp

/-- `Data.exp` backwards. -/
def Data.ofExp? {w : Backend.TargetIR.IntWidth} : Exp w → Option Data
  | .var 0 => some .var
  | .lit v => some (.lit v.toNat)
  | .bin op a b => return .bin op (← ofExp? a) (← ofExp? b)
  | _ => none

structure Plan where
  name : Name
  sym : String
  data : List Data
  /-- The inverse, for one walk with a way back. -/
  inv : Option (List (Exp .i32))
  /-- Without the copying walk: trees with shared objects go to the original function. -/
  alone : Bool := false

/-- The expressions of a program are not longer than this in total. -/
def maxData : Nat := 2000

/-! ## The terms of the library. It is not in the environment here, the kernel checks them later. -/

def library : Name := `LeanNative.Roadmap.Loop.TreeOnce
private def two (n : Name) : Expr := mkConst (`LeanNative.Loop.Tree.Two ++ n)
private def lib (n : Name) (args : Array Expr) : Expr := mkAppN (two (`Checked ++ n)) args
private def u32 : Expr := mkConst ``UInt32
private def i32 : Expr := mkConst ``Backend.TargetIR.IntWidth.i32
private def expTy : Expr := mkApp (mkConst ``Exp) i32
private def bits (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

def opName : BinOp → Name
  | .add => ``BinOp.add | .sub => ``BinOp.sub | .mul => ``BinOp.mul | .udiv => ``BinOp.udiv | .urem => ``BinOp.urem
  | .and_ => ``BinOp.and_ | .or_ => ``BinOp.or_ | .xor => ``BinOp.xor | .shl => ``BinOp.shl | .lshr => ``BinOp.lshr
  | .ashr => ``BinOp.ashr

/-- The term for `d.exp`. -/
def Data.quote : Data → Expr
  | .var => mkApp2 (mkConst ``Exp.var) i32 (mkNatLit 0)
  | .lit n => mkApp2 (mkConst ``Exp.lit) i32 (bits 32 n)
  | .bin op a b => mkApp4 (mkConst ``Exp.bin) i32 (mkConst (opName op)) a.quote b.quote

def quoteList (ds : List Data) : Expr :=
  ds.foldr (fun d r => mkApp3 (mkConst ``List.cons [0]) expTy d.quote r) (mkApp (mkConst ``List.nil [0]) expTy)

/-! ## The type -/

structure Shape where
  type : Name
  leaf : Name
  nodes : List Name
  /-- The definition `U → Tree`. -/
  tree : Expr

/-- `none`: not a recursive type at all. -/
def shape? (U : Expr) : MetaM (Option Shape) := do
  let .const n us := U | return none
  let some (.inductInfo i) := (← getEnv).find? n | return none
  unless i.isRec do return none
  unless us.isEmpty && i.numParams == 0 && i.numIndices == 0 && i.numNested == 0 && i.all.length == 1 && !i.isUnsafe do
    throwError "{n} has parameters, indices or other types in it"
  -- the tag must be the constructor index
  unless i.ctors.length ≤ 244 do throwError "{n} has too many constructors"
  for c in i.ctors ++ [mkCasesOnName n, mkRecName n] do
    if (Compiler.getImplementedBy? (← getEnv) c).isSome then throwError "{c} is implemented by another function"
  let leaf :: nodes := i.ctors | throwError "{n} has no constructor"
  let fields (c : Name) : MetaM (List Expr) := do
    forallTelescope (← getConstInfo c).type fun xs _ => xs.toList.mapM fun x => do whnf (← inferType x)
  unless (← fields leaf) == [u32] do throwError "the first constructor of {n} is not a leaf with one UInt32"
  if nodes.isEmpty then throwError "{n} has no constructor with two children"
  for c in nodes do unless (← fields c) == [U, U] do throwError "{c} does not have exactly two children"
  let T := two `Tree
  let value := Expr.lam `x U (mkAppN (mkConst (mkRecName n) [1]) (#[.lam `x U T .default,
      .lam `v u32 (mkApp (two `Tree.leaf) (mkApp (mkConst ``UInt32.toBitVec) (.bvar 0))) .default] ++
    (nodes.mapIdx fun k _ => Expr.lam `l U (.lam `r U (.lam `l' T (.lam `r' T
      (mkApp3 (two `Tree.node) (bits 8 (k + 1)) (.bvar 1) (.bvar 0)) .default) .default) .default) .default).toArray ++
    #[.bvar 0])) .default
  return some { type := n, leaf, nodes, tree := value }

/-! ## The data of a leaf -/

private def ops : List (List (Name × Nat) × BinOp × Name) := [
  ([(``HAdd.hAdd, 6), (``UInt32.add, 2)], .add, `Data.add),
  ([(``HSub.hSub, 6), (``UInt32.sub, 2)], .sub, `Data.sub),
  ([(``HMul.hMul, 6), (``UInt32.mul, 2)], .mul, `Data.mul),
  ([(``HDiv.hDiv, 6), (``UInt32.div, 2)], .udiv, `Data.div),
  ([(``HMod.hMod, 6), (``UInt32.mod, 2)], .urem, `Data.mod),
  ([(``HAnd.hAnd, 6), (``UInt32.land, 2)], .and_, `Data.and),
  ([(``HOr.hOr, 6), (``UInt32.lor, 2)], .or_, `Data.or),
  ([(``HXor.hXor, 6), (``UInt32.xor, 2)], .xor, `Data.xor),
  ([(``HShiftLeft.hShiftLeft, 6), (``UInt32.shiftLeft, 2)], .shl, `Data.shl),
  ([(``HShiftRight.hShiftRight, 6), (``UInt32.shiftRight, 2)], .lshr, `Data.shr)]

/-- An expression for `e`, a term with the variable `v`, and a proof of `Data (fun v => e) expression`. -/
partial def data (v e : Expr) (fuel : Nat := 200) : MetaM (Data × Expr) := do
  let e := e.consumeMData
  if fuel == 0 then throwError "the data of a leaf are too large"
  if e == v then return (.var, lib `Data.var #[])
  unless e.containsFVar v.fvarId! do
    if let some n := (← whnf (mkApp (mkConst ``UInt32.toNat) e)).rawNatLit? then
      return (.lit n, lib `Data.lit #[bits 32 n])
  let fn (e : Expr) : MetaM Expr := mkLambdaFVars #[v] e
  if let .const c _ := e.getAppFn then
    let args := e.getAppArgs
    let words (n : Nat) : MetaM Bool := (args.toList.take n).allM fun t => isDefEq t u32
    for (names, op, lemma) in ops do
      if names.contains (c, args.size) && (← words (args.size - 2 - (if args.size == 6 then 1 else 0))) then
        let a := args[args.size - 2]!
        let b := args[args.size - 1]!
        let (da, pa) ← data v a (fuel - 1)
        let (db, pb) ← data v b (fuel - 1)
        if da.size + db.size > maxData then throwError "the data of a leaf are too large"
        return (.bin op da db, lib lemma #[← fn a, ← fn b, da.quote, db.quote, pa, pb])
    if [(``Complement.complement, 3), (``UInt32.complement, 1), (``Neg.neg, 3), (``UInt32.neg, 1)].contains (c, args.size) then
      let a := args.back!
      let (d, p) ← data v a (fuel - 1)
      let not := c == ``Complement.complement || c == ``UInt32.complement
      let args := #[← fn a, d.quote, p]
      if not then return (.bin .xor d (.lit 0xffffffff), lib `Data.not args)
      return (.bin .sub (.lit 0) d, lib `Data.neg args)
  let e' ← whnfCore e
  if e' != e then return ← data v e' (fuel - 1)
  if let some e' ← unfoldDefinition? e then return ← data v e' (fuel - 1)
  throwError "not arithmetic on the data of a leaf: {e}"

/-! ## Passes -/

/-- What a function does: swapped constructors, data, the term of type `Pass` and the proof of `Is tree f pass`. -/
structure Found where
  swaps : Nat
  data : List Data
  size : Nat
  pass : Expr
  proof : Expr

private def natE (n : Nat) : Expr := mkRawNatLit n

/-- One pass: `g` is recursive. `tree` is the constant for `S.tree`. -/
def onePass (S : Shape) (tree g : Expr) : MetaM Found := do
  let U := mkConst S.type
  let (d, value, p) ← withLocalDeclD `v u32 fun v => do
    let r ← whnf (mkApp g (mkApp (mkConst S.leaf) v))
    unless r.isAppOfArity S.leaf 1 do throwError "{g} does not map a leaf to a leaf"
    let (d, p) ← data v r.appArg!
    return (d, ← mkLambdaFVars #[v] r.appArg!, p)
  let swapped ← S.nodes.mapM fun c => withLocalDeclD `l U fun l => withLocalDeclD `r U fun r => do
    let e ← whnf (mkApp g (mkApp2 (mkConst c) l r))
    unless e.isAppOfArity c 2 do throwError "{g} does not keep the constructor {c}"
    let a := e.appFn!.appArg!
    let b := e.appArg!
    if (← isDefEq a (mkApp g l)) && (← isDefEq b (mkApp g r)) then return false
    if (← isDefEq a (mkApp g r)) && (← isDefEq b (mkApp g l)) then return true
    throwError "{g} does something else than a call for each child of {c}"
  let sw := (swapped.mapIdx fun k s => if s then 2 ^ (k + 1) else 0).sum
  let swE := natE sw
  let es := quoteList [d]
  let T := two `Tree
  let at_ (x : Expr) := mkApp tree x
  let side (x : Expr) := mkApp3 (mkConst ``Eq [1]) T (at_ (mkApp g x)) (lib `pass #[swE, es, at_ x])
  let nodeCases ← (swapped.mapIdx (·, ·)).mapM fun (k, s) => withLocalDeclD `l U fun l => withLocalDeclD `r U fun r =>
    withLocalDeclD `hl (side l) fun hl => withLocalDeclD `hr (side r) fun hr => do
      mkLambdaFVars #[l, r, hl, hr] <| lib (if s then `swap_node else `keep_node) #[swE, es, bits 8 (k + 1), at_ l, at_ r,
        at_ (mkApp g l), at_ (mkApp g r), mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst (if s then ``true else ``false)), hl, hr]
  let leafCase := Expr.lam `v u32 (lib `Data.leaf #[value, d.quote, p, .bvar 0, swE]) .default
  let proof ← withLocalDeclD `x U fun x => do
    mkLambdaFVars #[x] <| mkAppN (mkConst (mkRecName S.type) [.zero]) (#[← mkLambdaFVars #[x] (side x), leafCase] ++ nodeCases.toArray ++ #[x])
  return { swaps := sw, data := [d], size := d.size, pass := lib `Pass.mk #[swE, es], proof }

/-- `body` is a term with the variable `x`. The proof is about `fun x => body`. -/
partial def passes (S : Shape) (tree x body : Expr) (fuel : Nat := 100) : MetaM Found := do
  let U := mkConst S.type
  if fuel == 0 then throwError "too many definitions"
  let body := body.consumeMData.headBeta
  if body == x then
    return { swaps := 0, data := [], size := 0, pass := lib `Pass.mk #[natE 0, quoteList []], proof := lib `Is.id #[U, tree] }
  let fn (y e : Expr) : MetaM Expr := mkLambdaFVars #[y] e
  -- `g` after `a`
  let after (a g : Expr) (q : Found) : MetaM Found := do
    let p ← passes S tree x a (fuel - 1)
    if p.size + q.size > maxData then throwError "the data of all passes are too large"
    return { swaps := p.swaps ^^^ q.swaps, data := p.data ++ q.data, size := p.size + q.size
             pass := lib `Pass.then #[p.pass, q.pass]
             proof := lib `Is.comp #[U, tree, ← fn x a, g, p.pass, q.pass, p.proof, q.proof] }
  if let .letE _ _ v b _ := body then return ← passes S tree x (b.instantiate1 v) (fuel - 1)
  if body.isAppOfArity ``Nat.fold 4 then
    let #[_, n, F, a] := body.getAppArgs | throwError "unreachable"
    if n.hasFVar then throwError "the number of repetitions is not a literal"
    let some k := (← whnf n).rawNatLit? | throwError "the number of repetitions is not a literal"
    let q ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `h (← mkLt i n) fun h => withLocalDeclD `t U fun t => do
        let c := (mkApp3 F i h t).headBeta
        let c ← if c.containsFVar i.fvarId! || c.containsFVar h.fvarId! || c.containsFVar x.fvarId! then
            throwError "the repeated step uses more than the tree" else pure c
        let q ← passes S tree t c (fuel - 1)
        if k * q.size > maxData || k > maxData then throwError "the data of all passes are too large"
        return { swaps := if k % 2 == 1 then q.swaps else 0, data := (List.replicate k q.data).flatten, size := k * q.size
                 pass := lib `Pass.times #[q.pass, n]
                 proof := lib `Is.fold #[U, tree, ← fn t c, q.pass, q.proof, n] }
    return ← after a (mkApp3 (mkConst ``Nat.fold [0]) U n F) q
  if let .app g a := body then
    if let .const c _ := g.getAppFn then
      if !g.hasFVar && RuleEngine.isRecursive (← getEnv) c then return ← after a g (← onePass S tree g)
  let body' ← whnfCore body
  if body' != body then return ← passes S tree x body' (fuel - 1)
  if let some body' ← unfoldDefinition? body then return ← passes S tree x body' (fuel - 1)
  throwError "not a composition of passes: {body}"

/-! ## The theorem -/

/-- The definition of `f._tree` and the theorem `f._native`. -/
def theorem? (S : Shape) (f : Name) (sym : String) (once alone : Bool) : MetaM (Plan × Array ConstantInfo) := do
  let U := mkConst S.type
  let treeName := f ++ `_tree
  let thm := f ++ `_native
  for n in [treeName, thm] do if (← getEnv).contains n then throwError "{n} exists"
  let tree := mkConst treeName
  let r ← withLocalDeclD `x U fun x => passes S tree x (mkApp (mkConst f) x)
  if r.swaps != 0 then throwError "the children are swapped at the end"
  if r.data.isEmpty then throwError "the function does nothing"
  let args := #[U, tree, mkConst f, mkStrLit sym, quoteList r.data]
  let defn ← mkDefinitionValInferringUnsafe treeName [] (.forallE `x U (two `Tree) .default) S.tree .abbrev
  let inv := if once then invert (r.data.map Data.exp) else none
  if alone && inv.isNone then throwError "the data have no inverse"
  let (stmt, lemma) := if alone then (`ComputesTreesAlone, `user_trees_alone) else (`ComputesTreesOnce, `user_trees_once)
  let (type, value) ← match inv with
    | none => pure (lib `ComputesTrees args, lib `user_trees (args.push r.proof))
    | some es =>
      let some ds := es.mapM Data.ofExp? | throwError "the inverse has an unexpected form"
      let q := quoteList ds
      let args := args.push q
      let opt := mkApp (mkConst ``Option [0]) (mkApp (mkConst ``List [0]) expTy)
      pure (lib stmt args, lib lemma (args ++ #[r.proof, mkApp2 (mkConst ``Eq.refl [1]) opt (mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) expTy) q)]))
  return ({ name := f, sym, data := r.data, inv, alone }, #[.defnInfo defn, .thmInfo { name := thm, levelParams := [], type, value }])

/-- Prove it with the kernel, or throw. -/
def certify (build sysroot : System.FilePath) (S : Shape) (f : Name) (sym : String) (once alone : Bool) : CoreM Plan := do
  let t0 ← IO.monoMsNow
  let env ← getEnv
  let (plan, new) ← (theorem? S f sym once alone).run'
  if let some why ← RuleEngine.checkCone (← RuleEngine.Program.ofEnv env sysroot) [mkConst f] then throwError "{why}"
  let dirs := Wrapped.libraryDirs build
  for m in env.header.moduleNames do
    if ← dirs.anyM fun dir => (modToFilePath dir m "olean").pathExists then throwError "the program imports {m}"
  let thm := new.back!.name
  let saved ← searchPathRef.get
  let k ← try
      searchPathRef.set (dirs ++ saved)
      RuleEngine.recheck #[thm] #[{ module := library }] new
    finally searchPathRef.set saved
  let axs ← ofExcept (Wrapped.axiomsOf k thm)
  for a in axs do
    unless RuleEngine.allowedAxioms.contains a do throwError "the proof depends on the axiom {a}"
  IO.eprintln s!"[E8] theorem {thm} : {if alone then "ComputesTreesAlone" else if plan.inv.isSome then "ComputesTreesOnce" else "ComputesTrees"} {f}._tree {f} {repr sym} <{(plan.data.map Data.size).sum} operations and operands> -- accepted by the kernel, axioms {axs}, {(← IO.monoMsNow) - t0} ms"
  return plan

/-- The functions of the program that become a walk. `taken`: symbols another rule replaces. -/
def plans (env : Environment) (taken : List String) : IO (List Plan) := do
  unless System.Platform.numBits == 64 do return []
  let root := (← searchPathRef.get).getLast!
  let sysroot := (root.parent.bind (·.parent)).getD root
  let build ← Wrapped.buildDir
  let alone := (← IO.getEnv "LEAN_NATIVE_TREE_COPY") != some "1"
  let mut hits := []
  for (f, _) in (Compiler.LCNF.impureExt.getState env).toList do
    unless (declRangeExt.find? env f).isSome do continue
    let some (.defnInfo info) := env.find? f | continue
    let .forallE _ a b _ := info.type | continue
    unless info.levelParams.isEmpty && !b.hasLooseBVars do continue
    let sym := LCNFIngest.mangleDeclName "" f
    if taken.contains sym then continue
    let act : CoreM (Option Plan) := do
      let S? ← (do
        let U ← whnf a
        unless (← whnf b) == U do return none
        try shape? U catch e =>
          IO.eprintln s!"[E8] {f}: original function kept, {← e.toMessageData.toString}"
          return none : MetaM (Option Shape)).run'
      let some S := S? | return none
      Wrapped.requireLibrary [library]
      let keep (e : Exception) : CoreM (Option Plan) := do
        IO.eprintln s!"[E8] {f}: original function kept, {(← e.toMessageData.toString).replace "\n" " "}"
        return none
      tryCatchRuntimeEx (some <$> certify build sysroot S f sym true alone) fun e => do
        if alone then return ← keep e
        IO.eprintln s!"[E8] {f}: not one walk, {(← e.toMessageData.toString).replace "\n" " "}"
        tryCatchRuntimeEx (some <$> certify build sysroot S f sym false false) keep
    let (r, _) ← act.toIO { fileName := "<E8>", fileMap := default, maxHeartbeats := 400000000, maxRecDepth := 10000 } { env }
    hits := r.toList ++ hits
  return hits

/-! ## The module -/

/-- `code` with calls of `old` instead of `sym`. -/
private def ownCalls (sym old : String) (fn : LLVMFn) : LLVMFn :=
  { fn with name := old, blocks := fn.blocks.map fun b => { b with body := b.body.map fun
      | .call d t g as => .call d t (if g == sym then old else g) as
      | i => i } }

/-- The functions for one plan: `Walk` for any data, `Front` for data with an inverse. -/
inductive Tree where
  | walk (w : Walk)
  | once (d : Front)
  | alone (d : Front)

namespace Tree

def inner : Tree → Walk
  | walk w => w
  | once d => d.walk
  | alone d => d.walk
def top : Tree → String
  | walk w => w.top
  | once d => d.top
  | alone d => d.top
def fns : Tree → List LLVMFn
  | walk w => w.fns
  | once d => d.fns
  | alone d => d.fnsAlone
def topFn : Tree → LLVMFn
  | walk w => w.topFn
  | once d => d.topFn
  | alone d => d.topFn
def names : Tree → List String
  | walk w => w.old :: w.names
  | once d => d.walk.old :: d.names
  | alone d => d.walk.old :: d.namesAlone
def fresh : Tree → LLVMModule → Bool
  | walk w => w.fresh
  | once d => d.fresh
  | alone d => d.freshAlone
/-- The premise of the theorem. -/
def placed : Tree → LLVMModule → Bool
  | walk w => w.placed
  | once d => d.placed
  | alone d => d.placedAlone

end Tree

/-- Put the walks into `M`: the new module, the walks, and a line for each plan. The original function gets a new name
and calls itself by this name. -/
def place (m : LNIR0.Module) (plans : List Plan) (used : List String) (M : LLVMModule) :
    LLVMModule × List Tree × List String := Id.run do
  let mut M := M
  let mut used := used
  let mut walks := []
  let mut notes := []
  for p in plans do
    let new (used : List String) (base : String) : String :=
      ((List.range (used.length + 1)).map fun i => if i == 0 then base else s!"{base}_{i}").find? (!used.contains ·) |>.getD base
    let r : Except String (Tree × LLVMModule) := do
      let some d := m.decls.find? (·.name == p.sym) | throw "it is not compiled here"
      let some fn := M.fns.find? (·.name == p.sym) | throw "it is not compiled here"
      let check := new used ("tree_check_" ++ p.sym)
      let own := new (check :: used) ("tree_walk_" ++ p.sym)
      let copy := new (check :: own :: used) ("tree_copy_" ++ p.sym)
      let share := new (check :: own :: copy :: used) ("tree_share_" ++ p.sym)
      let old := new (check :: own :: copy :: share :: used) ("e2_fallback_" ++ p.sym)
      let used := check :: own :: copy :: share :: old :: used
      let w : Walk := { top := p.sym, check, own, copy, share, old, data := p.data.map Data.exp }
      let t : Tree := match p.inv with
        | none => .walk w
        | some inv =>
          let slow := new used ("tree_slow_" ++ p.sym)
          let try_ := new (slow :: used) ("tree_try_" ++ p.sym)
          let undo := new (slow :: try_ :: used) ("tree_undo_" ++ p.sym)
          if p.alone then .alone (.alone p.sym try_ undo old w.data inv) else .once { top := p.sym, try_, undo, walk := { w with top := slow }, inv }
      unless d.params.map (·.borrow) == [false] do throw "borrowed parameter"
      let f := t.topFn
      unless f.params == fn.params.map ({ · with name := Loop.rn 0 }) && f.retTy == fn.retTy && f.cc == fn.cc && f.retExtAttr == fn.retExtAttr do
        throw "signature"
      let others := { M with fns := M.fns.filter (·.name != p.sym) }
      unless t.fresh others do throw "fresh"
      unless t.fns.all ssaCheck do throw "ssaCheck"
      return (t, { M with fns := t.fns ++ [ownCalls p.sym old fn] ++ others.fns,
                            externs := M.externs ++ alloc.filter (fun e => !p.alone && !M.externs.any (·.name == e.name)) })
    match r with
    | .error why => notes := s!"{p.name}: original function kept, {why}" :: notes
    | .ok (t, M') =>
      M := M'
      used := t.names ++ used
      walks := t :: walks
      let how := match t with
        | .walk w => s!"tree walk {w.own}"
        | .once d => s!"one tree walk {d.try_}, way back {d.undo}, else {d.walk.top}"
        | .alone d => s!"one tree walk {d.try_}, way back {d.undo}, else the original"
      notes := s!"{p.name}: {how}, original {t.inner.old}; passed fresh, ssaCheck, placed" :: notes
  return (M, walks, notes)

end LeanNative.TreeRule
