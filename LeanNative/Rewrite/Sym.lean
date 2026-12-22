import Lean
import LeanNative.Rewrite.Keystream

/-!
# Symbolic execution to word programs

Runs code on `UInt32` and `Vector UInt32 w` with symbolic inputs and records the arithmetic it
performs, sharing repeated values. The result is only a proposal: the kernel compares the
recorded program with the user's code.
-/

namespace LeanNative.Rewrite.Sym
open Lean Meta Word

deriving instance Hashable for Op

inductive Node where
  | input (i : Nat)
  | const (c : UInt32)
  | bin (op : Op) (a b : Nat)
  deriving BEq, Hashable, Inhabited

/-- What a local variable stands for: a recorded word, or a vector of them. -/
inductive Val where
  | word (id : Nat)
  | vec (ids : Array Nat)
  deriving Inhabited

structure State where
  nodes : Array Node := #[]
  index : Std.HashMap Node Nat := {}
  memo : Std.HashMap ExprStructEq Val := {}
  /-- words that do not depend on the block: extra inputs of the program -/
  args : Array Expr := #[]

structure Ctx where
  /-- number of inputs that precede `args` -/
  base : Nat
  /-- the block number, a `Nat` variable, and its input position -/
  block : Option (FVarId × Nat) := none
  /-- variables that differ between blocks or rounds; other words are arguments -/
  locals : FVarIdSet := {}
  vals : Std.HashMap FVarId Val := {}

abbrev SymM := ReaderT Ctx (StateRefT State MetaM)

def node (n : Node) : SymM Nat := do
  if let some i := (← get).index[n]? then return i
  let i := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push n, index := s.index.insert n i }
  return i

def isWord (ty : Expr) : Bool := ty.isConstOf ``UInt32
def vecWidth? (ty : Expr) : MetaM (Option Nat) := do
  let_expr Vector α n := ty | return none
  unless isWord α do return none
  getNatValue? (← instantiateMVars (← whnf n))

def natOf (e : Expr) : MetaM Nat := do
  let ty ← whnf (← inferType e)
  let e ← if ty.isAppOf ``Fin then mkAppM ``Fin.val #[e] else pure e
  let r ← whnf e
  match r.rawNatLit?, ← getNatValue? r with
  | some n, _ | _, some n => return n
  | _, _ => throwError "index is not a literal: {e}"

def isLocal (e : Expr) : SymM Bool := do
  let c ← read
  return e.hasAnyFVar fun x => c.locals.contains x || c.vals.contains x

def opOf? : Name → Option Op
  | ``HAdd.hAdd => some .add | ``HSub.hSub => some .sub | ``HMul.hMul => some .mul
  | ``HAnd.hAnd => some .and | ``HOr.hOr => some .or | ``HXor.hXor => some .xor
  | ``HShiftLeft.hShiftLeft => some .shl | ``HShiftRight.hShiftRight => some .shr
  | _ => none

/-- Unfold the head definition, or give up. -/
def step (e : Expr) : SymM Expr := do
  if let some e' ← unfoldDefinition? e then return e'
  let e' ← whnfCore e
  if e' != e then return e'
  throwError "cannot execute: {e}"

mutual
partial def eval (e : Expr) : SymM Val := do
  let e := e.consumeMData
  if let .fvar x := e then
    if let some v := (← read).vals[x]? then return v
  if let some v := (← get).memo[ExprStructEq.mk e]? then return v
  let ty ← whnfR (← inferType e)
  let v ← if isWord ty then Val.word <$> word e else
    match ← vecWidth? ty with
    | some w => Val.vec <$> vec w e
    | none => throwError "not a word or a vector of words: {e}"
  modify fun s => { s with memo := s.memo.insert ⟨e⟩ v }
  return v

partial def evalWord (e : Expr) : SymM Nat := do
  let .word i ← eval e | throwError "expected a word: {e}"
  return i

partial def evalVec (e : Expr) : SymM (Array Nat) := do
  let .vec v ← eval e | throwError "expected a vector: {e}"
  return v

/-- Execute `x := v; body x`, recording words once and substituting everything else. -/
partial def bind {α : Type} (n : Name) (ty v body : Expr) (k : Expr → SymM α) : SymM α := do
  let ty' ← whnfR ty
  if isWord ty' || (← vecWidth? ty').isSome then
    let r ← eval v
    withLocalDeclD n ty fun x =>
      withReader (fun c => { c with vals := c.vals.insert x.fvarId! r }) (k (body.instantiate1 x))
  else k (body.instantiate1 v)

/-- Peel `let`s and applied functions off the head, then continue with `k`. -/
partial def peel {α : Type} (e : Expr) (k : Expr → SymM α) : SymM α := do
  match e.consumeMData with
  | .letE n ty v b _ => bind n ty v b fun e => peel e k
  | .app f a =>
    match f.consumeMData.getAppFn.consumeMData, (f.consumeMData.getAppArgs.push a) with
    | .lam n ty b _, args => bind n ty args[0]! b fun e => peel (mkAppN e args[1:]) k
    | .letE n ty v b _, args => bind n ty v b fun e => peel (mkAppN e args) k
    | _, _ => k e.consumeMData
  | e => k e

partial def word (e : Expr) : SymM Nat := peel e fun e => do
  if let .fvar x := e then
    if let some (.word i) := (← read).vals[x]? then return i
  let fn := e.getAppFn.constName?.getD .anonymous
  let args := e.getAppArgs
  if !e.hasFVar then
    if let some n := (← whnf (mkApp (mkConst ``UInt32.toNat) e)).rawNatLit? then return ← node (.const n.toUInt32)
  if let some (b, pos) := (← read).block then
    if (fn == ``Nat.toUInt32 || fn == ``UInt32.ofNat) && args.size == 1 && args[0]!.consumeMData == .fvar b then
      return ← node (.input pos)
  if !(← isLocal e) then
    let i ← match (← get).args.idxOf? e with
      | some i => pure i
      | none => modifyGet fun s => (s.args.size, { s with args := s.args.push e })
    return ← node (.input ((← read).base + i))
  if let some op := opOf? fn then
    if args.size == 6 && args[0]!.isConstOf ``UInt32 && args[1]!.isConstOf ``UInt32 then
      return ← node (.bin op (← evalWord args[4]!) (← evalWord args[5]!))
  if fn == ``Complement.complement then
    return ← node (.bin .xor (← evalWord args[2]!) (← node (.const 0xffffffff)))
  if fn == ``GetElem.getElem && args.size == 8 then
    if (← vecWidth? (← whnfR args[0]!)).isSome then
      let v ← evalVec args[5]!
      let i ← natOf args[6]!
      if h : i < v.size then return v[i]
      throwError "index out of range: {e}"
  evalWord (← step e)

partial def vec (w : Nat) (e : Expr) : SymM (Array Nat) := peel e fun e => do
  if let .fvar x := e then
    if let some (.vec v) := (← read).vals[x]? then return v
  let args := e.getAppArgs
  match e.getAppFn.constName?.getD .anonymous with
  | ``Vector.set =>
    return (← evalVec args[2]!).set! (← natOf args[3]!) (← evalWord args[4]!)
  | ``Vector.zipWith =>
    let f := args[4]!
    let a ← evalVec args[5]!
    let b ← evalVec args[6]!
    let α := mkConst ``UInt32
    (a.zip b).mapM fun (x, y) => withLocalDeclD `x α fun fx => withLocalDeclD `y α fun fy =>
      withReader (fun c => { c with vals := (c.vals.insert fx.fvarId! (.word x)).insert fy.fvarId! (.word y) }) do
        evalWord (mkAppN f #[fx, fy])
  | ``Vector.map =>
    let f := args[3]!
    (← evalVec args[4]!).mapM fun x => withLocalDeclD `x (mkConst ``UInt32) fun fx =>
      withReader (fun c => { c with vals := c.vals.insert fx.fvarId! (.word x) }) do evalWord (mkApp f fx)
  | ``Nat.fold =>
    let n ← natOf args[1]!
    if n > 64 then throwError "loop too long to unroll: {n}"
    let mut s := args[3]!
    for i in [0:n] do
      let i' := mkNatLit i
      s := mkAppN args[2]! #[i', ← mkDecideProof (← mkLt i' args[1]!), s]
    evalVec s
  | ``Vector.mk =>
    let mut l := args[2]!
    if l.isAppOf ``List.toArray then l := l.appArg! else if l.isAppOf ``Array.mk then l := l.appArg!
    let some (_, es) := l.listLit? | throwError "cannot execute: {e}"
    if es.length != w then throwError "vector literal has the wrong length"
    es.toArray.mapM evalWord
  | _ => evalVec (← step e)
end

/-- Turn recorded nodes into a program whose inputs are values `0 … inputs - 1`. -/
def toProg (nodes : Array Node) (outs : Array Nat) : Prog := Id.run do
  -- keep only what the outputs need
  let mut live := Array.replicate nodes.size false
  for o in outs do live := live.set! o true
  for k in [0:nodes.size] do
    let i := nodes.size - 1 - k
    if live[i]! then
      if let .bin _ a b := nodes[i]! then live := (live.set! a true).set! b true
  let mut pos : Array (Bool × Nat) := #[]  -- input position, or instruction number
  let mut code : Array Ins := #[]
  let at_ (pos : Array (Bool × Nat)) (n i : Nat) : Nat := match pos[i]! with
    | (true, p) => n + p
    | (false, k) => n - 1 - k
  for i in [0:nodes.size] do
    match nodes[i]! with
    | .input p => pos := pos.push (true, p)
    | .const c =>
      pos := pos.push (false, code.size)
      if live[i]! then code := code.push (.const c)
    | .bin op a b =>
      let ins := Ins.bin op (at_ pos code.size a) (at_ pos code.size b)
      pos := pos.push (false, code.size)
      if live[i]! then code := code.push ins
  return { code := code.toList, outs := outs.toList.map (at_ pos code.size) }

deriving instance ToExpr for UInt32
deriving instance ToExpr for Op
deriving instance ToExpr for Ins
deriving instance ToExpr for Prog
deriving instance ToExpr for Keystream

end LeanNative.Rewrite.Sym
