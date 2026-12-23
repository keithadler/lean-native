import Lean
import LeanNative.Par.Kernel

/-! # Recogniser

Matches the structure of an elaborated definition. Operations are accepted only with the core
instances named below, so a user instance with another meaning is refused. -/
namespace LeanNative.Par
open Lean

inductive Bind where
  | val (t : Ty) (id : Nat)
  | arr (a : ArrRef)
  | struct (param : Nat) (name : Name)
  | proof
  | acc
  deriving Inhabited

structure RState where
  next : Nat := 0
  vars : List (FVarId × Bind) := []
  depth : Nat := 0

abbrev R := ReaderT Environment (StateT RState Option)

def fail {α} : R α := fun _ _ => none
def need (b : Bool) : R Unit := if b then Pure.pure () else fail
def fresh : R Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- Open a lambda with a new free variable bound to `b`. -/
def openLam (e : Expr) (b : Bind) : R (Expr × FVarId) := do
  match e.consumeMData with
  | .lam _ _ body _ =>
    let id : FVarId := ⟨.num `_par (← fresh)⟩
    modify fun s => { s with vars := (id, b) :: s.vars }
    Pure.pure (body.instantiate1 (.fvar id), id)
  | _ => fail

def lookupBind (id : FVarId) : R Bind := do
  match (← get).vars.lookup id with
  | some b => Pure.pure b
  | none => fail

def headArgs (e : Expr) : Name × Array Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ => (n, e.getAppArgs)
  | _ => (.anonymous, #[])

def isC (e : Expr) (n : Name) : Bool := e.consumeMData.isConstOf n

def tyOf (e : Expr) : Option Ty :=
  match e.consumeMData with
  | .const ``UInt8 _ => some .u8
  | .const ``UInt32 _ => some .u32
  | .const ``UInt64 _ => some .u64
  | .const ``Nat _ => some .nat
  | .const ``Bool _ => some .bool
  | _ => none

def Ty.name : Ty → String
  | .u8 => "UInt8" | .u32 => "UInt32" | .u64 => "UInt64" | .nat => "Nat" | .bool => "Bool"

/-- `heterogeneous operator, its core lifting instance, prefix of the per-type instance`. -/
def binOps : List (Name × BinOp × Name × String) :=
  [ (``HAdd.hAdd, .add, ``instHAdd, "instAdd"), (``HSub.hSub, .sub, ``instHSub, "instSub"),
    (``HMul.hMul, .mul, ``instHMul, "instMul"), (``HDiv.hDiv, .div, ``instHDiv, "instDiv"),
    (``HMod.hMod, .mod, ``instHMod, "instMod"), (``HAnd.hAnd, .and, ``instHAndOfAndOp, "instAndOp"),
    (``HOr.hOr, .or, ``instHOrOfOrOp, "instOrOp"), (``HXor.hXor, .xor, ``instHXorOfXorOp, "instXorOp"),
    (``HShiftLeft.hShiftLeft, .shl, ``instHShiftLeftOfShiftLeft, "instShiftLeft"),
    (``HShiftRight.hShiftRight, .shr, ``instHShiftRightOfShiftRight, "instShiftRight") ]

/-- `op α β γ inst a b` with `α = β = γ` a supported type and `inst` the core instance. -/
def asBin (e : Expr) : Option (BinOp × Ty × Expr × Expr) := do
  let (n, a) := headArgs e
  let (_, op, lift, pre) ← binOps.find? (·.1 == n)
  guard (a.size == 6)
  let t ← tyOf a[0]!
  guard (tyOf a[1]! == some t && tyOf a[2]! == some t && t != .bool)
  guard (t != .nat || op == .add || op == .mul)
  let (i, ia) := headArgs a[3]!
  guard (i == lift && ia.size == 2)
  guard (isC ia[1]! (Name.mkSimple (pre ++ Ty.name t)))
  some (op, t, a[4]!, a[5]!)

def litOf (e : Expr) : Option (Ty × Nat) := do
  let (n, a) := headArgs e
  guard (n == ``OfNat.ofNat && a.size == 3)
  let t ← tyOf a[0]!
  let .lit (.natVal v) := a[1]!.consumeMData | none
  let (i, ia) := headArgs a[2]!
  let want ← match t with
    | .nat => some ``instOfNatNat
    | .u8 => some ``UInt8.instOfNat
    | .u32 => some ``UInt32.instOfNat
    | .u64 => some ``UInt64.instOfNat
    | .bool => none
  guard (i == want && ia.size == 1 && ia[0]!.consumeMData == .lit (.natVal v))
  guard (v < 2 ^ (match t with | .u8 => 8 | .u32 => 32 | .u64 => 64 | _ => 40))
  some (t, v)

/-- Core `BEq` instances of the integer types. -/
def coreBEq (t : Ty) (inst : Expr) : Bool :=
  let (h, a) := headArgs inst
  (h == ``instBEqOfDecidableEq && a.size == 2 && isC a[1]! (Name.mkSimple ("instDecidableEq" ++ t.name))) ||
  (h == `Std.PreorderPackage.toBEq &&
    (inst.find? fun x => match x with
      | .const c _ => c.components.getLast? == some (Name.mkSimple ("instLinearOrderPackage" ++ t.name))
      | _ => false).isSome &&
    inst.getUsedConstants.all fun c => (`Std).isPrefixOf c || (tyOf (.const c [])).isSome ||
      c.toString.startsWith "_private.Init." || c == Name.mkSimple ("instLinearOrderPackage" ++ t.name))

def casts : List (Name × Ty × Ty) :=
  [ (``UInt64.ofNat, .nat, .u64), (``Nat.toUInt64, .nat, .u64), (``UInt32.ofNat, .nat, .u32),
    (``Nat.toUInt32, .nat, .u32), (``UInt8.ofNat, .nat, .u8), (``Nat.toUInt8, .nat, .u8),
    (``UInt64.toNat, .u64, .nat), (``UInt32.toNat, .u32, .nat), (``UInt8.toNat, .u8, .nat),
    (``UInt32.toUInt64, .u32, .u64), (``UInt8.toUInt64, .u8, .u64), (``UInt8.toUInt32, .u8, .u32),
    (``UInt64.toUInt32, .u64, .u32), (``UInt64.toUInt8, .u64, .u8), (``UInt32.toUInt8, .u32, .u8) ]

/-- A constant of the file being compiled whose value is what runs. -/
def userDefn (env : Environment) (n : Name) : Option DefinitionVal := do
  guard (env.getModuleIdxFor? n).isNone
  guard (Compiler.getImplementedBy? env n).isNone
  guard (getExternAttrData? env n).isNone
  match env.find? n with
  | some (.defnInfo d) => if d.safety == .safe then some d else none
  | _ => none

/-- Field index among the object fields of a structure whose other fields are proofs. -/
def fieldOf (env : Environment) (s proj : Name) : Option Nat := do
  let fields := getStructureFields env s
  let data := fields.filter fun f =>
    match env.find? (s ++ f) with
    | some ci => ci.type.bindingBody!.consumeMData.getAppFn.isConstOf ``Array
    | none => false
  data.findIdx? (fun f => s ++ f == proj)

def arrayOf (e : Expr) : R ArrRef := do
  match e.consumeMData with
  | .fvar id =>
    match ← lookupBind id with
    | .arr a => Pure.pure a
    | _ => fail
  | e =>
    let (n, a) := headArgs e
    need (a.size == 1)
    let .fvar id := a[0]!.consumeMData | fail
    let .struct p s ← lookupBind id | fail
    match fieldOf (← read) s n with
    | some i => Pure.pure { param := p, field := some i }
    | none => fail

partial def value (e : Expr) : R (Exp × Ty) := do
  match e.consumeMData with
  | .fvar id =>
    match ← lookupBind id with
    | .val t i => Pure.pure (.var t i, t)
    | _ => fail
  | .letE _ ty v b _ =>
    let some t := tyOf ty | fail
    let (v', tv) ← value v
    need (tv == t)
    let i ← fresh
    let id : FVarId := ⟨.num `_par (← fresh)⟩
    modify fun s => { s with vars := (id, .val t i) :: s.vars }
    let (b', tb) ← value (b.instantiate1 (.fvar id))
    Pure.pure (.letE i v' b', tb)
  | e => app e
where
  app (e : Expr) : R (Exp × Ty) := do
    if let some (t, v) := litOf e then return (.lit t v, t)
    if let some (op, t, x, y) := asBin e then
      let (x', tx) ← value x
      let (y', ty) ← value y
      need (tx == t && ty == t)
      return (.bin op t x' y', t)
    let (n, a) := headArgs e
    if let some (_, s, d) := casts.find? (·.1 == n) then
      need (a.size == 1)
      let (x, tx) ← value a[0]!
      need (tx == s)
      return (.cast s d x, d)
    if n == ``Bool.true && a.isEmpty then return (.lit .bool 1, .bool)
    if n == ``Bool.false && a.isEmpty then return (.lit .bool 0, .bool)
    if n == ``Bool.not && a.size == 1 then
      let (x, _) ← value a[0]!
      return (.not x, .bool)
    if (n == ``Bool.and || n == ``Bool.or) && a.size == 2 then
      let (x, _) ← value a[0]!
      let (y, _) ← value a[1]!
      return (.bin (if n == ``Bool.and then .and else .or) .bool x y, .bool)
    if (n == ``BEq.beq || n == ``bne) && a.size == 4 then
      let some t := tyOf a[0]! | fail
      need (coreBEq t a[1]!)
      let (x, tx) ← value a[2]!
      let (y, ty) ← value a[3]!
      need (tx == t && ty == t)
      let c := Exp.cmp .eq t x y
      return (if n == ``bne then .not c else c, .bool)
    if n == ``ite && a.size == 5 then
      let some t := tyOf a[0]! | fail
      let c ← cond a[1]! a[2]!
      let (x, tx) ← value a[3]!
      let (y, ty) ← value a[4]!
      need (tx == t && ty == t)
      return (.ite t c x y, t)
    if n == ``dite && a.size == 5 then
      let some t := tyOf a[0]! | fail
      let c ← cond a[1]! a[2]!
      let (bx, _) ← openLam a[3]! .proof
      let (byy, _) ← openLam a[4]! .proof
      let (x, tx) ← value bx
      let (y, ty) ← value byy
      need (tx == t && ty == t)
      return (.ite t c x y, t)
    if n == ``Array.size && a.size == 2 then
      let r ← arrayOf a[1]!
      need (!r.bytes)
      return (.size r, .nat)
    if n == ``ByteArray.size && a.size == 1 then
      let r ← arrayOf a[0]!
      need r.bytes
      return (.size r, .nat)
    if n == ``GetElem.getElem && a.size == 8 then
      let r ← arrayOf a[5]!
      let (i, ti) ← value a[6]!
      need (ti == .nat)
      let (inst, _) := headArgs a[4]!
      need (inst == if r.bytes then `ByteArray.instGetElemNatUInt8LtSize else `Array.instGetElemNatLtSize)
      let t := if r.bytes then Ty.u8 else Ty.u32
      return (.read r t i false, t)
    if n == ``GetElem?.getElem! && a.size == 8 then
      let r ← arrayOf a[6]!
      need (!r.bytes)
      let (i, ti) ← value a[7]!
      need (ti == .nat)
      need ((headArgs a[4]!).1 == `Array.instGetElem?NatLtSize)
      need (isC a[5]! `instInhabitedUInt32)
      return (.read r .u32 i true, .u32)
    if n == ``Nat.fold && a.size == 4 then
      let some t := tyOf a[0]! | fail
      let (cnt, tn) ← value a[1]!
      need (tn == .nat)
      let (z, tz) ← value a[3]!
      need (tz == t)
      let i ← fresh
      let acc ← fresh
      let (b, _) ← openLam a[2]! (.val .nat i)
      let (b, _) ← openLam b .proof
      let (b, _) ← openLam b (.val t acc)
      let (b', tb) ← value b
      need (tb == t)
      return (.loop t cnt i acc z b', t)
    userCall n a
  cond (p inst : Expr) : R Exp := do
    let (pn, pa) := headArgs p
    let (dn, da) := headArgs inst
    if pn == ``Eq && pa.size == 3 then
      let some t := tyOf pa[0]! | fail
      if t == .bool then
        need (isC pa[2]! ``Bool.true && dn == ``instDecidableEqBool)
        let (x, tx) ← value pa[1]!
        need (tx == .bool)
        return x
      need (dn == Name.mkSimple ("instDecidableEq" ++ t.name) && da == #[pa[1]!, pa[2]!])
      let (x, tx) ← value pa[1]!
      let (y, ty) ← value pa[2]!
      need (tx == t && ty == t)
      return .cmp .eq t x y
    need (pa.size == 4)
    let some t := tyOf pa[0]! | fail
    need (t != .bool)
    need (isC pa[1]! (Name.mkSimple ((if pn == ``LE.le || pn == ``GE.ge then "instLE" else "instLT") ++ t.name)))
    let (op, strict, x, y) ←
      if pn == ``LE.le then Pure.pure (CmpOp.le, false, pa[2]!, pa[3]!)
      else if pn == ``GE.ge then Pure.pure (CmpOp.le, false, pa[3]!, pa[2]!)
      else if pn == ``LT.lt then Pure.pure (CmpOp.lt, true, pa[2]!, pa[3]!)
      else if pn == ``GT.gt then Pure.pure (CmpOp.lt, true, pa[3]!, pa[2]!)
      else fail
    need (dn == Name.str (Name.mkSimple t.name) (if strict then "decLt" else "decLe") && da == #[x, y])
    let (x', tx) ← value x
    let (y', ty) ← value y
    need (tx == t && ty == t)
    return .cmp op t x' y'
  /-- Unfold a non-recursive function of the file being compiled. -/
  userCall (n : Name) (a : Array Expr) : R (Exp × Ty) := do
    let some d := userDefn (← read) n | fail
    need ((← get).depth < 8)
    modify fun s => { s with depth := s.depth + 1 }
    let mut body := d.value
    let mut lets : List (Nat × Exp) := []
    for x in a do
      match x.consumeMData with
      | .fvar id =>
        let b ← lookupBind id
        let (b', _) ← openLam body b
        body := b'
      | _ =>
        let (v, t) ← value x
        let i ← fresh
        let (b', _) ← openLam body (.val t i)
        body := b'
        lets := (i, v) :: lets
    let (r, t) ← value body
    modify fun s => { s with depth := s.depth - 1 }
    return (lets.foldl (fun acc (i, v) => .letE i v acc) r, t)

/-! ## Outer shapes -/

/-- A step before the operator of the reduction is known. -/
inductive Contrib where
  | idn
  | val (e : Exp)
  | letE (i : Nat) (v : Exp) (c : Contrib)
  | ite (c : Exp) (a b : Contrib)
  deriving Inhabited

def Contrib.toExp (t : Ty) (idn : Nat) : Contrib → Exp
  | .idn => .lit t idn
  | .val e => e
  | .letE i v c => .letE i v (c.toExp t idn)
  | .ite c a b => .ite t c (a.toExp t idn) (b.toExp t idn)

def joinOp (a b : Option BinOp) : R (Option BinOp) :=
  match a, b with
  | none, x => Pure.pure x
  | x, none => Pure.pure x
  | some x, some y => if x == y then Pure.pure (some x) else fail

/-- The step must be `acc ⊕ e`, possibly under `let` and `if`, with `acc` nowhere else. -/
partial def contrib (t : Ty) (acc : FVarId) (e : Expr) : R (Option BinOp × Contrib) := do
  let e := e.consumeMData
  if e == .fvar acc then return (none, .idn)
  if let .letE _ ty v b _ := e then
    need (!v.containsFVar acc)
    let some tv := tyOf ty | fail
    let (v', tv') ← value v
    need (tv == tv')
    let i ← fresh
    let id : FVarId := ⟨.num `_par (← fresh)⟩
    modify fun s => { s with vars := (id, .val tv i) :: s.vars }
    let (op, c) ← contrib t acc (b.instantiate1 (.fvar id))
    return (op, .letE i v' c)
  if let some (op, ot, x, y) := asBin e then
    if op == .add || op == .xor || op == .and || op == .or then
      let other? :=
        if x.consumeMData == .fvar acc && !y.containsFVar acc then some y
        else if y.consumeMData == .fvar acc && !x.containsFVar acc then some x
        else none
      if let some other := other? then
        need (ot == t)
        let (v, tv) ← value other
        need (tv == t)
        return (some op, .val v)
  let (n, a) := headArgs e
  if (n == ``ite || n == ``dite) && a.size == 5 then
    need (!a[1]!.containsFVar acc)
    let c ← value.cond a[1]! a[2]!
    let x ← if n == ``dite then (do Pure.pure (← openLam a[3]! .proof).1) else Pure.pure a[3]!
    let y ← if n == ``dite then (do Pure.pure (← openLam a[4]! .proof).1) else Pure.pure a[4]!
    let (o1, c1) ← contrib t acc x
    let (o2, c2) ← contrib t acc y
    return (← joinOp o1 o2, .ite c c1 c2)
  fail

def identity (op : BinOp) (t : Ty) : Nat :=
  match op with
  | .and => 2 ^ (match t with | .u8 => 8 | .u32 => 32 | _ => 64) - 1
  | _ => 0

/-- Counts a parallel loop may run over: a length the program already has. -/
def wholeCount : Exp → Bool
  | .cast .u64 .nat (.var .u64 k) => k < 16
  | .var .nat k => k < 16
  | .size _ => true
  | .lit .nat _ => true
  | _ => false

/-- The elements of a chain of `map` and `filter` over a parameter array: array, filter, element. -/
partial def chain (i : Nat) (e : Expr) : R (ArrRef × Exp × List (Nat × Exp) × Exp × Ty) := do
  let (n, a) := headArgs e
  if n == ``Array.map && a.size == 4 then
    let (src, keep, lets, el, te) ← chain i a[2 + 1]!
    let some ta := tyOf a[0]! | fail
    let some tb := tyOf a[1]! | fail
    need (ta == te)
    let x ← fresh
    let (b, _) ← openLam a[2]! (.val ta x)
    let (v, tv) ← value b
    need (tv == tb)
    return (src, keep, lets ++ [(x, el)], v, tb)
  if n == ``Array.filter && a.size == 5 then
    need (litOf a[3]! == some (.nat, 0))
    let (sn, sa) := headArgs a[4]!
    need (sn == ``Array.size && sa.size == 2 && sa[1]! == a[2]!)
    let (src, keep, lets, el, te) ← chain i a[2]!
    let x ← fresh
    let (b, _) ← openLam a[1]! (.val te x)
    let (p, tp) ← value b
    need (tp == .bool)
    let keep' : Exp := .bin .and .bool keep (lets.foldr (fun (j, v) acc => .letE j v acc) (.letE x el p))
    return (src, keep', lets, el, te)
  let src ← arrayOf e
  need (!src.bytes)
  return (src, .lit .bool 1, [], .read src .u32 (.var .nat i) false, .u32)

def reduceOuter (body : Expr) : R Outer := do
  let (n, a) := headArgs body
  if n == ``Nat.fold && a.size == 4 then
    let some t := tyOf a[0]! | fail
    need (t == .u64 || t == .u32)
    let (cnt, _) ← value a[1]!
    need (wholeCount cnt)
    let i ← fresh
    let (b, _) ← openLam a[2]! (.val .nat i)
    let (b, _) ← openLam b .proof
    let (b, acc) ← openLam b .acc
    let (some op, c) ← contrib t acc b | fail
    need (litOf a[3]! == some (t, identity op t))
    return .reduce op t cnt i (c.toExp t (identity op t))
  if n == ``List.foldl && a.size == 5 then
    let some t := tyOf a[0]! | fail
    need ((t == .u64 || t == .u32) && tyOf a[1]! == some .nat)
    let (rn, ra) := headArgs a[4]!
    need (rn == ``List.range && ra.size == 1)
    let (cnt, _) ← value ra[0]!
    need (wholeCount cnt)
    let i ← fresh
    let (b, acc) ← openLam a[2]! .acc
    let (b, _) ← openLam b (.val .nat i)
    let (some op, c) ← contrib t acc b | fail
    need (litOf a[3]! == some (t, identity op t))
    return .reduce op t cnt i (c.toExp t (identity op t))
  if n == ``Array.foldl && a.size == 7 then
    let some te := tyOf a[0]! | fail
    let some t := tyOf a[1]! | fail
    need (t == .u64 || t == .u32)
    need (litOf a[5]! == some (.nat, 0))
    let (sn, sa) := headArgs a[6]!
    need (sn == ``Array.size && sa.size == 2 && sa[1]! == a[4]!)
    let i ← fresh
    let (src, keep, lets, el, te') ← chain i a[4]!
    need (te == te')
    let x ← fresh
    let (b, acc) ← openLam a[2]! .acc
    let (b, _) ← openLam b (.val te x)
    let (some op, c) ← contrib t acc b | fail
    need (litOf a[3]! == some (t, identity op t))
    let step : Exp := .letE x el (c.toExp t (identity op t))
    let step := lets.foldr (fun (j, v) acc => .letE j v acc) step
    let step := if keep == .lit .bool 1 then step
      else
        let full := lets.foldr (fun (j, v) acc => .letE j v acc) keep
        .ite t full step (.lit t (identity op t))
    return .reduce op t (.size src) i step
  fail

/-- `out.push e` with `out` not in `e`. -/
def pushOf (out : FVarId) (e : Expr) : R Expr := do
  let (n, a) := headArgs e
  need (n == ``Array.push && a.size == 3 && a[1]!.consumeMData == .fvar out && !a[2]!.containsFVar out)
  Pure.pure a[2]!

def buildOuter (body : Expr) : R Outer := do
  let (n, a) := headArgs body
  if n == ``Nat.fold && a.size == 4 then
    let (cnt, _) ← value a[1]!
    need (wholeCount cnt)
    let (zn, za) := headArgs a[3]!
    need ((zn == ``Array.emptyWithCapacity || zn == ``Array.mkEmpty) && za.size == 2)
    let _ ← value za[1]!
    let i ← fresh
    let (b, _) ← openLam a[2]! (.val .nat i)
    let (b, _) ← openLam b .proof
    let (b, out) ← openLam b .acc
    let (bn, ba) := headArgs b
    if bn == ``Nat.fold && ba.size == 4 then
      need (ba[3]!.consumeMData == .fvar out && !ba[1]!.containsFVar out && !ba[2]!.containsFVar out)
      let (m, _) ← value ba[1]!
      need (wholeCount m)
      let j ← fresh
      let (c, _) ← openLam ba[2]! (.val .nat j)
      let (c, _) ← openLam c .proof
      let (c, out2) ← openLam c .acc
      let el ← pushOf out2 c
      need (!el.containsFVar out)
      let (v, tv) ← value el
      need (tv == .u32)
      return .build cnt i (some (m, j)) v
    let (v, tv) ← value (← pushOf out b)
    need (tv == .u32)
    return .build cnt i none v
  if n == ``Array.map && a.size == 4 then
    need (tyOf a[1]! == some .u32)
    let i ← fresh
    let (sn, sa) := headArgs a[3]!
    if sn == ``Array.range && sa.size == 1 then
      let (cnt, _) ← value sa[0]!
      need (wholeCount cnt)
      need (tyOf a[0]! == some .nat)
      let (b, _) ← openLam a[2]! (.val .nat i)
      let (v, tv) ← value b
      need (tv == .u32)
      return .build cnt i none v
    let src ← arrayOf a[3]!
    need (!src.bytes && tyOf a[0]! == some .u32)
    let x ← fresh
    let (b, _) ← openLam a[2]! (.val .u32 x)
    let (v, tv) ← value b
    need (tv == .u32)
    return .build (.size src) i none (.letE x (.read src .u32 (.var .nat i) false) v)
  fail

def paramKind (env : Environment) (t : Expr) (i : Nat) : Option (PKind × Bind) :=
  match t.consumeMData with
  | .const ``UInt64 _ => some (.u64, .val .u64 i)
  | .const ``Nat _ => some (.nat, .val .nat i)
  | .const ``ByteArray _ => some (.bytes, .arr { param := i, bytes := true })
  | .app (.const ``Array _) e =>
    if tyOf e == some .u32 then some (.array, .arr { param := i }) else none
  | .const s _ =>
    if (env.getModuleIdxFor? s).isNone && isStructure env s then some (.struct, .struct i s) else none
  | _ => none

partial def outer : Expr → Array PKind → R Plan
  | .lam _ t body bi, ps => do
    need bi.isExplicit
    let some (k, b) := paramKind (← read) t ps.size | fail
    let (body', _) ← openLam (.lam `x t body bi) b
    outer body' (ps.push k)
  | .mdata _ e, ps => outer e ps
  | body, ps => do
    need (!ps.isEmpty && ps.size ≤ 8)
    modify fun s => { s with next := s.next + 8 }
    let o ← fun env s =>
      match reduceOuter body env s with
      | some r => some r
      | none => buildOuter body env s
    Pure.pure { params := ps.toList, outer := o }

/-- Recognise the definition `n`. `next` starts above the parameter numbers. -/
def recognise (env : Environment) (n : Name) : Option Plan := do
  let d ← userDefn env n
  guard d.levelParams.isEmpty
  let (p, _) ← (outer d.value #[] env).run { next := 16 }
  some p

end LeanNative.Par
