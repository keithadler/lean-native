import LeanNative.Transform.CopyForward

/-! Fold fresh scalar record initialization before projection forwarding.
Only accept the straight-line, layout-order byte setters emitted by `sset`.
`uset` takes a slot index, not a byte offset, and is deliberately separate.
Keep the literal and replace the call by a unit binding so that even captured
continuations have exactly the original environment. -/
namespace LeanNative.Transform.FoldScalarInit
open LeanNative.IR LeanNative.IR.LNIR0

def shim : ScalarTy → Option String
  | .i8 => some "lean_native_rt_ctor_set_uint8"
  | .i16 => some "lean_native_rt_ctor_set_uint16"
  | .i32 => some "lean_native_rt_ctor_set_uint32"
  | .i64 => some "lean_native_rt_ctor_set_uint64"
  | _ => none

abbrev Facts := List (VarId × LNIRType × Bool)
abbrev Slots := List (VarId × ScalarTy)

def extend (ts : Facts) (ps : CopyForward.Types) : Facts :=
  ps.map (fun p => (p.1, p.2, false)) ++ ts

def known (ts : Facts) (x : VarId) (s : ScalarTy) (zero : Bool) : Bool :=
  match ts.filter (·.1 == x) with
  | [(_, t, z)] => t == .scalar s && (!zero || z)
  | _ => false

/-- Require a local consumer: only projections may read the object before the unique drop. -/
def localUse (d : VarId) : Code → Bool
  | .letOp y (.scalar t) (.projScalar _ s) [x] k =>
    y != d && (x != d || t == s) && localUse d k
  | .letLit y _ _ k => y != d && localUse d k
  | .letOp y _ _ args k => y != d && !args.contains d && localUse d k
  | .rcDec x 1 k => x == d && !k.usesVar d
  | _ => false

def safeStep (ts : Facts) (z i r x : VarId) (s : ScalarTy) (k : Code) : Bool :=
  known ts z s true && known ts x s false && i != r &&
  !ts.any (fun p => p.1 == i || p.1 == r) && !k.usesVar r && !k.usesVar i &&
  !CopyForward.bindsVar k r && !CopyForward.bindsVar k i && !CopyForward.bindsVar k x

/-- The cursor advances by one complete field per call. The base case checks
that no further writes or aliases precede the drop. -/
def collect (ds : List Decl) (ts : Facts) (d : VarId) (pos : Nat) (bound : List VarId) :
    Slots → Code → Option (Slots × Code)
  | [], k => if localUse d k then some ([], k) else none
  | (z,s)::ss, .letLit i (.scalar .i32) (.word .i32 off) (.call r .unit fn [a,b,x] k) =>
    if a = d ∧ b = i ∧ i ≠ d ∧ r ≠ d ∧ x ≠ i ∧ x ∉ bound ∧ i ∉ bound ∧ r ∉ bound ∧ shim s = some fn ∧
        ds.find? (·.name == fn) = none ∧ (ScalarTy.i32.clamp off).toNat = pos ∧
        off.toNat = pos ∧ pos % s.byteSize = 0 ∧ safeStep ts z i r x s k then
      match collect ds ts d (pos + s.byteSize) (r::i::bound) ss k with
      | some (vs, body) => some ((x,s)::vs,
          .letLit i (.scalar .i32) (.word .i32 off) (.letLit r .unit .unit body))
      | none => none
    else none
  | _, _ => none

def window (ds : List Decl) (ts : Facts) (d : VarId) (tag : Nat) (os : List VarId)
    (ss : Slots) (k : Code) : Code :=
  if os = [] ∧ !ss.isEmpty ∧ !ts.any (·.1 == d) ∧ !CopyForward.bindsVar k d then
    match collect ds ts d 0 [d] ss k with
    | some (vs, body) => .alloc d tag [] vs body
    | none => .alloc d tag os ss k
  else .alloc d tag os ss k

def isZero : LNIRType → Lit → Bool
  | .scalar t, .word s w => t == s && w == 0
  | _, _ => false

/-- Shared bottom-up traversal. Each rule sees already rewritten children and
only the facts in lexical scope outside its window. -/
structure Rule where
  alloc : Facts → VarId → Nat → List VarId → Slots → Code → Code := fun _ => Code.alloc
  join : Facts → JoinPointId → List Param → Code → Code → Code := fun _ => Code.jp

mutual
def foldCode (ds : Rule) (ts : Facts) : Code → Code
  | .letLit d t l k => .letLit d t l (foldCode ds ((d,t,isZero t l)::ts) k)
  | .letOp d t op args k => .letOp d t op args (foldCode ds ((d,t,false)::ts) k)
  | .alloc d tag os ss k => ds.alloc ts d tag os ss (foldCode ds ((d,.obj,false)::ts) k)
  | .reuse d slot tag os ss k => .reuse d slot tag os ss (foldCode ds ((d,.obj,false)::ts) k)
  | .rcInc x n k => .rcInc x n (foldCode ds ts k)
  | .rcDec x n k => .rcDec x n (foldCode ds ts k)
  | .call d t f args k => .call d t f args (foldCode ds ((d,t,false)::ts) k)
  | .cases x as df => .cases x (foldAlts ds ts as) (foldOpt ds ts df)
  | .jp i ps b k => ds.join ts i ps (foldCode ds (extend ts (CopyForward.params [] ps)) b) (foldCode ds ts k)
  | .guard c f r => .guard c (foldCode ds ts f) (foldCode ds ts r)
  | .ret x => .ret x
  | .jmp i args => .jmp i args
  | .unreachable => .unreachable
def foldAlts (ds : Rule) (ts : Facts) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (foldCode ds ts b) :: foldAlts ds ts as
  | .ctorAlt t os ss b :: as =>
    .ctorAlt t os ss (foldCode ds (extend ts (CopyForward.fields [] os ss)) b) :: foldAlts ds ts as
def foldOpt (ds : Rule) (ts : Facts) : Option Code → Option Code
  | none => none
  | some b => some (foldCode ds ts b)
end

def applyDecl (rules : Decl → Rule) (d : Decl) : Decl :=
  { d with body := foldCode (rules d) (extend [] (CopyForward.params [] d.params)) d.body }

def applyModule (rules : Decl → Rule) (m : Module) : Module :=
  { m with decls := m.decls.map (applyDecl rules) }

def initRule (ds : List Decl) : Decl → Rule := fun _ => { alloc := window ds }

def runDecl (ds : List Decl) := applyDecl (initRule ds)
def runModule (m : Module) := applyModule (initRule m.decls) m

end LeanNative.Transform.FoldScalarInit
