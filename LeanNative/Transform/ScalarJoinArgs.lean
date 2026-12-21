import LeanNative.Transform.JoinInit
import LeanNative.Transform.UnboxScalarTuple

/-! Factor a fresh two-field allocation through a literal dispatch. The intermediate
join rebuilds the identical object from its two scalar arguments. The ordinary
verified tuple pass then forwards projections and deletes the balanced pair.
No speculative edge rewrite survives a failed check on another arm. -/
namespace LeanNative.Transform.ScalarJoinArgs
open LeanNative.IR LeanNative.IR.LNIR0 FoldScalarInit

structure Layout where
  tag : Nat
  first : ScalarTy
  second : ScalarTy

def Layout.slots (l : Layout) (x y : VarId) : Slots := [(x,l.first),(y,l.second)]
def Layout.params (l : Layout) (n : VarId) : List Param :=
  [{id := n, ty := .scalar l.first}, {id := n+1, ty := .scalar l.second}]

def layout : Code → Option Layout
  | .letLit _ _ _ k | .letOp _ _ _ _ k => layout k
  | .cases _ (.litAlt _ k :: _) none => layout k
  | .alloc _ tag [] [(_,s),(_,t)] _ => some ⟨tag,s,t⟩
  | _ => none

/-- Exclude recursive edges, nested joins and reads of the two new names. -/
def clean (n : VarId) (xs : List VarId) : Bool := !xs.contains n && !xs.contains (n+1)
def linear (n : VarId) : Code → Bool
  | .letLit _ _ _ k => linear n k
  | .letOp _ _ _ xs k | .call _ _ _ xs k => clean n xs && linear n k
  | .rcDec x _ k => clean n [x] && linear n k
  | .ret x => clean n [x]
  | _ => false

/-- A jump discards the arm environment. Never let a use of an arm-local
name in the consumer masquerade as a captured value. -/
def inScope (xs : List VarId) : Code → Bool
  | .letLit d _ _ k => inScope (d::xs) k
  | .letOp d _ _ args k | .call d _ _ args k => args.all xs.contains && inScope (d::xs) k
  | .rcDec x _ k => xs.contains x && inScope xs k
  | .ret x => xs.contains x
  | _ => false

def consumer (l : Layout) (p : VarId) : Code → Bool
  | .letLit _ _ _ k => consumer l p k
  | .letOp _ ty op args k =>
    let ok := if args.contains p then
      match ty, op, args with
      | .scalar t, .projScalar off s, [_] =>
        t == s && (UnboxScalarTuple.lookupScalarVarAtByte? off s (l.slots 0 1)).isSome
      | _, _, _ => false
    else op != .isShared
    ok && consumer l p k
  | .rcDec x 1 k => x == p && !k.usesVar p
  | _ => false

def edge (ds : List Decl) (l : Layout) (j : JoinPointId) (ts : Facts)
    (d tag : Nat) (os : List VarId) (ss : Slots) (k : Code) : Option Code :=
  if tag = l.tag ∧ os = [] ∧ ss.map Prod.snd = [l.first,l.second] ∧
      !ts.any (·.1 == d) ∧ ss.all (fun a => known ts a.1 a.2 false) then
    match JoinInit.sources ds ts d j ss k with
    | some [(x,s),(y,t)] =>
      if s = l.first ∧ t = l.second ∧ known ts x s false ∧ known ts y t false then
        some (.jmp j [x,y])
      else none
    | _ => none
  else none

mutual
def edges (ds : List Decl) (l : Layout) (j : JoinPointId) (ts : Facts) : Code → Option Code
  | .letLit d t v k => (edges ds l j ((d,t,isZero t v)::ts) k).map (.letLit d t v)
  | .letOp d t op xs k =>
    if xs.all (ts.map Prod.fst).contains then
      (edges ds l j ((d,t,false)::ts) k).map (.letOp d t op xs)
    else none
  | .alloc d tag os ss k => edge ds l j ts d tag os ss k
  | .cases x as none =>
    if (ts.map Prod.fst).contains x then (arms ds l j ts as).map (fun bs => .cases x bs none)
    else none
  | _ => none
def arms (ds : List Decl) (l : Layout) (j : JoinPointId) (ts : Facts) :
    List (Alt Code) → Option (List (Alt Code))
  | [] => some []
  | .litAlt v b :: as => do
    let b' ← edges ds l j ts b
    let rest ← arms ds l j ts as
    return .litAlt v b' :: rest
  | _ => none
end

def factor (ds : List Decl) (base : Nat) (ts : Facts) (j : JoinPointId)
    (ps : List Param) (b k : Code) : Code :=
  let original := Code.jp j ps b k
  match ps, layout k with
  | [p], some l =>
    let n := base + 2 * p.id
    if p.ty = .obj ∧ p.borrow = false ∧ !ts.any (·.1 == p.id) ∧ !k.usesVar p.id ∧
        l.first.byteSize % l.second.byteSize = 0 ∧ linear n b ∧ consumer l p.id b ∧
        inScope (p.id :: ts.map Prod.fst) b then
      match edges ds l j ts k with
      | some k' => .jp j (l.params n) (.alloc p.id l.tag [] (l.slots n (n+1)) b) k'
      | none => original
    else original
  | _, _ => original

/-- Global binder uniqueness also gives disjoint fresh pairs for sibling joins. -/
def rules (ds : List Decl) (d : Decl) : Rule :=
  if (d.params.map Param.id ++ CopyForward.binders d.body).Nodup then
    { join := factor ds (d.maxVar + 1) }
  else {}

def factorModule (m : Module) := applyModule (rules m.decls) m
def runModule (m : Module) := UnboxScalarTuple.runModule (factorModule m)

end LeanNative.Transform.ScalarJoinArgs
