import LeanNative.Transform.InlineCases

/-! Single-use PAPs. Match the entire producer/consumer window atomically: a
failed match never commits a partial deletion. Arity includes fixed arguments. -/
namespace LeanNative.Transform.ClosureUnbox

open LeanNative.IR LeanNative.IR.LNIR0

abbrev Types := List (VarId × LNIRType)
/-- Keep the formal order and body together: position zero is the only
boxed capture position currently eligible for specialization. -/
abbrev WTable := List Decl

def wrappers (m : Module) : WTable :=
  if m.decls.any (fun d => d.name.startsWith "lean_native_rt_") then [] else
  m.decls.filter fun d => !d.recursive && d.retTy == .obj &&
    !d.body.callees.contains d.name &&
    !(m.externSigs.any (·.1 == d.name)) && (m.decls.filter (·.name == d.name)).length == 1 &&
    InlineCases.noDupVars (d.params.map (·.id))

structure CInfo where
  target : Decl
  closure : VarId
  temps : List VarId
  caps : List VarId

def sets? (c : VarId) (i : Nat) : Nat → Code → Option (List VarId × List VarId × Code)
  | 0, k => some ([], [], k)
  | n+1, .letLit j (.scalar .i32) (.word .i32 ix)
      (.call u .unit "lean_native_rt_closure_set" [f, idx, x] k) => do
    guard (ix.toNat == i && f == c && j == idx)
    let (ts, xs, rest) ← sets? c (i+1) n k
    return (j :: u :: ts, x :: xs, rest)
  | _, _ => none

def producer? (wt : WTable) : Code → Option (CInfo × Code)
  | .letOp p .obj (.fnAddr sym) [] (.letLit ar (.scalar .i32) (.word .i32 a)
      (.letLit nf (.scalar .i32) (.word .i32 n)
      (.call c .obj "lean_native_rt_alloc_closure" args k))) => do
    let d ← wt.find? (·.name == sym)
    guard (args == [p, ar, nf] && a.toNat == d.params.length && n.toNat < a.toNat)
    let (ts, xs, rest) ← sets? c 0 n.toNat k
    let temps := p :: ar :: nf :: c :: ts
    guard (InlineCases.noDupVars temps && !xs.any temps.contains)
    return (⟨d, c, temps, xs⟩, rest)
  | _ => none

def valid (tys : Types) (x : VarId) (t : LNIRType) : Bool :=
  tys.lookup x == some t && match t with
  | .scalar s => s.byteSize ≤ 8
  | .obj => true
  | .unit => false

/-- A freshly allocated scalar box may replace the first formal only if
the wrapper reads field zero, consumes the box once and never uses it again. -/
def specialize? (base dst src : VarId) (s : ScalarTy) (heapBox : Bool) (d : Decl) (args : List VarId)
    (k : Code) : Option Code := do
  let cap :: ps := d.params | none
  let .letOp v (.scalar t) op [x] rest := d.body | none
  guard (cap.ty == .obj && !cap.borrow && x == cap.id && v != x && t == s)
  let body ← if heapBox then do
      guard (op == .projScalar 0 s)
      let .rcDec y 1 body := rest | none
      guard (y == x)
      pure body
    else do
      guard (s.bits ≤ 32 && op == .unbox s)
      pure rest
  guard (!body.usesVar x)
  let tail ← InlineCases.spliceSingleRet? dst .obj k (InlineCases.shiftCode base 0 body)
  return InlineCases.bindCopies ((ps.zip args).map fun (p, a) => (p.id + base, p.ty, a))
    (.letOp (v + base) (.scalar s) .copy [src] tail)

def rewrite? (wt : WTable) (tys : Types) (base : Nat) (code : Code)
    (box : Option (VarId × VarId × ScalarTy × Bool) := none) : Option Code := do
  let (ci, rest) ← producer? wt code
  let d := ci.target
  let scalarCaps := ci.caps.all fun x => match tys.lookup x with
    | some (.scalar s) => s.byteSize ≤ 8
    | _ => false
  if box.isNone && scalarCaps && rest.isCallFree && !ci.temps.any (fun x => rest.usesVar x) &&
      !ci.caps.any (fun x => rest.usesVar x) &&
      ((d.params.zip ci.caps).all fun (p, x) => valid tys x p.ty) then
    return rest
  let .call dst .obj fn (f :: args) k := rest | none
  let allArgs := ci.caps ++ args
  guard (f == ci.closure && !args.isEmpty && args.length ≤ 16 &&
    fn == s!"lean_native_rt_apply_{args.length}" && allArgs.length == d.params.length &&
    !ci.temps.any (fun x => x == dst || args.contains x || k.usesVar x) &&
    ((d.params.zip allArgs).all fun (p, x) => valid tys x p.ty))
  match box with
  | none =>
    guard (scalarCaps && d.params.all fun p => !p.borrow)
    return .call dst .obj d.name allArgs k
  | some (b, src, s, heapBox) =>
    guard (ci.caps == [b] && !args.contains b && !k.usesVar b && b != dst &&
      !ci.temps.contains src && valid tys src (.scalar s))
    specialize? base dst src s heapBox d args k

/-- Recurse on the original spine only. No facts cross a control-flow merge. -/
def closureUnboxCode (wt : WTable) (base : Nat) (tys : Types) : Code → Code
  | .letLit x t l k => .letLit x t l (closureUnboxCode wt base ((x,t)::tys) k)
  | .letOp x t op xs k =>
    let rest := fun _ : Unit => Code.letOp x t op xs (closureUnboxCode wt base ((x,t)::tys) k)
    match op, t, xs with
    | .box s, .obj, [src] => match rewrite? wt ((x,.obj)::tys) base k (some (x,src,s,false)) with
      | some c => c
      | none => rest ()
    | .fnAddr _, _, _ => match rewrite? wt tys base (.letOp x t op xs k) with
      | some c => c
      | none => rest ()
    | _, _, _ => rest ()
  | .alloc x tag os ss k =>
    let next := (x, LNIRType.obj)::tys
    let rest := fun _ : Unit => Code.alloc x tag os ss (closureUnboxCode wt base next k)
    match tag, os, ss with
    | 0, [], [(src,s)] => match rewrite? wt next base k (some (x,src,s,true)) with
      | some c => c
      | none => rest ()
    | _, _, _ => rest ()
  | .reuse x slot tag os ss k => .reuse x slot tag os ss (closureUnboxCode wt base ((x,.obj)::tys) k)
  | .rcInc x n k => .rcInc x n (closureUnboxCode wt base tys k)
  | .rcDec x n k => .rcDec x n (closureUnboxCode wt base tys k)
  | .call x t fn xs k => .call x t fn xs (closureUnboxCode wt base ((x,t)::tys) k)
  | .jp j ps body k => .jp j ps (closureUnboxCode wt base ((ps.map fun p => (p.id,p.ty)) ++ tys) body)
      (closureUnboxCode wt base tys k)
  | c => c

def runDecl (wt : WTable) (d : Decl) : Decl :=
  { d with body := closureUnboxCode wt (d.maxVar + 1) (d.params.map fun p => (p.id,p.ty)) d.body }

def hasProducer (m : Module) : Bool :=
  m.decls.any fun d => d.body.callees.contains "lean_native_rt_alloc_closure"

def runModule (m : Module) : Module :=
  if hasProducer m then
    let wt := wrappers m
    { m with decls := m.decls.map (runDecl wt) }
  else m

end LeanNative.Transform.ClosureUnbox
