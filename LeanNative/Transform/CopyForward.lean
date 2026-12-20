import LeanNative.IR.LNIR0

namespace LeanNative.Transform.CopyForward
open LeanNative.IR LeanNative.IR.LNIR0

/- Include pattern and join parameters: a substitution must survive every branch,
   including a jump back into a captured environment. -/
mutual
def binders : Code → List VarId
  | .letLit d _ _ k | .letOp d _ _ _ k | .alloc d _ _ _ k | .reuse d _ _ _ _ k
  | .call d _ _ _ k => d :: binders k
  | .rcInc _ _ k | .rcDec _ _ k => binders k
  | .cases _ as df => altBinders as ++ optBinders df
  | .jp _ ps b k => ps.map Param.id ++ binders b ++ binders k
  | .guard _ f r => binders f ++ binders r
  | .ret _ | .unreachable | .jmp .. => []
def altBinders : List (Alt Code) → List VarId
  | [] => []
  | .litAlt _ b :: as => binders b ++ altBinders as
  | .ctorAlt _ os ss b :: as => os ++ ss.map Prod.fst ++ binders b ++ altBinders as
def optBinders : Option Code → List VarId
  | none => []
  | some b => binders b
end

def bindsVar (k : Code) (x : VarId) : Bool := (binders k).contains x
abbrev Types := List (VarId × LNIRType)
abbrev Rename := VarId → VarId

def params (ts : Types) (ps : List Param) : Types :=
  ps.foldl (fun t p => (p.id, p.ty) :: t) ts

def fields (ts : Types) (os : List VarId) (ss : List (VarId × ScalarTy)) : Types :=
  ss.foldl (fun t p => (p.1, .scalar p.2) :: t) (os.foldl (fun t x => (x, .obj) :: t) ts)

def candidate (ts : Types) (d : VarId) (ty : LNIRType) (k : Code) : PrimOp → List VarId → Option VarId
  | .copy, [s] =>
    if ts.lookup s = some ty ∧ bindsVar k d = false ∧ bindsVar k s = false then some s else none
  | _, _ => none

/- Accumulate substitutions in one traversal. Types are keyed by original names;
    even a deleted copy introduces its checked type for subsequent copies. -/
mutual
def forward (ts : Types) (σ : Rename) : Code → Code
  | .letLit d t l k => .letLit d t l (forward ((d,t)::ts) σ k)
  | .letOp d t op args k =>
    match candidate ts d t k op args with
    | some s => forward ((d,t)::ts) (fun x => if x = d then σ s else σ x) k
    | none => .letOp d t op (args.map σ) (forward ((d,t)::ts) σ k)
  | .alloc d tag os ss k => .alloc d tag (os.map σ) (ss.map fun p => (σ p.1, p.2))
      (forward ((d,.obj)::ts) σ k)
  | .reuse d slot tag os ss k => .reuse d (σ slot) tag (os.map σ) (ss.map fun p => (σ p.1, p.2))
      (forward ((d,.obj)::ts) σ k)
  | .rcInc x n k => .rcInc (σ x) n (forward ts σ k)
  | .rcDec x n k => .rcDec (σ x) n (forward ts σ k)
  | .call d t f args k => .call d t f (args.map σ) (forward ((d,t)::ts) σ k)
  | .cases x as df => .cases (σ x) (forwardAlts ts σ as) (forwardOpt ts σ df)
  | .jp i ps b k => .jp i ps (forward (params ts ps) σ b) (forward ts σ k)
  | .jmp i args => .jmp i (args.map σ)
  | .guard c f r => .guard (c.renameVars σ) (forward ts σ f) (forward ts σ r)
  | .ret x => .ret (σ x)
  | .unreachable => .unreachable
def forwardAlts (ts : Types) (σ : Rename) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .litAlt l b :: as => .litAlt l (forward ts σ b) :: forwardAlts ts σ as
  | .ctorAlt t os ss b :: as =>
    .ctorAlt t os ss (forward (fields ts os ss) σ b) :: forwardAlts ts σ as
def forwardOpt (ts : Types) (σ : Rename) : Option Code → Option Code
  | none => none
  | some b => some (forward ts σ b)
end

def runDecl (d : Decl) : Decl := { d with body := forward (params [] d.params) id d.body }
def runModule (m : Module) : Module := { m with decls := m.decls.map runDecl }

end LeanNative.Transform.CopyForward
