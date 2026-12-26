import LeanNative.Roadmap.Loop.Mach.Comp

/-!
# Register assignment: the checker

`assign ρ c h L` renames the registers of `c` by `ρ` and returns the live registers before `c`, when
`L` are those after it. It fails if a definition would destroy a live value. The hint `h` gives the
live set at the head of each loop; the checker only tests that it is large enough. How `ρ` and `h`
are found does not matter for the proof.
-/

namespace LeanNative.Loop.Mach

variable {R Q : Type}

/-- The live sets at the loop heads, in the shape of the code. -/
inductive Hint (R : Type) where
  | leaf
  | two (a b : Hint R)
  | loop (head : Live R) (pre body : Hint R)
  deriving Repr, Inhabited

/-! ## Renaming and uses -/

def Opd.map (ρ : R → Q) : Opd R → Opd Q
  | .reg r => .reg (ρ r)
  | .imm v => .imm v

def Cond.map (ρ : R → Q) (c : Cond R) : Cond Q := ⟨c.op, c.a.map ρ, c.b.map ρ⟩

def Rhs.map (ρ : R → Q) : Rhs R → Rhs Q
  | .opd a => .opd (a.map ρ)
  | .bin op a b => .bin op (a.map ρ) (b.map ρ)
  | .ext s w a => .ext s w (a.map ρ)
  | .cset c => .cset (c.map ρ)
  | .csel c t e => .csel (c.map ρ) (t.map ρ) (e.map ρ)
  | .pop a => .pop (a.map ρ)
  | .load w b o => .load w (ρ b) (o.map ρ)
  | .lane k i a => .lane k i (ρ a)

def VRhs.map (ρ : R → Q) : VRhs R → VRhs Q
  | .mov a => .mov (ρ a)
  | .splat k a => .splat k (a.map ρ)
  | .bin k op a b => .bin k op (ρ a) (ρ b)
  | .cmp k op a b => .cmp k op (ρ a) (ρ b)
  | .blend c a b => .blend (ρ c) (ρ a) (ρ b)
  | .ext n a b => .ext n (ρ a) (ρ b)
  | .compress k c a => .compress k (ρ c) (ρ a)
  | .load b o => .load (ρ b) (o.map ρ)

def Opd.uses : Opd R → Live R
  | .reg r => [(false, r)]
  | .imm _ => []

def Cond.uses (c : Cond R) : Live R := c.a.uses ++ c.b.uses

def Rhs.uses : Rhs R → Live R
  | .opd a | .ext _ _ a | .pop a => a.uses
  | .bin _ a b => a.uses ++ b.uses
  | .cset c => c.uses
  | .csel c t e => c.uses ++ (t.uses ++ e.uses)
  | .load _ b o => (false, b) :: o.uses
  | .lane _ _ a => [(true, a)]

def VRhs.uses : VRhs R → Live R
  | .mov a => [(true, a)]
  | .splat _ a => a.uses
  | .bin _ _ a b | .cmp _ _ a b | .ext _ a b | .compress _ a b => [(true, a), (true, b)]
  | .blend c a b => [(true, c), (true, a), (true, b)]
  | .load b o => (false, b) :: o.uses

/-! ## The checker -/

variable [DecidableEq R]

def Live.join (a b : Live R) : Live R := a.foldr (fun r l => if r ∈ l then l else r :: l) b

/-- `d` may be written while `L` is live: no other live register of its file shares its place, except
the source of a move. -/
def free (ρ : R → Nat) (L : Live R) (f : Bool) (d : R) (src : Option R) : Bool :=
  L.all fun r => r.1 != f || r.2 == d || ρ r.2 != ρ d || some r.2 == src

def Rhs.src : Rhs R → Option R
  | .opd (.reg a) => some a
  | _ => none

def VRhs.src : VRhs R → Option R
  | .mov a => some a
  | _ => none

def assignIns (ρ : R → Nat) (L : Live R) : Instr R → Option (Code Nat × Live R)
  | .set d r =>
    if (false, d) ∈ L then
      if free ρ L false d r.src then
        some (if r.src.map ρ = some (ρ d) then .skip else .ins (.set (ρ d) (r.map ρ)),
          r.uses.join (L.filter (· ≠ (false, d))))
      else none
    else some (.skip, L)
  | .store w b o a =>
    some (.ins (.store w (ρ b) (o.map ρ) (a.map ρ)), Live.join ((false, b) :: (o.uses ++ a.uses)) L)
  | .vset d r =>
    if (true, d) ∈ L then
      if free ρ L true d r.src then
        some (if r.src.map ρ = some (ρ d) then .skip else .ins (.vset (ρ d) (r.map ρ)),
          r.uses.join (L.filter (· ≠ (true, d))))
      else none
    else some (.skip, L)
  | .vstore b o a =>
    some (.ins (.vstore (ρ b) (o.map ρ) (ρ a)), Live.join ((false, b) :: (true, a) :: o.uses) L)

def assign (ρ : R → Nat) : Code R → Hint R → Live R → Option (Code Nat × Live R)
  | .skip, _, L => some (.skip, L)
  | .ins i, _, L => assignIns ρ L i
  | .seq a b, .two h k, L => do
    let (b', L) ← assign ρ b k L
    let (a', L) ← assign ρ a h L
    return (.seq a' b', L)
  | .ite c a b, .two h k, L => do
    let (a', La) ← assign ρ a h L
    let (b', Lb) ← assign ρ b k L
    return (.ite (c.map ρ) a' b', c.uses.join (La.join Lb))
  | .loop pre c body, .loop H h k, L => do
    let (body', Lb) ← assign ρ body k H
    let (pre', Lp) ← assign ρ pre h (c.uses.join (Lb.join L))
    if Lp.all (· ∈ H) then return (.loop pre' (c.map ρ) body', H) else none
  | _, _, _ => none

end LeanNative.Loop.Mach
