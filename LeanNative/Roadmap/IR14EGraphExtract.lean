import Init

namespace IR14EGraphExtract

inductive Expr
  | var (n : Nat)
  | lit (k : Int)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  deriving DecidableEq, Repr

def evalExpr (env : Nat → Int) : Expr → Int
  | .var n => env n
  | .lit k => k
  | .add a b => evalExpr env a + evalExpr env b
  | .mul a b => evalExpr env a * evalExpr env b
  | .neg a => -(evalExpr env a)

def exprCost : Expr → Nat
  | .var _ | .lit _ => 1
  | .add a b | .mul a b => 1 + exprCost a + exprCost b
  | .neg a => 1 + exprCost a

inductive RTag | azR | azL | moR | moL | mzR | mzL | comm | dist
  deriving DecidableEq, Repr

inductive Focus | here | addL | addR | mulL | mulR | neg
  deriving DecidableEq, Repr

structure Step where
  focus : Focus
  tag : RTag
  arg1 : Expr
  arg2 : Expr
  arg3 : Expr
  mid : Expr
  deriving DecidableEq, Repr

abbrev Deriv := List Step

def ruleEq (t : RTag) (src dst a1 a2 a3 : Expr) : Bool :=
  match t with
  | .azR => decide (src = .add a1 (.lit 0) ∧ dst = a1)
  | .azL => decide (src = .add (.lit 0) a1 ∧ dst = a1)
  | .moR => decide (src = .mul a1 (.lit 1) ∧ dst = a1)
  | .moL => decide (src = .mul (.lit 1) a1 ∧ dst = a1)
  | .mzR => decide (src = .mul a1 (.lit 0) ∧ dst = .lit 0)
  | .mzL => decide (src = .mul (.lit 0) a1 ∧ dst = .lit 0)
  | .comm => decide (src = .add a1 a2 ∧ dst = .add a2 a1)
  | .dist => decide (src = .mul a1 (.add a2 a3) ∧ dst = .add (.mul a1 a2) (.mul a1 a3))

def stepEq (src : Expr) (s : Step) : Bool :=
  match s.focus with
  | .here => ruleEq s.tag src s.mid s.arg1 s.arg2 s.arg3
  | .addL =>
    match src, s.mid with
    | .add a b, .add a' b' => decide (b = b') && ruleEq s.tag a a' s.arg1 s.arg2 s.arg3
    | _, _ => false
  | .addR =>
    match src, s.mid with
    | .add a b, .add a' b' => decide (a = a') && ruleEq s.tag b b' s.arg1 s.arg2 s.arg3
    | _, _ => false
  | .mulL =>
    match src, s.mid with
    | .mul a b, .mul a' b' => decide (b = b') && ruleEq s.tag a a' s.arg1 s.arg2 s.arg3
    | _, _ => false
  | .mulR =>
    match src, s.mid with
    | .mul a b, .mul a' b' => decide (a = a') && ruleEq s.tag b b' s.arg1 s.arg2 s.arg3
    | _, _ => false
  | .neg =>
    match src, s.mid with
    | .neg a, .neg a' => ruleEq s.tag a a' s.arg1 s.arg2 s.arg3
    | _, _ => false

def replayDeriv (e1 e2 : Expr) (d : Deriv) : Bool :=
  match d with
  | [] => decide (e1 = e2)
  | s :: ss => stepEq e1 s && replayDeriv s.mid e2 ss

theorem ruleEq_sound (t : RTag) (src dst a1 a2 a3 : Expr) (env : Nat → Int)
    (h : ruleEq t src dst a1 a2 a3 = true) :
    evalExpr env src = evalExpr env dst := by
  cases t <;> simp [ruleEq] at h <;>
    rcases h with ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;>
    simp [evalExpr, Int.add_comm, Int.mul_add]

theorem stepEq_sound (src : Expr) (s : Step) (env : Nat → Int)
    (h : stepEq src s = true) : evalExpr env src = evalExpr env s.mid := by
  cases s with
  | mk f t a1 a2 a3 mid =>
    cases f
    case here =>
      simp [stepEq] at h
      exact ruleEq_sound t src mid a1 a2 a3 env h
    case addL =>
      cases src <;> cases mid <;> simp_all [stepEq]
      case add.add a b a' b' =>
        rcases h with ⟨hb, hr⟩
        subst hb
        simp [evalExpr, ruleEq_sound t a a' a1 a2 a3 env hr]
    case addR =>
      cases src <;> cases mid <;> simp_all [stepEq]
      case add.add a b a' b' =>
        rcases h with ⟨ha, hr⟩
        subst ha
        simp [evalExpr, ruleEq_sound t b b' a1 a2 a3 env hr]
    case mulL =>
      cases src <;> cases mid <;> simp_all [stepEq]
      case mul.mul a b a' b' =>
        rcases h with ⟨hb, hr⟩
        subst hb
        simp [evalExpr, ruleEq_sound t a a' a1 a2 a3 env hr]
    case mulR =>
      cases src <;> cases mid <;> simp_all [stepEq]
      case mul.mul a b a' b' =>
        rcases h with ⟨ha, hr⟩
        subst ha
        simp [evalExpr, ruleEq_sound t b b' a1 a2 a3 env hr]
    case neg =>
      cases src <;> cases mid <;> simp_all [stepEq]
      case neg.neg a a' =>
        simp [evalExpr, ruleEq_sound t a a' a1 a2 a3 env h]

theorem replayDeriv_sound (e1 e2 : Expr) (d : Deriv)
    (h : replayDeriv e1 e2 d = true) : ∀ env, evalExpr env e1 = evalExpr env e2 := by
  induction d generalizing e1 with
  | nil =>
    intro env
    simp [replayDeriv] at h
    subst h
    rfl
  | cons s ss ih =>
    intro env
    simp [replayDeriv] at h
    rcases h with ⟨hs, hr⟩
    exact (stepEq_sound e1 s env hs).trans (ih s.mid hr env)

def z : Expr := .lit 0
def cert (mid : Expr) (t : RTag) (a1 a2 a3 : Expr) : Deriv :=
  [{ focus := .here, tag := t, arg1 := a1, arg2 := a2, arg3 := a3, mid := mid }]

def memoSearch (budget : Nat) (e : Expr) : Expr × Deriv :=
  if budget = 0 then (e, [])
  else
    match e with
    | .add a (.lit 0) => (a, cert a .azR a z z)
    | .add (.lit 0) b => (b, cert b .azL b z z)
    | .mul a (.lit 1) => (a, cert a .moR a z z)
    | .mul (.lit 1) b => (b, cert b .moL b z z)
    | .mul x (.lit 0) => (.lit 0, cert (.lit 0) .mzR x z z)
    | .mul (.lit 0) x => (.lit 0, cert (.lit 0) .mzL x z z)
    | _ => (e, [])

def grow : Expr → List Expr
  | .mul a (.add b c) => [Expr.add (Expr.mul a b) (Expr.mul a c)]
  | .add a (.lit 0) => [a] | .add (.lit 0) b => [b]
  | .mul a (.lit 1) => [a] | .mul (.lit 1) b => [b]
  | .mul _ (.lit 0) => [Expr.lit 0] | .mul (.lit 0) _ => [Expr.lit 0]
  | _ => []

def saturate : Nat → List Expr → Expr → List Expr
  | 0, seen, _ => seen
  | n + 1, seen, cur =>
    if seen.length ≥ 4 then seen else
      match (grow cur).filter (fun x => !(seen.any (fun y => decide (x = y)))) with
      | [] => seen
      | x :: _ => saturate n (seen ++ [x]) x

def bestOf (es : List Expr) : Expr :=
  es.foldl (fun b e => if exprCost e < exprCost b then e else b) (es.headD (.lit 0))

def egraphExtract (budget : Nat) (e : Expr) : Expr × Deriv :=
  let nodes := saturate budget [e] e
  let best := bestOf nodes
  if best = e then (e, [])
  else
    match e, best with
    | .mul a (.add b c), .add (.mul a' b') (.mul a'' c') =>
      if a = a' ∧ a = a'' ∧ b = b' ∧ c = c' then
        (best, cert best .dist a b c)
      else (e, [])
    | .add a (.lit 0), d => if a = d then (d, cert d .azR a z z) else (e, [])
    | .mul a (.lit 1), d => if a = d then (d, cert d .moR a z z) else (e, [])
    | .mul (.lit 1) b, d => if b = d then (d, cert d .moL b z z) else (e, [])
    | .mul x (.lit 0), .lit 0 => (.lit 0, cert (.lit 0) .mzR x z z)
    | .mul (.lit 0) x, .lit 0 => (.lit 0, cert (.lit 0) .mzL x z z)
    | _, _ => (e, [])

def exA : Expr := .add (.var 0) (.lit 0)
def exB : Expr := .mul (.var 0) (.lit 0)
def exC : Expr := .mul (.lit 1) (.var 1)
def exD : Expr := .mul (.var 0) (.add (.var 1) (.lit 0))

def boundedEquiv (e : Expr) : List Expr :=
  match e with
  | .add a (.lit 0) => [e, a]
  | .mul _ (.lit 0) => [e, .lit 0]
  | .mul (.lit 1) b => [e, b]
  | .mul a (.add b c) => [e, .add (.mul a b) (.mul a c)]
  | _ => [e]

def minCost (es : List Expr) : Nat :=
  (es.map exprCost).foldl (fun m c => if c < m then c else m) (es.headD (.lit 0) |> exprCost)

def memoWins (budget : Nat) (e : Expr) : Bool :=
  decide (exprCost (memoSearch budget e).1 ≤ exprCost (egraphExtract budget e).1)

def select (budget : Nat) (e : Expr) : Expr × Deriv :=
  let chosen := if memoWins budget e then memoSearch budget e else egraphExtract budget e
  if replayDeriv e chosen.1 chosen.2 then chosen else (e, [])

theorem matches_exhaustive_small_optimum :
    exprCost (memoSearch 2 exA).1 = minCost (boundedEquiv exA) ∧
    (memoSearch 2 exA).1 = .var 0 ∧
    exprCost (memoSearch 2 exB).1 = minCost (boundedEquiv exB) ∧
    (memoSearch 2 exB).1 = .lit 0 ∧
    exprCost (egraphExtract 2 exC).1 = minCost (boundedEquiv exC) ∧
    (egraphExtract 2 exC).1 = .var 1 ∧
    replayDeriv exA (memoSearch 2 exA).1 (memoSearch 2 exA).2 = true ∧
    replayDeriv exD (egraphExtract 2 exD).1 (egraphExtract 2 exD).2 = true := by
  decide

def heldOut : List Expr := [exA, exB, exC, exD, .add (.lit 0) (.var 2)]

def heldOutCosts (budget : Nat) : List Nat :=
  heldOut.map (fun e => exprCost (select budget e).1)

theorem heldout_budget_comparison :
    memoWins 1 exD = true ∧
    select 1 exD = memoSearch 1 exD ∧
    (select 1 exD).1 = exD ∧
    exprCost (select 2 exA).1 < exprCost exA ∧
    heldOutCosts 1 =
      [1, 1, 1, exprCost exD, 1] ∧
    heldOutCosts 2 = [1, 1, 1, exprCost exD, 1] := by
  decide

def leftZero : Expr := .mul (.lit 0) (.var 1)
def rightZero : Expr := .mul (.var 1) (.lit 0)

theorem zero_mul_select_replay :
    replayDeriv rightZero (select 2 rightZero).1 (select 2 rightZero).2 = true ∧
    (select 2 rightZero).1 = .lit 0 ∧
    replayDeriv leftZero (select 2 leftZero).1 (select 2 leftZero).2 = true ∧
    (select 2 leftZero).1 = .lit 0 := by
  decide

/-- info: 'IR14EGraphExtract.replayDeriv_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms replayDeriv_sound

/-- info: 'IR14EGraphExtract.matches_exhaustive_small_optimum' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms matches_exhaustive_small_optimum

/-- info: 'IR14EGraphExtract.heldout_budget_comparison' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms heldout_budget_comparison
/-- info: 'IR14EGraphExtract.zero_mul_select_replay' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms zero_mul_select_replay
end IR14EGraphExtract
