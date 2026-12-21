import Init

namespace IR15BoundsAndOpt

/- IR-15 spec card: finite minimum over declared legal plans only; gap is certificate
   width, not incumbent regret. Shared local DCE observes result and ordered calls.
   Mirror: lean-native@6b7f376e35f18eb27f500f3a6462d0d48cf7e507 LeanNative/IR/LNIR0.lean.
   Payloads abstracted; no heap/control semantics or backend timing claims. -/
section Bounds
variable {Plan : Type} (plans : List Plan) (cost : Plan → Nat) (legal : Plan → Prop)
  [DecidablePred legal]

def feasible (ub : Nat) := ∃ p ∈ plans, legal p ∧ cost p = ub
def lower (lb : Nat) := ∀ p ∈ plans, legal p → lb ≤ cost p
def costs := (plans.filter (fun p => decide (legal p))).map cost
def optCost := (costs plans cost legal).min?.getD 0
def optimalityGap (lb ub : Nat) := ub - lb

theorem cert_bounds_sound {LB UB : Nat} (upper : feasible plans cost legal UB)
    (independent : lower plans cost legal LB) :
    LB ≤ optCost plans cost legal ∧ optCost plans cost legal ≤ UB ∧
    (costs plans cost legal).all (fun n => decide (LB ≤ n)) = true := by
  have mem : ∀ n, n ∈ costs plans cost legal ↔ feasible plans cost legal n := by
    intro n
    simp [costs, feasible, and_assoc]
  have hu := (mem UB).mpr upper
  unfold optCost
  cases h : (costs plans cost legal).min? with
  | none => rw [List.min?_eq_none_iff.mp h] at hu; contradiction
  | some n =>
    obtain ⟨hn, least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨p, hp, ok, eq⟩ := (mem n).mp hn
    refine ⟨eq ▸ independent p hp ok, least UB hu, ?_⟩
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨q, hq, qok, qeq⟩ := (mem m).mp hm
    simpa [qeq] using independent q hq qok
end Bounds

-- Plan IDs 1 and 2 tie. ID 0 would undercut every legal plan.
def space : List Nat := [0, 1, 2, 3]
def price (p : Nat) := if p = 0 then 0 else if p = 3 then 9 else 5
abbrev allowed (p : Nat) := p ≠ 0
abbrev best := optCost space price allowed

theorem floorFive : lower space price allowed 5 := by
  intro p _ hp
  unfold allowed at hp
  simp only [price, ite_eq_right hp]
  split <;> decide

theorem tie_case : 1 ≠ (2 : Nat) ∧ 1 ∈ space ∧ 2 ∈ space ∧ allowed 1 ∧ allowed 2 ∧
    price 1 = 5 ∧ price 2 = 5 ∧ best = 5 ∧ optimalityGap 5 5 = 0 := by
  obtain ⟨lo, hi, _⟩ := cert_bounds_sound space price allowed (UB := 5)
    ⟨1, by decide, by decide, rfl⟩ floorFive
  exact ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl,
    Nat.le_antisymm hi lo, by decide⟩

theorem zero_lower_bound :
    (costs space price allowed).all (fun n => decide (0 ≤ n)) = true ∧ best ≤ 5 := by
  obtain ⟨_, hi, bounded⟩ := cert_bounds_sound space price allowed (UB := 5) (LB := 0)
    ⟨2, by decide, by decide, rfl⟩ (fun _ _ _ => Nat.zero_le _)
  exact ⟨bounded, hi⟩

theorem positive_gap : 0 < (3 : Nat) ∧ 3 < best ∧ best < 9 ∧
    optimalityGap 3 9 = 6 ∧ 0 < optimalityGap 3 9 := by
  have lb : lower space price allowed 3 := fun p h ok => Nat.le_trans (by decide : 3 ≤ 5) (floorFive p h ok)
  obtain ⟨_, _, _⟩ := cert_bounds_sound space price allowed (UB := 9) ⟨3, by decide, by decide, rfl⟩ lb
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

inductive Alt (α : Type) where
  | ctorAlt (tag : Nat) (objs : List Nat) (scalars : List (Nat × Nat)) (body : α)
  | litAlt (lit : Nat) (body : α)

inductive Code where
  | letLit (dst ty lit : Nat) (k : Code)
  | letOp (dst ty op : Nat) (args : List Nat) (k : Code)
  | alloc (dst tag : Nat) (objs : List Nat) (scalars : List (Nat × Nat)) (k : Code)
  | reuse (dst slot tag : Nat) (objs : List Nat) (scalars : List (Nat × Nat)) (k : Code)
  | rcInc (src n : Nat) (k : Code)
  | rcDec (src n : Nat) (k : Code)
  | call (dst ty : Nat) (callee : String) (args : List Nat) (k : Code)
  | cases (scrut : Nat) (alts : List (Alt Code)) (default? : Option Code)
  | jp (id : Nat) (params : List Nat) (body k : Code)
  | jmp (id : Nat) (args : List Nat)
  | guard (cond : Nat) (fast refFallback : Code)
  | ret (src : Nat)
  | unreachable

abbrev Env := Nat → Nat
abbrev Event := String × List Nat
structure Runtime where
  pureOp : Nat → List Nat → Nat  -- only total, nontrapping primitives
  invoke : Event → Nat

def put (e : Env) (x v : Nat) : Env := fun y => if y = x then v else e y

def run (r : Runtime) (e : Env) : Code → Option Nat × List Event
  | .ret y => (some (e y), [])
  | .letLit y _ v k => run r (put e y v) k
  | .letOp y _ op a k => run r (put e y (r.pureOp op (a.map e))) k
  | .call y _ f a k =>
    let ev := (f, a.map e)
    let rest := run r (put e y (r.invoke ev)) k
    (rest.1, ev :: rest.2)
  | _ => (none, [])

-- Conservative: even a later redefinition need not kill liveness. Unknown tails block DCE.
def dead (x : Nat) : Code → Bool
  | .ret y => decide (y ≠ x)
  | .letLit _ _ _ k => dead x k
  | .letOp _ _ _ a k | .call _ _ _ a k => decide (x ∉ a) && dead x k
  | _ => false

def dce (c : Code) : Code := match c with
  | .letLit x _ _ k | .letOp x _ _ _ k => if dead x k then k else c
  | _ => c

def Agree (x : Nat) (e f : Env) := ∀ y, y ≠ x → e y = f y

theorem Agree.putBoth {x e f} (h : Agree x e f) (y v : Nat) :
    Agree x (put e y v) (put f y v) := by
  intro z hz
  simp [put, h z hz]

theorem dead_irrel (r : Runtime) (x : Nat) (k : Code) {e f : Env}
    (h : Agree x e f) (d : dead x k = true) : run r e k = run r f k := by
  cases k with
  | ret y => simp [run, h y (of_decide_eq_true d)]
  | letLit y _ v k => exact dead_irrel r x k (h.putBoth y v) d
  | letOp y _ op a k | call y _ op a k =>
    simp only [dead, Bool.and_eq_true, decide_eq_true_eq] at d
    have args : a.map e = a.map f := List.map_congr_left fun z hz =>
      h z (fun eq => d.1 (eq ▸ hz))
    simp only [run, args, dead_irrel r x k (h.putBoth y _) d.2]
  | _ => contradiction

theorem dce_pure_sound (r : Runtime) (e : Env) (c : Code) : run r e (dce c) = run r e c := by
  have drop (x v : Nat) (k : Code) (d : dead x k = true) :
      run r e k = run r (put e x v) k :=
    dead_irrel r x k (fun y hy => by simp [put, hy]) d
  cases c with
  | letLit x _ _ k | letOp x _ _ _ k =>
    simp only [dce]
    split <;> first | rfl | exact drop x _ k (by assumption)
  | _ => rfl

theorem dce_preserves_effect (r : Runtime) (e : Env) (x t : Nat) (f : String) (a : List Nat) (k : Code) :
    dce (.call x t f a k) = .call x t f a k ∧
    (run r e (dce (.call x t f a k))).2.head? = some (f, a.map e) := ⟨rfl, rfl⟩

theorem dead_result_demo :
    dce (.letOp 1 0 7 [0] (.ret 0)) = .ret 0 ∧
    dce (.call 1 0 "log" [0] (.ret 0)) ≠ .ret 0 := by
  refine ⟨rfl, ?_⟩
  intro h; cases h

inductive Recommendation where | deferBytecodeOnly | implementSubset
structure BytecodeEvalDecision where
  useCase : String
  primary : String
  candidateSubset : String
  potentialBenefit : String
  deferralReason : String
  reconsiderWhen : String
  quorumPending : Bool
  recommendation : Recommendation

def bytecodeDecision : BytecodeEvalDecision where
  useCase := "Fast edit-compile-test REPL and cold-start small scripts"
  primary := "Native LLVM AOT"
  candidateSubset := "Register interpreter for scalar letLit, letOp and ret; reject other code"
  potentialBenefit := "Skip LLVM codegen and linking on each edit; dispatch may slow long runs."
  deferralReason := "No paired latency data yet; subset excludes calls and needs a verifier and parity tests."
  reconsiderWhen := "Compare p50/p95 edit-to-result and cold startup vs AOT; require result parity and quorum review."
  quorumPending := false
  recommendation := .deferBytecodeOnly

/-- info: 'IR15BoundsAndOpt.cert_bounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert_bounds_sound
/-- info: 'IR15BoundsAndOpt.floorFive' does not depend on any axioms -/
#guard_msgs in #print axioms floorFive
/-- info: 'IR15BoundsAndOpt.tie_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tie_case
/-- info: 'IR15BoundsAndOpt.zero_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_lower_bound
/-- info: 'IR15BoundsAndOpt.positive_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_gap
/-- info: 'IR15BoundsAndOpt.Agree.putBoth' depends on axioms: [propext] -/
#guard_msgs in #print axioms Agree.putBoth
/-- info: 'IR15BoundsAndOpt.dead_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dead_irrel
/-- info: 'IR15BoundsAndOpt.dce_pure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dce_pure_sound
/-- info: 'IR15BoundsAndOpt.dce_preserves_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dce_preserves_effect
/-- info: 'IR15BoundsAndOpt.dead_result_demo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dead_result_demo
/-- info: 'IR15BoundsAndOpt.bytecodeDecision' does not depend on any axioms -/
#guard_msgs in #print axioms bytecodeDecision
end IR15BoundsAndOpt
