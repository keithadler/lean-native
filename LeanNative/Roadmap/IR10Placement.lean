import Init

/-!
IR-10: rank complete legal CPU, GPU and hybrid plans. `ExecutionEvidence.modeledOnly`
is modeled placement, never a physical GPU measurement. Host↔device copies are
charged only when input or consumer residency is stale for that plan.
-/

namespace IR10Placement

inductive Residency | host | device
  deriving DecidableEq, Repr

inductive PlacementKind | cpuFused | gpuOffload | hybrid
  deriving DecidableEq, Repr

inductive ExecutionEvidence | modeledOnly
  deriving DecidableEq, Repr

structure Profile where
  n : Nat
  cpuNsPerElt : Nat
  gpuNsPerElt : Nat
  pcieNsPerElt : Nat
  memBudget : Nat

structure CandidatePlan where
  kind : PlacementKind
  bufLegal : Bool
  gpuKernelLegal : Bool
  peakMemBytes : Nat
  inputRes : Residency
  consumerRes : Residency
  evidence : ExecutionEvidence := .modeledOnly

def inputStale (p : CandidatePlan) : Bool :=
  match p.kind, p.inputRes with
  | .cpuFused, .device => true
  | .gpuOffload, .host => true
  | .hybrid, .host => true
  | _, _ => false

def consumerStale (p : CandidatePlan) : Bool :=
  match p.kind, p.consumerRes with
  | .cpuFused, .device => true
  | .gpuOffload, .host => true
  | .hybrid, .device => true
  | _, _ => false

def xferCount (p : CandidatePlan) : Nat :=
  (if inputStale p then 1 else 0) + (if consumerStale p then 1 else 0) +
    (if p.kind == .hybrid then 1 else 0)

def computeNs (pr : Profile) (p : CandidatePlan) : Nat :=
  match p.kind with
  | .cpuFused => pr.n * pr.cpuNsPerElt
  | .gpuOffload => pr.n * pr.gpuNsPerElt
  | .hybrid => pr.n * pr.gpuNsPerElt + pr.n * pr.cpuNsPerElt / 4

def modeledTime (pr : Profile) (p : CandidatePlan) : Nat :=
  computeNs pr p + xferCount p * pr.n * pr.pcieNsPerElt

def planLegal (pr : Profile) (p : CandidatePlan) : Bool :=
  p.bufLegal && p.gpuKernelLegal && decide (p.peakMemBytes ≤ pr.memBudget)

def better (pr : Profile) (a b : CandidatePlan) : Bool :=
  let ta := modeledTime pr a
  let tb := modeledTime pr b
  if ta < tb then true else if tb < ta then false
  else match a.kind, b.kind with
    | .cpuFused, .gpuOffload | .cpuFused, .hybrid | .gpuOffload, .hybrid => true
    | _, _ => false

def insert (pr : Profile) (p : CandidatePlan) : List CandidatePlan → List CandidatePlan
  | [] => [p]
  | q :: qs => if better pr p q then p :: q :: qs else q :: insert pr p qs

def sortPlans (pr : Profile) : List CandidatePlan → List CandidatePlan
  | [] => []
  | p :: ps => insert pr p (sortPlans pr ps)

def rankLegalPlans (pr : Profile) (ps : List CandidatePlan) : List CandidatePlan :=
  sortPlans pr (ps.filter (planLegal pr))

theorem mem_insert (pr : Profile) (p q : CandidatePlan) (acc : List CandidatePlan) :
    q ∈ insert pr p acc ↔ q = p ∨ q ∈ acc := by
  induction acc with
  | nil => simp [insert]
  | cons a as ih => cases h : better pr p a <;> simp [insert, h, ih, or_left_comm]

theorem mem_sort (pr : Profile) (p : CandidatePlan) (ps : List CandidatePlan) :
    p ∈ sortPlans pr ps ↔ p ∈ ps := by
  induction ps with
  | nil => simp [sortPlans]
  | cons a as ih => simp [sortPlans, mem_insert, ih]

theorem mem_rank (pr : Profile) (p : CandidatePlan) (ps : List CandidatePlan) :
    p ∈ rankLegalPlans pr ps ↔ p ∈ ps ∧ planLegal pr p = true := by
  simp [rankLegalPlans, mem_sort, List.mem_filter]

theorem invalid_and_oom_lose_before_ranking (pr : Profile)
    (bad good : CandidatePlan) (ps : List CandidatePlan)
    (hbad : bad.bufLegal = false ∨ bad.gpuKernelLegal = false ∨ pr.memBudget < bad.peakMemBytes)
    (hgood : planLegal pr good = true) (hgoodm : good ∈ ps) (hbadm : bad ∈ ps) :
    good ∈ rankLegalPlans pr ps ∧ bad ∈ ps ∧ bad ∉ rankLegalPlans pr ps := by
  have hdrop : planLegal pr bad = false := by
    unfold planLegal
    rcases hbad with hb | hk | hm
    · rw [hb]; rfl
    · rw [hk]; cases bad.bufLegal <;> rfl
    · rw [decide_eq_false (Nat.not_le_of_gt hm)]
      cases bad.bufLegal <;> cases bad.gpuKernelLegal <;> rfl
  refine ⟨(mem_rank pr good ps).mpr ⟨hgoodm, hgood⟩, hbadm, ?_⟩
  intro hin
  have := (mem_rank pr bad ps).mp hin
  simp [hdrop] at this

def mk (k : PlacementKind) (inp cons : Residency) (peak : Nat)
    (gpuOk : Bool := true) : CandidatePlan :=
  { kind := k, bufLegal := true, gpuKernelLegal := gpuOk, peakMemBytes := peak
  , inputRes := inp, consumerRes := cons, evidence := .modeledOnly }

def profileA : Profile :=
  { n := 8, cpuNsPerElt := 10, gpuNsPerElt := 1, pcieNsPerElt := 50, memBudget := 4096 }

def profileB : Profile :=
  { n := 1000, cpuNsPerElt := 10, gpuNsPerElt := 1, pcieNsPerElt := 2, memBudget := 1 <<< 20 }

def plansHost : List CandidatePlan :=
  [ mk .cpuFused .host .host 512
  , mk .gpuOffload .host .host 2048
  , mk .hybrid .host .host 3072 ]

def plansDevice : List CandidatePlan :=
  [ mk .cpuFused .device .device 512
  , mk .gpuOffload .device .device 2048
  , mk .hybrid .device .device 3072 ]

theorem placement_flip_under_profiles :
    (rankLegalPlans profileA plansHost).head? = some (mk .cpuFused .host .host 512) ∧
    (rankLegalPlans profileB plansHost).head? = some (mk .gpuOffload .host .host 2048) :=
  And.intro rfl rfl

theorem placement_flip_on_residency :
    (rankLegalPlans profileA plansHost).head? = some (mk .cpuFused .host .host 512) ∧
    (rankLegalPlans profileA plansDevice).head? = some (mk .gpuOffload .device .device 2048) :=
  And.intro rfl rfl

def badKernel : CandidatePlan := mk .gpuOffload .host .host 64 false
def oomPlan : CandidatePlan := mk .gpuOffload .host .host (1 <<< 30)
def withIllegals : List CandidatePlan := badKernel :: oomPlan :: plansHost

private theorem ne_of_gpu (p : CandidatePlan) (h : p.gpuKernelLegal = true) :
    badKernel ≠ p := by
  intro eq; have := congrArg CandidatePlan.gpuKernelLegal eq; simp [badKernel, mk, h] at this

private theorem ne_of_peak (p : CandidatePlan) (h : p.peakMemBytes = 2048 ∨ p.peakMemBytes = 512
    ∨ p.peakMemBytes = 3072) : oomPlan ≠ p := by
  intro eq
  have := congrArg CandidatePlan.peakMemBytes eq
  simp [oomPlan, mk] at this
  rcases h with h | h | h <;> omega

private theorem not_mem_three {a b c d : CandidatePlan}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) : a ∉ [b, c, d] := by
  intro h
  rcases List.mem_cons.mp h with he | h
  · exact h1 he
  rcases List.mem_cons.mp h with he | h
  · exact h2 he
  rcases List.mem_cons.mp h with he | h
  · exact h3 he
  exact List.not_mem_nil h

theorem rankedIllegals_eq :
    rankLegalPlans profileB withIllegals =
      [mk .gpuOffload .host .host 2048, mk .hybrid .host .host 3072, mk .cpuFused .host .host 512] :=
  rfl

theorem invalid_kernel_and_oom_absent :
    badKernel ∉ rankLegalPlans profileB withIllegals ∧
    oomPlan ∉ rankLegalPlans profileB withIllegals ∧
    (rankLegalPlans profileB withIllegals).head? = some (mk .gpuOffload .host .host 2048) := by
  rw [rankedIllegals_eq]
  refine ⟨not_mem_three (ne_of_gpu _ rfl) (ne_of_gpu _ rfl) (ne_of_gpu _ rfl),
    not_mem_three (ne_of_peak _ (Or.inl rfl)) (ne_of_peak _ (Or.inr (Or.inr rfl)))
      (ne_of_peak _ (Or.inr (Or.inl rfl))), rfl⟩

theorem fresh_copies_free :
    xferCount (mk .cpuFused .host .host 0) = 0 ∧
    xferCount (mk .gpuOffload .device .device 0) = 0 :=
  And.intro rfl rfl

theorem stale_copies_charged :
    xferCount (mk .cpuFused .device .host 0) = 1 ∧
    xferCount (mk .gpuOffload .host .host 0) = 2 ∧
    xferCount (mk .hybrid .host .device 0) = 3 :=
  And.intro rfl (And.intro rfl rfl)

theorem evidence_modeled_only (k : PlacementKind) (i c : Residency) (peak : Nat) :
    (mk k i c peak).evidence = .modeledOnly := rfl

/-- info: 'IR10Placement.invalid_and_oom_lose_before_ranking' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms invalid_and_oom_lose_before_ranking

/-- info: 'IR10Placement.placement_flip_under_profiles' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms placement_flip_under_profiles

/-- info: 'IR10Placement.placement_flip_on_residency' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms placement_flip_on_residency

/-- info: 'IR10Placement.evidence_modeled_only' does not depend on any axioms -/
#guard_msgs in
#print axioms evidence_modeled_only

end IR10Placement
