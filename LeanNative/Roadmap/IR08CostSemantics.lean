/-
IR-08 • Conditional work, span and peak-live-memory cost semantics over frozen typed plans.
Standalone (`Init` only); mirrors the minimal PlanShape / Schedule / ResourceProfile shapes of the
frozen IR-02 typed plans (campaign/ir02/IR02TypedPlans.lean, SHA 2e97ca18…); no repo file is read.
Structural and hardware-free: Work, Span, PeakLiveBytes, XferBytes, Barriers, SharedSlots,
Contention, Overhead depend only on plan shape and the declared resource profile. Empirical and
never proved: EmpiricalParams, entering only `modeledTime`, which is used for ranking only.
-/
import Init

namespace IR08

/-- Frozen typed-plan shape (mirrors `IR02.TypedPlan` plus the IR-07 placement nodes). -/
inductive PlanShape where
  | input : PlanShape
  | pure : Nat → PlanShape
  | map : Nat → PlanShape → PlanShape
  | orderedFold : Nat → PlanShape → PlanShape
  | scan : Nat → PlanShape → PlanShape
  | let_ : PlanShape → PlanShape → PlanShape
  | par : PlanShape → PlanShape → PlanShape
  | transfer : Nat → PlanShape → PlanShape
  | barrier : PlanShape → PlanShape
  deriving DecidableEq, Repr

/-- Declared machine envelope: the only inputs a conditional bound may depend on. -/
structure ResourceProfile where
  elements : Nat
  maxWorkers : Nat
  memBudgetBytes : Nat

/-- Schedule witness (worker count only; device and layout are out of scope here). -/
structure Schedule where workers : Nat

/-- Empirical hardware parameters: measured, never proved, never used inside a bound. -/
structure EmpiricalParams where
  opNs : Nat
  bandwidthBpn : Nat
  latencyNs : Nat
  forkNs : Nat

/-- A ranked candidate: deterministic identity, plan and schedule. -/
structure Candidate where
  id : Nat
  plan : PlanShape
  schedule : Schedule

/-- Sequential work in scalar operations. -/
def Work (n : Nat) : PlanShape → Nat
  | .input => 0
  | .pure k => k
  | .map k p | .orderedFold k p | .scan k p => Work n p + k * n
  | .let_ p q | .par p q => Work n p + Work n q
  | .transfer _ p | .barrier p => Work n p

/-- Bytes moved across a device boundary (transfer accounting). -/
def XferBytes : PlanShape → Nat
  | .input | .pure _ => 0
  | .map _ p | .orderedFold _ p | .scan _ p | .barrier p => XferBytes p
  | .let_ p q | .par p q => XferBytes p + XferBytes q
  | .transfer b p => XferBytes p + b

/-- Synchronization barriers: explicit waits plus fork-join joins. -/
def Barriers : PlanShape → Nat
  | .input | .pure _ => 0
  | .map _ p | .orderedFold _ p | .scan _ p | .transfer _ p => Barriers p
  | .let_ p q => Barriers p + Barriers q
  | .par p q => Barriers p + Barriers q + 1
  | .barrier p => Barriers p + 1

/-- Shared-resource slots held by a region (contention accounting). -/
def SharedSlots : PlanShape → Nat
  | .input | .pure _ => 0
  | .map _ p | .orderedFold _ p | .scan _ p | .transfer _ p | .barrier p => SharedSlots p
  | .let_ p q | .par p q => SharedSlots p + SharedSlots q

/-- Fork-join launches. -/
def Forks : PlanShape → Nat
  | .input | .pure _ => 0
  | .map _ p | .orderedFold _ p | .scan _ p | .transfer _ p | .barrier p => Forks p
  | .let_ p q => Forks p + Forks q
  | .par p q => Forks p + Forks q + 1

/-- Peak live bytes: structural high-water mark, including transfer staging buffers. -/
def PeakLiveBytes (n : Nat) : PlanShape → Nat
  | .input => n * 8
  | .pure _ => 0
  | .map _ p | .scan _ p => PeakLiveBytes n p + n * 8
  | .orderedFold _ p | .barrier p => PeakLiveBytes n p
  | .let_ p q => max (PeakLiveBytes n p) (PeakLiveBytes n q)
  | .par p q => max (PeakLiveBytes n p) (PeakLiveBytes n q) + n * 8
  | .transfer b p => PeakLiveBytes n p + b

/-- Contention units: extra workers that must queue on the shared-resource slots. -/
def Contention (w slots : Nat) : Nat := min slots (w - 1)

/-- Oversubscription penalty: zero exactly when the schedule respects `maxWorkers`. -/
def oversub (r : ResourceProfile) (s : Schedule) : Nat := s.workers - min s.workers r.maxWorkers

/-- Effective parallel width actually usable on this machine. -/
def effWidth (r : ResourceProfile) (s : Schedule) : Nat := min s.workers r.maxWorkers

/-- Parallel span: critical path in structural units, carrying transfers, barriers, contention. -/
def Span (r : ResourceProfile) (s : Schedule) : PlanShape → Nat
  | .input => 0
  | .pure k => k
  | .map k p | .orderedFold k p | .scan k p => Span r s p + k * r.elements
  | .let_ p q => Span r s p + Span r s q
  | .par p q => max (Span r s p) (Span r s q) + 1 + oversub r s
      + Contention s.workers (SharedSlots p + SharedSlots q)
  | .transfer b p => Span r s p + b
  | .barrier p => Span r s p + 1

/-- Structural sync/transfer/contention overhead: everything on a path that is not work. -/
def Overhead (r : ResourceProfile) (s : Schedule) : PlanShape → Nat
  | .input | .pure _ => 0
  | .map _ p | .orderedFold _ p | .scan _ p => Overhead r s p
  | .let_ p q => Overhead r s p + Overhead r s q
  | .par p q => Overhead r s p + Overhead r s q + 1
      + Contention s.workers (SharedSlots p + SharedSlots q)
  | .transfer b p => Overhead r s p + b
  | .barrier p => Overhead r s p + 1

/-- Modeled completion time in ns: the only use of `EmpiricalParams`, for ranking only. -/
def modeledTime (e : EmpiricalParams) (r : ResourceProfile) (s : Schedule) (p : PlanShape) : Nat :=
  Span r s p * e.opNs + XferBytes p / max 1 e.bandwidthBpn + Barriers p * e.latencyNs + Forks p * e.forkNs

/-- Memory-exhaustion gate. -/
def admits (r : ResourceProfile) (p : PlanShape) : Bool := decide (PeakLiveBytes r.elements p ≤ r.memBudgetBytes)

/-- Worker-count gate. -/
def scheduleValid (r : ResourceProfile) (s : Schedule) : Bool := decide (1 ≤ s.workers ∧ s.workers ≤ r.maxWorkers)

/-- A candidate is legal only if it passes both gates. -/
def legal (r : ResourceProfile) (c : Candidate) : Bool := admits r c.plan && scheduleValid r c.schedule

/-- Lexicographic key comparison: modeled time first, candidate id as the tie-break. -/
def cmpKey (ta tb i j : Nat) : Bool :=
  if ta < tb then true else if tb < ta then false else decide (i < j)

/-- Ranking between two candidates. -/
def beats (e : EmpiricalParams) (r : ResourceProfile) (a b : Candidate) : Bool :=
  cmpKey (modeledTime e r a.schedule a.plan) (modeledTime e r b.schedule b.plan) a.id b.id

/-- Selection order: legality is decided before any ranking. -/
def outranks (e : EmpiricalParams) (r : ResourceProfile) (a b : Candidate) : Bool :=
  if legal r a = true then (if legal r b = true then beats e r a b else true)
  else (if legal r b = true then false else beats e r a b)

theorem effWidth_pos (r : ResourceProfile) (s : Schedule) (hw : 1 ≤ s.workers ∧ s.workers ≤ r.maxWorkers) :
    1 ≤ effWidth r s := Nat.le_min.mpr ⟨hw.1, Nat.le_trans hw.1 hw.2⟩

theorem oversub_eq_zero (r : ResourceProfile) (s : Schedule) (hw : 1 ≤ s.workers ∧ s.workers ≤ r.maxWorkers) :
    oversub r s = 0 := Nat.sub_eq_zero_of_le (Nat.le_min.mpr ⟨Nat.le_refl _, hw.2⟩)

/-- Conditional span bound: parallel span ≤ sequential work + sync/transfer/contention. -/
theorem par_span_le_seq_work (r : ResourceProfile) (s : Schedule) (p : PlanShape)
    (hw : 1 ≤ s.workers ∧ s.workers ≤ r.maxWorkers) :
    Span r s p ≤ Work r.elements p + Overhead r s p := by
  have hz : oversub r s = 0 := oversub_eq_zero r s hw
  induction p with
  | par p q ihp ihq =>
    simp only [Span, Work, Overhead]
    have hm : max (Span r s p) (Span r s q) ≤ Span r s p + Span r s q := Nat.max_le.mpr
      ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    omega
  | _ => simp only [Span, Work, Overhead]; omega

/-- The gate admits exactly the plans whose conditional peak-live bytes fit the budget. -/
theorem peak_memory_admits_iff (r : ResourceProfile) (p : PlanShape) :
    admits r p = true ↔ PeakLiveBytes r.elements p ≤ r.memBudgetBytes :=
  decide_eq_true_iff

theorem peak_memory_rejects_exhaustion (r : ResourceProfile) (p : PlanShape)
    (h : r.memBudgetBytes < PeakLiveBytes r.elements p) : admits r p = false :=
  decide_eq_false (Nat.not_le_of_gt h)

/-- Boundary tie: equal modeled time plus deterministic tie-break selects a unique winner. -/
theorem rank_tie_deterministic (e : EmpiricalParams) (r : ResourceProfile) (a b : Candidate)
    (ha : legal r a = true) (hb : legal r b = true)
    (htie : modeledTime e r a.schedule a.plan = modeledTime e r b.schedule b.plan)
    (hne : a.id ≠ b.id) :
    (outranks e r a b = true ∧ outranks e r b a = false) ∨
    (outranks e r a b = false ∧ outranks e r b a = true) := by
  simp only [outranks, ha, hb, beats, cmpKey, htie]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨by simp [hlt], by simp [Nat.not_lt_of_ge (Nat.le_of_lt hlt)]⟩
  · exact Or.inr ⟨by simp [Nat.not_lt_of_ge (Nat.le_of_lt hgt)], by simp [hgt]⟩

/-- An OOM or illegal plan always loses to a legal one, whatever the empirical parameters. -/
theorem invalid_loses_before_ranking (e : EmpiricalParams) (r : ResourceProfile)
    (a b : Candidate) (hb : legal r b = true) (ha : legal r a = false) :
    outranks e r b a = true ∧ outranks e r a b = false := by
  simp [outranks, hb, ha]

def tight : ResourceProfile := { elements := 64, maxWorkers := 4, memBudgetBytes := 1024 }
def demoParams : EmpiricalParams := { opNs := 1, bandwidthBpn := 8, latencyNs := 50, forkNs := 200 }
def okPlan : PlanShape := .map 2 (.barrier .input)
def foldPlan : PlanShape := .orderedFold 2 (.barrier .input)
def oomPlan : PlanShape := .transfer 4096 (.map 2 (.barrier .input))
def cpuMap : Candidate := { id := 1, plan := okPlan, schedule := { workers := 2 } }
def cpuFold : Candidate := { id := 2, plan := foldPlan, schedule := { workers := 2 } }
def oomCand : Candidate := { id := 0, plan := oomPlan, schedule := { workers := 2 } }

theorem okPlan_at_budget_boundary : admits tight okPlan = true := by decide
theorem oomPlan_rejected : admits tight oomPlan = false := by decide
theorem cpuMap_legal : legal tight cpuMap = true := by decide
theorem cpuFold_legal : legal tight cpuFold = true := by decide
theorem oomCand_illegal : legal tight oomCand = false := by decide

theorem boundary_tie_times : modeledTime demoParams tight cpuMap.schedule cpuMap.plan
    = modeledTime demoParams tight cpuFold.schedule cpuFold.plan := by decide

theorem boundary_tie_unique_winner : outranks demoParams tight cpuMap cpuFold = true
    ∧ outranks demoParams tight cpuFold cpuMap = false := by decide

/-- The OOM candidate has the smallest id, so ranking alone would prefer it; it still loses. -/
theorem oom_loses_before_ranking (e : EmpiricalParams) :
    outranks e tight cpuMap oomCand = true ∧ outranks e tight oomCand cpuMap = false :=
  invalid_loses_before_ranking e tight oomCand cpuMap cpuMap_legal oomCand_illegal

/-- info: 'IR08.par_span_le_seq_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms par_span_le_seq_work

/-- info: 'IR08.peak_memory_admits_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms peak_memory_admits_iff

/-- info: 'IR08.rank_tie_deterministic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rank_tie_deterministic

/-- info: 'IR08.invalid_loses_before_ranking' depends on axioms: [propext] -/
#guard_msgs in
#print axioms invalid_loses_before_ranking

/-- info: 'IR08.oomPlan_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms oomPlan_rejected
