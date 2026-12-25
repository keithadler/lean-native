import Init

namespace IR05ScheduleReplay

inductive OrderTag
  | ordered
  | commutative
  deriving DecidableEq, Repr, Inhabited
inductive EventKind
  | load
  | store
  | copy
  | complete
  | fallback
  deriving DecidableEq, Repr, Inhabited
structure SyncEvent where
  chunk : Nat
  kind : EventKind
  payload : Nat
  deriving DecidableEq, Repr, Inhabited
structure ExactPlan where
  planDigest : Nat
  size : Nat
  order : OrderTag
  fallbackEnabled : Bool
  events : List SyncEvent
  deriving DecidableEq, Repr, Inhabited
structure ScheduleWitness where
  planDigest : Nat
  partitions : List (Nat × Nat)
  seedChunkIdx : Option Nat
  order : OrderTag
  events : List SyncEvent
  fallbackEnabled : Bool
  deriving DecidableEq, Repr, Inhabited
inductive ReplayReject
  | staleEvidence
  | partitionGap
  | partitionOverlap
  | missingSeed
  | duplicateSeed
  | fallbackViolation
  | invalidOrderOrEvent
  | chunkOutOfRange
  deriving DecidableEq, Repr, Inhabited
structure ValidatedSchedule where
  plan : ExactPlan
  partitions : List (Nat × Nat)
  seedChunkIdx : Nat
  order : OrderTag
  events : List SyncEvent
  fallbackEnabled : Bool
  deriving DecidableEq, Repr, Inhabited
abbrev Part := Nat × Nat
def seedWrites (idx : Nat) (ev : SyncEvent) : Nat :=
  if ev.kind == .load && ev.chunk == idx then 1 else 0
def rangeOK (n : Nat) : List Nat := List.range n
def countHits : List Part → Nat → Nat
  | [], _ => 0
  | (lo, hi) :: rest, i =>
    (if lo ≤ i && i < hi then 1 else 0) + countHits rest i
def covers (ps : List Part) (n : Nat) : Bool :=
  (rangeOK n).all (fun i => decide (countHits ps i == 1))
def spanSum : List Part → Nat
  | [] => 0
  | (lo, hi) :: rest => (hi - lo) + spanSum rest
def startsOf (ps : List Part) : List Nat := ps.map Prod.fst
def linked (ps : List Part) : Bool :=
  ps.all (fun p => ps.all (fun q =>
    decide (p.2 ≤ q.1) || decide (q.2 ≤ p.1) || decide (p == q)))
def chunkInRange (nChunks : Nat) (e : SyncEvent) : Bool :=
  decide (e.chunk < nChunks)
/-- A `.fallback` event is legal only when the plan enabled fallback.
`false` means reject. The scan lives only in `replayWitness`, which is the
sole public entry; `replayWitnessCore` is private and does not scan events. -/
def fallbackEventsOK (plan : ExactPlan) : Bool :=
  plan.fallbackEnabled || !(plan.events.any (fun e => e.kind == .fallback))
private def replayWitnessCore (plan : ExactPlan) (w : ScheduleWitness) :
    Except ReplayReject ValidatedSchedule :=
  if w.planDigest != plan.planDigest then .error .staleEvidence
  else if w.order != plan.order || w.events != plan.events then
    .error .invalidOrderOrEvent
  else if plan.fallbackEnabled != w.fallbackEnabled then .error .fallbackViolation
  else if !(plan.events.all (chunkInRange w.partitions.length)) then
    .error .chunkOutOfRange
  else if plan.size == 0 then .error .duplicateSeed
  else match w.seedChunkIdx with
  | none => .error .missingSeed
  | some idx =>
    if decide (idx ≥ w.partitions.length) ||
          decide (w.events.foldl (fun acc e => acc + seedWrites idx e) 0 ≠ 1) then
        .error .duplicateSeed
    else if (startsOf w.partitions).getD 0 1 != 0 then
        .error .partitionGap
    else if spanSum w.partitions != plan.size then
        .error .partitionGap
    else if w.partitions.any (fun p => decide (p.2 ≤ p.1)) then
        .error .partitionOverlap
    else if !(covers w.partitions plan.size) then
        .error .partitionOverlap
    else if !(linked w.partitions) then
        .error .partitionOverlap
    else
        .ok { plan := plan, partitions := w.partitions, seedChunkIdx := idx,
              order := w.order, events := w.events,
              fallbackEnabled := w.fallbackEnabled }
def replayWitness (plan : ExactPlan) (w : ScheduleWitness) :
    Except ReplayReject ValidatedSchedule :=
  if fallbackEventsOK plan then replayWitnessCore plan w else .error .fallbackViolation
theorem decide_false_iff {p : Prop} [Decidable p] (h : decide p = false) : ¬p := by
  simpa using h
theorem bool_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all
theorem bool_true_of_not_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all
theorem ne_one_of_not_ne {n : Nat} (h : ¬ n ≠ 1) : n = 1 := by
  by_cases h1 : n = 1 <;> simp_all
theorem bool_or_false_left {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a <;> cases b <;> simp_all
theorem bool_or_false_right {a b : Bool} (h : (a || b) = false) : b = false :=
  bool_or_false_left (b := a) (by simpa [Bool.or_comm] using h)
theorem bne_false_iff {a b : Nat} (h : (a != b) = false) : a = b :=
  bne_eq_false_iff_eq.mp h
private theorem replayWitness_ok_core (plan : ExactPlan) (w : ScheduleWitness)
    (v : ValidatedSchedule) (h : replayWitness plan w = .ok v) :
    replayWitnessCore plan w = .ok v := by
  unfold replayWitness at h
  split at h
  · exact h
  · cases h
theorem replayWitness_sound (plan : ExactPlan) (w : ScheduleWitness)
    (v : ValidatedSchedule) (h : replayWitness plan w = .ok v) :
    v.seedChunkIdx < v.partitions.length ∧
  v.events.foldl (fun acc e => acc + seedWrites v.seedChunkIdx e) 0 = 1 ∧
  (∀ e ∈ v.events, e.chunk < v.partitions.length) ∧
  (startsOf v.partitions).getD 0 1 = 0 ∧ spanSum v.partitions = v.plan.size ∧
  v.partitions.any (fun p => decide (p.2 ≤ p.1)) = false ∧
  covers v.partitions v.plan.size = true ∧ linked v.partitions = true := by
  have h := replayWitness_ok_core plan w v h
  unfold replayWitnessCore at h
  split at h
  · cases h
  rename_i hdigest
  split at h
  · cases h
  rename_i hord
  split at h
  · cases h
  rename_i hfb
  split at h
  · cases h
  rename_i hchunk
  split at h
  · cases h
  rename_i hzero
  cases hs : w.seedChunkIdx with
  | none =>
  simp only [hs] at h
  cases h
  | some idx =>
  simp only [hs] at h
  split at h
  · cases h
  rename_i hseed
  split at h
  · cases h
  rename_i hgap0
  split at h
  · cases h
  rename_i hgap1
  split at h
  · cases h
  rename_i hle
  split at h
  · cases h
  rename_i hcov
  split at h
  · cases h
  rename_i hlink
  cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hseed_f := bool_false_of_not_true hseed
    have hs_or := bool_or_false_left (a := decide (idx ≥ w.partitions.length))
        (b := decide (w.events.foldl (fun acc e => acc + seedWrites idx e) 0 ≠ 1)) hseed_f
    simpa using Nat.lt_of_not_le (decide_false_iff hs_or)
  · have hseed_f := bool_false_of_not_true hseed
    have hs_or2 := bool_or_false_right (a := decide (idx ≥ w.partitions.length))
        (b := decide (w.events.foldl (fun acc e => acc + seedWrites idx e) 0 ≠ 1)) hseed_f
    simpa using ne_one_of_not_ne (decide_false_iff hs_or2)
  · intro e he
    have hall : plan.events.all (chunkInRange w.partitions.length) = true := by
      have hnf : ¬ plan.events.all (chunkInRange w.partitions.length) = false := by
        intro h'
        exact hchunk (by rw [h']; rfl)
      exact bool_true_of_not_false hnf
    exact of_decide_eq_true (by
      have hev : e ∈ plan.events := by
        have hordb := bool_or_false_right (a := w.order != plan.order) (b := w.events != plan.events)
          (bool_false_of_not_true hord)
        have heq : w.events = plan.events := by
          have hne : ¬ w.events ≠ plan.events := by simpa using hordb
          by_cases hx : w.events = plan.events
          · exact hx
          · exact absurd hx hne
        simpa [heq] using he
      have hbit := (List.all_eq_true.mp hall) e hev
      simpa [chunkInRange] using hbit)
  · exact bne_false_iff (bool_false_of_not_true hgap0)
  · exact bne_false_iff (bool_false_of_not_true hgap1)
  · exact bool_false_of_not_true hle
  · have hnf : ¬ covers w.partitions plan.size = false := by
        intro h'
        exact hcov (by rw [h']; rfl)
    exact bool_true_of_not_false hnf
  · have hnf : ¬ linked w.partitions = false := by
        intro h'
        exact hlink (by rw [h']; rfl)
    exact bool_true_of_not_false hnf
theorem replayWitness_no_fallback_when_disabled (plan : ExactPlan) (w : ScheduleWitness)
    (v : ValidatedSchedule) (h : replayWitness plan w = .ok v) (hoff : v.fallbackEnabled = false) :
    ∀ e ∈ v.events, e.kind ≠ .fallback := by
  unfold replayWitness at h
  split at h
  next hok =>
    unfold replayWitnessCore at h
    split at h; · cases h
    split at h; · cases h
    rename_i hord
    split at h; · cases h
    rename_i hfb
    split at h; · cases h
    split at h; · cases h
    cases hs : w.seedChunkIdx with
    | none => simp only [hs] at h; cases h
    | some idx =>
      simp only [hs] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      cases h
      simp only at hoff
      have hpf : plan.fallbackEnabled = false := by
        have : (plan.fallbackEnabled != w.fallbackEnabled) = false := by simpa using hfb
        simp_all
      have hev : w.events = plan.events := by
        have := bool_or_false_right (bool_false_of_not_true hord)
        simpa using this
      intro e he hk
      simp only [fallbackEventsOK, hpf, Bool.false_or, Bool.not_eq_true'] at hok
      have := List.any_eq_false.mp hok e (by simpa [hev] using he)
      simp [hk] at this
  next => cases h
def planW : ExactPlan :=
  { planDigest := 42, size := 4, order := .ordered, fallbackEnabled := false,
    events := [⟨0, .load, 0⟩, ⟨1, .copy, 0⟩, ⟨2, .store, 0⟩, ⟨3, .complete, 0⟩] }
def witW : ScheduleWitness :=
  { planDigest := 42, partitions := [(0, 1), (1, 2), (2, 3), (3, 4)],
    seedChunkIdx := some 0, order := .ordered, events := planW.events,
    fallbackEnabled := false }
def gapW : ScheduleWitness :=
  { planDigest := 42, partitions := [(0, 2), (3, 4)],
    seedChunkIdx := some 0, order := .ordered,
    events := [⟨0, .load, 0⟩, ⟨1, .store, 0⟩], fallbackEnabled := false }
def gapPlan : ExactPlan :=
  { planW with events := gapW.events }
def evW : List SyncEvent :=
  [⟨0, .load, 0⟩, ⟨1, .copy, 0⟩, ⟨2, .store, 0⟩, ⟨3, .complete, 0⟩]
def overlapPlan : ExactPlan :=
  { planDigest := 42, size := 4, order := .ordered, fallbackEnabled := false,
    events := [⟨0, .load, 0⟩, ⟨1, .store, 0⟩] }
def overlapW : ScheduleWitness :=
  { planDigest := 42, partitions := [(0, 2), (0, 2)],
    seedChunkIdx := some 0, order := .ordered, events := overlapPlan.events,
    fallbackEnabled := false }
def staleW : ScheduleWitness :=
  { witW with planDigest := 41 }
def dupSeedPlan : ExactPlan :=
  { planW with events := [⟨0, .load, 0⟩, ⟨0, .load, 1⟩, ⟨1, .copy, 0⟩, ⟨2, .store, 0⟩] }
def dupSeedW : ScheduleWitness :=
  { planDigest := 42, partitions := [(0, 1), (1, 2), (2, 3), (3, 4)],
    seedChunkIdx := some 0, order := .ordered, events := dupSeedPlan.events,
    fallbackEnabled := false }
def oobPlan : ExactPlan :=
  { planDigest := 7, size := 4, order := .ordered, fallbackEnabled := false,
    events := [⟨1, .load, 0⟩, ⟨2, .copy, 0⟩, ⟨3, .store, 0⟩] }
def oobW : ScheduleWitness :=
  { planDigest := 7, partitions := [(0, 4)], seedChunkIdx := some 0,
    order := .ordered, events := oobPlan.events, fallbackEnabled := false }
def fbOffPlan : ExactPlan :=
  { planDigest := 9, size := 4, order := .ordered, fallbackEnabled := false,
    events := [⟨0, .load, 0⟩, ⟨1, .fallback, 0⟩] }
def fbOffW : ScheduleWitness :=
  { planDigest := 9, partitions := [(0, 4)], seedChunkIdx := some 0,
    order := .ordered, events := fbOffPlan.events, fallbackEnabled := false }
def fbClean : ExactPlan :=
  { planDigest := 9, size := 4, order := .ordered, fallbackEnabled := false,
    events := [⟨0, .load, 0⟩, ⟨0, .fallback, 0⟩] }
def fbCleanW (en : Bool) : ScheduleWitness :=
  { planDigest := 9, partitions := [(0, 4)], seedChunkIdx := some 0,
    order := .ordered, events := fbClean.events, fallbackEnabled := en }
theorem positive_four_chunks :
    (replayWitness planW witW).toOption.isSome = true := by
  rfl
theorem negative_gap :
    replayWitness gapPlan gapW = .error .partitionGap := by
  rfl
theorem negative_overlap :
    replayWitness overlapPlan overlapW = .error .partitionOverlap := by
  rfl
theorem negative_stale :
    replayWitness planW staleW = .error .staleEvidence := by
  rfl
theorem negative_duplicate_seed :
    replayWitness dupSeedPlan dupSeedW = .error .duplicateSeed := by
  rfl
theorem negative_chunk_out_of_range :
    replayWitness oobPlan oobW = .error .chunkOutOfRange := by
  rfl
theorem negative_fallback_disabled :
    replayWitness fbOffPlan fbOffW = .error .fallbackViolation := by
  rfl
theorem negative_fallback_disabled_clean :
    replayWitness fbClean (fbCleanW false) = .error .fallbackViolation := by
  rfl
theorem positive_fallback_enabled :
    (replayWitness { fbClean with fallbackEnabled := true } (fbCleanW true)).toOption.isSome = true := by
  rfl
/-- info: 'IR05ScheduleReplay.replayWitness_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replayWitness_sound
/-- info: 'IR05ScheduleReplay.replayWitness_no_fallback_when_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replayWitness_no_fallback_when_disabled
/-- info: 'IR05ScheduleReplay.positive_four_chunks' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms positive_four_chunks
/-- info: 'IR05ScheduleReplay.negative_gap' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_gap
/-- info: 'IR05ScheduleReplay.negative_overlap' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_overlap
/-- info: 'IR05ScheduleReplay.negative_stale' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_stale
/-- info: 'IR05ScheduleReplay.negative_duplicate_seed' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_duplicate_seed
/-- info: 'IR05ScheduleReplay.negative_chunk_out_of_range' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_chunk_out_of_range
/-- info: 'IR05ScheduleReplay.negative_fallback_disabled' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_fallback_disabled
/-- info: 'IR05ScheduleReplay.negative_fallback_disabled_clean' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms negative_fallback_disabled_clean
/-- info: 'IR05ScheduleReplay.positive_fallback_enabled' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms positive_fallback_enabled
end IR05ScheduleReplay
