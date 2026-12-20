import Init

namespace IR12ProofCache

abbrev Hash := Nat

structure DepKey where
  semHash : Hash
  bytesHash : Hash
  deviceHash : Hash
  workloadHash : Hash
deriving DecidableEq, Repr

structure CacheEntry where
  key : DepKey
  proofChecked : Bool
  artifactChecked : Bool
  measurementChecked : Bool
  failed : Bool
deriving Repr

abbrev Cache := List CacheEntry

def proofHit (e : CacheEntry) (sem : Hash) : Bool :=
  decide (e.key.semHash = sem) && e.proofChecked

def artifactHit (e : CacheEntry) (sem bytes : Hash) : Bool :=
  decide (e.key.semHash = sem) && decide (e.key.bytesHash = bytes) && e.artifactChecked

def measurementHit (e : CacheEntry) (k : DepKey) : Bool :=
  decide (e.key = k) && e.measurementChecked

def lookupProof (c : Cache) (sem : Hash) : Bool :=
  c.any (fun e => proofHit e sem)

def lookupArtifact (c : Cache) (sem bytes : Hash) : Bool :=
  c.any (fun e => artifactHit e sem bytes)

def lookupMeasurement (c : Cache) (k : DepKey) : Bool :=
  c.any (fun e => measurementHit e k)

def recordFailure (c : Cache) (k : DepKey) : Cache :=
  { key := k, proofChecked := false, artifactChecked := false,
    measurementChecked := false, failed := true } :: c

def recordPass (c : Cache) (k : DepKey) : Cache :=
  { key := k, proofChecked := true, artifactChecked := true,
    measurementChecked := true, failed := false } :: c

def hasFailure (c : Cache) (k : DepKey) : Bool :=
  c.any (fun e => decide (e.key = k) && e.failed)

def entry (sem bytes device workload : Hash) (p a m f : Bool) : CacheEntry :=
  { key := { semHash := sem, bytesHash := bytes, deviceHash := device, workloadHash := workload },
    proofChecked := p, artifactChecked := a, measurementChecked := m, failed := f }

def putUnrelated (c : Cache) (k2 : DepKey) : Cache :=
  recordPass c k2

theorem unrelated_edit_reuses_proof (c : Cache) (k1 k2 : DepKey) (_h : k2 ≠ k1) :
    k2.semHash ≠ k1.semHash →
      (lookupProof (putUnrelated c k2) k1.semHash = lookupProof c k1.semHash) := by
  intro hsem
  simp [putUnrelated, recordPass, lookupProof, proofHit, hsem]

theorem changed_semantics_invalidates_all
    (sem sem' bytes device workload : Hash) (hSem : sem ≠ sem') :
    let e := entry sem bytes device workload true true true false
    lookupProof [e] sem = true ∧
    lookupArtifact [e] sem bytes = true ∧
    lookupMeasurement [e] e.key = true ∧
    lookupProof [e] sem' = false ∧
    lookupArtifact [e] sem' bytes = false ∧
    lookupMeasurement [e]
      { semHash := sem', bytesHash := bytes, deviceHash := device, workloadHash := workload } = false := by
  intro e
  simp [e, entry, lookupProof, lookupArtifact, lookupMeasurement, proofHit, artifactHit,
    measurementHit, List.any, hSem]

theorem changed_bytes_invalidates_artifact_keeps_proof
    (sem bytes bytes' device workload : Hash) (hBytes : bytes ≠ bytes') :
    let e := entry sem bytes device workload true true true false
    lookupProof [e] sem = true ∧
    lookupArtifact [e] sem bytes = true ∧
    lookupArtifact [e] sem bytes' = false ∧
    lookupMeasurement [e]
      { semHash := sem, bytesHash := bytes', deviceHash := device, workloadHash := workload } = false := by
  intro e
  simp [e, entry, lookupProof, lookupArtifact, lookupMeasurement, proofHit, artifactHit,
    measurementHit, List.any, hBytes]

theorem changed_device_or_workload_invalidates_measurement_only
    (sem bytes device device' workload workload' : Hash)
    (hDev : device ≠ device') (hWork : workload ≠ workload') :
    let e := entry sem bytes device workload true true true false
    lookupProof [e] sem = true ∧
    lookupArtifact [e] sem bytes = true ∧
    lookupMeasurement [e]
      { semHash := sem, bytesHash := bytes, deviceHash := device', workloadHash := workload } = false ∧
    lookupMeasurement [e]
      { semHash := sem, bytesHash := bytes, deviceHash := device, workloadHash := workload' } = false := by
  intro e
  simp [e, entry, lookupProof, lookupArtifact, lookupMeasurement, proofHit, artifactHit,
    measurementHit, List.any, hDev, hWork]

theorem failure_preserved_after_pass (c : Cache) (kPass kFail : DepKey) :
    hasFailure (recordPass (recordFailure c kFail) kPass) kFail = true := by
  simp [recordPass, recordFailure, hasFailure, List.any]

/-- info: 'IR12ProofCache.unrelated_edit_reuses_proof' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unrelated_edit_reuses_proof

/-- info: 'IR12ProofCache.changed_semantics_invalidates_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms changed_semantics_invalidates_all

/-- info: 'IR12ProofCache.changed_bytes_invalidates_artifact_keeps_proof' depends on axioms: [propext] -/
#guard_msgs in
#print axioms changed_bytes_invalidates_artifact_keeps_proof

/-- info: 'IR12ProofCache.changed_device_or_workload_invalidates_measurement_only' depends on axioms: [propext] -/
#guard_msgs in
#print axioms changed_device_or_workload_invalidates_measurement_only

/-- info: 'IR12ProofCache.failure_preserved_after_pass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms failure_preserved_after_pass
end IR12ProofCache
