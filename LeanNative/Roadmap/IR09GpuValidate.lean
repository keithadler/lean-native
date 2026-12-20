import Init

/-!
IR-09: symbolic validation of a CUDA kernel launch contract. A `GpuKernelSpec`
is an artifact descriptor; `ValidationTier.symbolicOnly` records that an
accepted descriptor was checked only on integer launch geometry (global
indexing, checked tails, arithmetic widths, multi-block reductions). Nothing
here claims a kernel was emitted, loaded, executed or observed on a physical
GPU; driver, toolchain, PTX/JIT and hardware behaviour remain explicit runtime
trust boundaries outside this checker. Standard axioms only.
-/

namespace IR09GpuValidate

inductive Backend | cuda deriving DecidableEq, Repr
inductive ValidationTier | symbolicOnly deriving DecidableEq, Repr

structure GpuKernelSpec where
  backend : Backend
  blockSize : Nat
  gridSize : Nat
  n : Nat
  tailGuarded : Bool
  indexWidthBits : Nat
  multiBlockReduce : Bool
  artifactMagicOk : Bool
  tier : ValidationTier := .symbolicOnly
  deriving DecidableEq, Repr

inductive ValidationError where
  | malformedArtifact | invalidBlockSize | insufficientGridCoverage
  | indexWidthOverflow | missingTailGuard | missingMultiBlockReduce
  deriving DecidableEq, Repr

def validateGpuKernel (k : GpuKernelSpec) : Except ValidationError Unit :=
  if !k.artifactMagicOk then .error .malformedArtifact
  else if (k.blockSize == 0 || k.blockSize > 1024) = true then .error .invalidBlockSize
  else if (k.gridSize * k.blockSize < k.n) = true then .error .insufficientGridCoverage
  else if (k.gridSize * k.blockSize ≥ 2 ^ k.indexWidthBits) = true then .error .indexWidthOverflow
  else if (k.n < k.gridSize * k.blockSize && !k.tailGuarded) = true then .error .missingTailGuard
  else if (k.gridSize > 1 && !k.multiBlockReduce) = true then .error .missingMultiBlockReduce
  else .ok ()

def decodedGlobalIndex (k : GpuKernelSpec) (bid tid : Nat) : Nat :=
  k.blockSize * bid + tid

structure Accepted (k : GpuKernelSpec) : Prop where
  backend : k.backend = .cuda
  tier : k.tier = .symbolicOnly
  magic : k.artifactMagicOk = true
  blockPos : 0 < k.blockSize
  blockLe : k.blockSize ≤ 1024
  coversGlobal : k.n ≤ k.gridSize * k.blockSize
  widthSafe : k.gridSize * k.blockSize < 2 ^ k.indexWidthBits
  tailGuard : k.n < k.gridSize * k.blockSize → k.tailGuarded = true
  reduce : 1 < k.gridSize → k.multiBlockReduce = true

private theorem bool_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

theorem accepted_of_validate {k : GpuKernelSpec} {u : Unit}
    (h : validateGpuKernel k = .ok u) : Accepted k := by
  unfold validateGpuKernel at h
  repeat (split at h; first | cases h)
  rename_i h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hb : k.backend <;> simp_all
  · rfl
  · have hb := bool_false_of_not_true h1; cases hm : k.artifactMagicOk
    · exfalso; simp [hm] at hb
    · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h2; omega
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h2; omega
  · exact Nat.not_lt.mp (by simpa using h3)
  · exact Nat.not_le.mp (by simpa using h4)
  · intro hne
    cases hg : k.tailGuarded
    · exfalso; apply h5; simp [hg, hne]
    · rfl
  · intro hgt
    cases hg : k.multiBlockReduce
    · exfalso; apply h6; simp [hg, hgt]
    · rfl

private theorem mem_bound {k : GpuKernelSpec} {bid tid : Nat}
    (hbid : bid < k.gridSize) (htid : tid < k.blockSize) :
    decodedGlobalIndex k bid tid < k.gridSize * k.blockSize := by
  unfold decodedGlobalIndex
  have h1 := Nat.add_lt_add_left htid (k.blockSize * bid)
  have h2 : k.blockSize * bid + k.blockSize = k.blockSize * (bid + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h3 : k.blockSize * (bid + 1) ≤ k.blockSize * k.gridSize := Nat.mul_le_mul_left _ hbid
  rw [Nat.mul_comm k.blockSize k.gridSize] at h3
  omega

theorem validateGpuKernel_sound {k : GpuKernelSpec} (u : Unit)
    (h : validateGpuKernel k = .ok u) :
    Accepted k ∧
    (∀ gid : Nat, gid < k.n → ∃ p : Nat × Nat,
      p.1 < k.gridSize ∧ p.2 < k.blockSize ∧
      decodedGlobalIndex k p.1 p.2 = gid ∧ decodedGlobalIndex k p.1 p.2 < k.n ∧
      (k.n < k.gridSize * k.blockSize → k.tailGuarded = true) ∧
      (∀ q : Nat × Nat, q.1 < k.gridSize → q.2 < k.blockSize →
        decodedGlobalIndex k q.1 q.2 = gid → q = p)) ∧
    (∀ (bid tid : Nat), bid < k.gridSize → tid < k.blockSize →
      decodedGlobalIndex k bid tid < k.gridSize * k.blockSize) ∧
    (∀ (bid tid : Nat), bid < k.gridSize → tid < k.blockSize →
      decodedGlobalIndex k bid tid < 2 ^ k.indexWidthBits) := by
  have ha := accepted_of_validate h
  have hbpos := ha.blockPos
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro gid hgid
    have hval : decodedGlobalIndex k (gid / k.blockSize) (gid % k.blockSize) = gid := by
      unfold decodedGlobalIndex; exact Nat.div_add_mod gid k.blockSize
    refine ⟨(gid / k.blockSize, gid % k.blockSize), ⟨?_, Nat.mod_lt _ hbpos, hval, ?_,
      ha.tailGuard, ?_⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hbpos]; have := ha.coversGlobal; omega
    · rw [hval]; exact hgid
    · rintro ⟨bid, tid⟩ hb' ht' heq
      dsimp only at heq hb' ht'
      unfold decodedGlobalIndex at heq
      have hdiv : gid / k.blockSize = bid := by
        rw [← heq]; show (k.blockSize * bid + tid) / k.blockSize = bid
        rw [Nat.mul_add_div hbpos, Nat.div_eq_of_lt ht', Nat.add_zero]
      have hmod : gid % k.blockSize = tid := by
        rw [← heq]; show (k.blockSize * bid + tid) % k.blockSize = tid
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ht']
      exact Prod.ext hdiv.symm hmod.symm
  · exact fun _ _ hb ht => mem_bound hb ht
  · exact fun _ _ hb ht => Nat.lt_of_lt_of_le (mem_bound hb ht) (Nat.le_of_lt ha.widthSafe)

def mkCuda (blockSize gridSize n : Nat) (tailGuarded : Bool := true)
    (indexWidthBits : Nat := 64) (multiBlockReduce : Bool := true)
    (artifactMagicOk : Bool := true) : GpuKernelSpec :=
  ⟨.cuda, blockSize, gridSize, n, tailGuarded, indexWidthBits,
    multiBlockReduce, artifactMagicOk, .symbolicOnly⟩

-- Build-time oracle: `6` = accepted, `0..5` = fail-closed errors in branch order.
def rawCheck (k : GpuKernelSpec) : Nat :=
  if !k.artifactMagicOk then 0
  else if (k.blockSize == 0 || k.blockSize > 1024) = true then 1
  else if (k.gridSize * k.blockSize < k.n) = true then 2
  else if (k.gridSize * k.blockSize ≥ 2 ^ k.indexWidthBits) = true then 3
  else if (k.n < k.gridSize * k.blockSize && !k.tailGuarded) = true then 4
  else if (k.gridSize > 1 && !k.multiBlockReduce) = true then 5
  else 6

private theorem rawCheck_eq_six_of_ok {k : GpuKernelSpec} {u : Unit}
    (h : validateGpuKernel k = .ok u) : rawCheck k = 6 := by
  unfold validateGpuKernel at h
  repeat (split at h; first | cases h)
  rename_i h1 h2 h3 h4 h5 h6
  have hh1 : (!k.artifactMagicOk) = false := bool_false_of_not_true h1
  have hh2 : (k.blockSize == 0 || k.blockSize > 1024) = false := bool_false_of_not_true h2
  have hh3 : ¬ (k.gridSize * k.blockSize < k.n) := by
    intro hlt; apply h3; simp [hlt]
  have hh4 : ¬ (k.gridSize * k.blockSize ≥ 2 ^ k.indexWidthBits) := by
    intro hge; apply h4; simp [hge]
  have hh5 : (k.n < k.gridSize * k.blockSize && !k.tailGuarded) = false := bool_false_of_not_true h5
  have hh6 : (decide (k.gridSize > 1) && !k.multiBlockReduce) = false := bool_false_of_not_true h6
  unfold rawCheck
  rw [hh1, hh2, hh5, hh6]
  simp only [hh3, hh4]
  rfl

private theorem ok_of_rawCheck_eq_six {k : GpuKernelSpec} (h : rawCheck k = 6) :
    ∃ u : Unit, validateGpuKernel k = .ok u := by
  unfold rawCheck at h
  by_cases c1 : (!k.artifactMagicOk) = true
  · rw [ite_eq_left c1] at h; omega
  rw [ite_eq_right c1] at h
  by_cases c2 : (k.blockSize == 0 || k.blockSize > 1024) = true
  · rw [ite_eq_left c2] at h; omega
  rw [ite_eq_right c2] at h
  by_cases c3 : (k.gridSize * k.blockSize < k.n) = true
  · rw [ite_eq_left c3] at h; omega
  rw [ite_eq_right c3] at h
  by_cases c4 : (k.gridSize * k.blockSize ≥ 2 ^ k.indexWidthBits) = true
  · rw [ite_eq_left c4] at h; omega
  rw [ite_eq_right c4] at h
  by_cases c5 : (k.n < k.gridSize * k.blockSize && !k.tailGuarded) = true
  · rw [ite_eq_left c5] at h; omega
  rw [ite_eq_right c5] at h
  by_cases c6 : (k.gridSize > 1 && !k.multiBlockReduce) = true
  · rw [ite_eq_left c6] at h; omega
  rw [ite_eq_right c6] at h
  exact ⟨(), by unfold validateGpuKernel; rw [ite_eq_right c1, ite_eq_right c2,
    ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6]⟩

theorem rawCheck_0 : rawCheck (mkCuda 256 1 0) = 6 := by decide
theorem rawCheck_1 : rawCheck (mkCuda 1 1 1 false) = 6 := by decide
theorem rawCheck_1023 : rawCheck (mkCuda 256 4 1023) = 6 := by decide
theorem rawCheck_1024 : rawCheck (mkCuda 256 4 1024 false) = 6 := by decide
theorem rawCheck_1025 : rawCheck (mkCuda 256 5 1025 true) = 6 := by decide
theorem rawCheck_large : rawCheck (mkCuda 256 3907 1000003 true) = 6 := by decide

theorem positive_0 : ∃ u : Unit, validateGpuKernel (mkCuda 256 1 0) = .ok u := ok_of_rawCheck_eq_six rawCheck_0
theorem positive_1 : ∃ u : Unit, validateGpuKernel (mkCuda 1 1 1 false) = .ok u := ok_of_rawCheck_eq_six rawCheck_1
theorem positive_1023 : ∃ u : Unit, validateGpuKernel (mkCuda 256 4 1023) = .ok u := ok_of_rawCheck_eq_six rawCheck_1023
theorem positive_1024 : ∃ u : Unit, validateGpuKernel (mkCuda 256 4 1024 false) = .ok u := ok_of_rawCheck_eq_six rawCheck_1024
theorem positive_1025 : ∃ u : Unit, validateGpuKernel (mkCuda 256 5 1025 true) = .ok u := ok_of_rawCheck_eq_six rawCheck_1025
theorem positive_large_irregular : ∃ u : Unit, validateGpuKernel (mkCuda 256 3907 1000003 true) = .ok u := ok_of_rawCheck_eq_six rawCheck_large

theorem positive_1025_sound :
    Accepted (mkCuda 256 5 1025 true) ∧
    (∀ gid : Nat, gid < 1025 → ∃ p : Nat × Nat,
      p.1 < 5 ∧ p.2 < 256 ∧ decodedGlobalIndex (mkCuda 256 5 1025 true) p.1 p.2 = gid) := by
  obtain ⟨u, hu⟩ := positive_1025
  have hsound := validateGpuKernel_sound u hu
  refine ⟨accepted_of_validate hu, fun gid hgid => ?_⟩
  match hsound.2.1 gid hgid with
  | ⟨p, h1, h2, h3, _, _, _⟩ => exact ⟨p, h1, h2, h3⟩

theorem negative_malformed : validateGpuKernel (mkCuda 256 4 1024 false 64 true false) = .error .malformedArtifact := by unfold validateGpuKernel mkCuda; simp
theorem negative_blockSize_zero : validateGpuKernel (mkCuda 0 1 0) = .error .invalidBlockSize := by unfold validateGpuKernel mkCuda; simp
theorem negative_blockSize_large : validateGpuKernel (mkCuda 1025 1 1) = .error .invalidBlockSize := by unfold validateGpuKernel mkCuda; simp
theorem negative_uncovered : validateGpuKernel (mkCuda 256 3 1024) = .error .insufficientGridCoverage := by unfold validateGpuKernel mkCuda; simp
theorem negative_overflow : validateGpuKernel (mkCuda 256 1 256 true 8 false) = .error .indexWidthOverflow := by unfold validateGpuKernel mkCuda; simp
theorem negative_tail_1025 : validateGpuKernel (mkCuda 256 5 1025 false) = .error .missingTailGuard := by unfold validateGpuKernel mkCuda; simp
theorem negative_tail_partial_block : validateGpuKernel (mkCuda 256 5 1024 false) = .error .missingTailGuard := by unfold validateGpuKernel mkCuda; simp
theorem negative_tail_overshoot : validateGpuKernel (mkCuda 256 2 256 false) = .error .missingTailGuard := by unfold validateGpuKernel mkCuda; simp
theorem negative_reduce : validateGpuKernel (mkCuda 256 4 1024 false 64 false) = .error .missingMultiBlockReduce := by unfold validateGpuKernel mkCuda; simp
theorem negative_reduce_1025 : validateGpuKernel (mkCuda 256 5 1025 true 64 false) = .error .missingMultiBlockReduce := by unfold validateGpuKernel mkCuda; simp

theorem tier_is_symbolic_only (blockSize gridSize n : Nat) :
    (mkCuda blockSize gridSize n).tier = .symbolicOnly := rfl

end IR09GpuValidate
