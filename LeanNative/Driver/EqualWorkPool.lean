import LeanNative.Dataflow.Lower
import LeanNative.Driver.ParallelPool

namespace LeanNative.Driver.EqualWorkPool

open LeanNative.Dataflow
open LeanNative.Driver.ParallelPool

/-!
# Equal-work chunk invariance (`WL-PAR-MIXSUM`)

The Stage C2 equal-work benchmark runs one compiled SplitMix64 reduction over the
index domain `[0, n)`. The `W = 1` arm evaluates that reduction in a single chunk;
the `W = 2..16` arm splits the same domain into ordered chunks, evaluates the same
reduction once per chunk, and adds the per-chunk digests in order.

This module proves the two arms agree for every chunk list the pool driver accepts
(`LeanNative.Driver.ParallelPool.bounds_spec`), and that a single chunk covering
the whole domain is the same digest again.

Scope: this proves the *specification* is chunk-invariant. It does not prove that
the C kernel `ln_eqwork_chunk` in `runtime/lean_native_rt.c` implements this
specification. That obligation is discharged by the digest oracle and the
disassembly gate in `benchmarks/g10_eqwork_scaling.py`.
-/

/-- Reduction modulus of the compiled `UInt64` accumulator. -/
def MIX_MASK : Nat := 2 ^ 64

/-- SplitMix64 finalizer of one index, exactly the arithmetic of `ln_eqwork_chunk`. -/
def mix64 (i : Nat) : Nat :=
  let z := (i + 0x9E3779B97F4A7C15) % MIX_MASK
  let z := ((z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9) % MIX_MASK
  let z := ((z ^^^ (z >>> 27)) * 0x94D049BB133111EB) % MIX_MASK
  (z ^^^ (z >>> 31)) % MIX_MASK

/-- One compiled accumulation step: add one index digest, wrapping at `2 ^ 64`. -/
def mixStep (acc i : Nat) : Nat := (acc + mix64 i) % MIX_MASK

/-- Digest of an ordered index list. `ln_eqwork_chunk` runs this fold over `[lo, hi)`. -/
def digestRange (xs : List Nat) : Nat := xs.foldl mixStep 0

/-- Digest of one chunk descriptor: the work a single worker performs. -/
def chunkDigest (d : ChunkDesc) : Nat := digestRange (rangeChunk (d.lo, d.hi))

/-- Digest of a chunk list. Each worker folds its own chunk and the caller adds
    the per-chunk digests in order, wrapping at `2 ^ 64`, as `ln_pool_eqwork` does. -/
def poolDigest (ds : List ChunkDesc) : Nat :=
  ds.foldl (fun acc d => (acc + chunkDigest d) % MIX_MASK) 0

/-! ## Modular absorption -/

theorem mix64_lt (i : Nat) : mix64 i < MIX_MASK := by
  unfold mix64
  exact Nat.mod_lt _ (by decide)

theorem mixStep_lt (acc i : Nat) : mixStep acc i < MIX_MASK :=
  Nat.mod_lt _ (by decide)

theorem add_mod_absorb (a b : Nat) : (a + b % MIX_MASK) % MIX_MASK = (a + b) % MIX_MASK := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_add_absorb (a b : Nat) : (a % MIX_MASK + b) % MIX_MASK = (a + b) % MIX_MASK :=
  Nat.mod_add_mod a MIX_MASK b

/-! ## The fold is a wrapping sum of per-index digests -/

theorem foldl_mixStep (xs : List Nat) (acc : Nat) (h : acc < MIX_MASK) :
    xs.foldl mixStep acc = (acc + (xs.map mix64).sum) % MIX_MASK := by
  induction xs generalizing acc with
  | nil =>
    rw [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero, Nat.mod_eq_of_lt h]
  | cons i xs ih =>
    rw [List.foldl_cons, ih (mixStep acc i) (mixStep_lt acc i),
        List.map_cons, List.sum_cons]
    unfold mixStep
    rw [mod_add_absorb, ← Nat.add_assoc]

theorem digestRange_eq_sum (xs : List Nat) :
    digestRange xs = (xs.map mix64).sum % MIX_MASK := by
  unfold digestRange
  rw [foldl_mixStep xs 0 (by decide), Nat.zero_add]

theorem digestRange_append (xs ys : List Nat) :
    digestRange (xs ++ ys) = (digestRange xs + digestRange ys) % MIX_MASK := by
  rw [digestRange_eq_sum, digestRange_eq_sum, digestRange_eq_sum,
      List.map_append, List.sum_append, Nat.add_mod]

theorem digestRange_lt (xs : List Nat) : digestRange xs < MIX_MASK := by
  rw [digestRange_eq_sum]
  exact Nat.mod_lt _ (by decide)

/-! ## Chunk invariance over `bounds_spec` -/

theorem foldl_poolDigest (ds : List ChunkDesc) (acc : Nat) (h : acc < MIX_MASK) :
    ds.foldl (fun a d => (a + chunkDigest d) % MIX_MASK) acc =
      (acc + digestRange (ds.flatMap (fun d => rangeChunk (d.lo, d.hi)))) % MIX_MASK := by
  induction ds generalizing acc with
  | nil =>
    rw [List.foldl_nil, List.flatMap_nil]
    unfold digestRange
    rw [List.foldl_nil, Nat.add_zero, Nat.mod_eq_of_lt h]
  | cons d ds ih =>
    have h' : (acc + chunkDigest d) % MIX_MASK < MIX_MASK := Nat.mod_lt _ (by decide)
    rw [List.foldl_cons, ih _ h', List.flatMap_cons, digestRange_append, chunkDigest]
    rw [mod_add_absorb, add_mod_absorb, Nat.add_assoc]

theorem poolDigest_eq_digestRange (ds : List ChunkDesc) :
    poolDigest ds = digestRange (ds.flatMap (fun d => rangeChunk (d.lo, d.hi))) := by
  unfold poolDigest
  rw [foldl_poolDigest ds 0 (by decide), Nat.zero_add, Nat.mod_eq_of_lt (digestRange_lt _)]

/-- Every chunk list the pool driver accepts digests to the sequential digest. -/
theorem equal_work_digest {n w : Nat} {ds : List ChunkDesc} (h : validBounds n w ds) :
    poolDigest ds = digestRange (List.range n) := by
  rw [poolDigest_eq_digestRange, (bounds_spec h).2]

/-- The `W = 1` arm: one chunk over the whole domain, no team. -/
theorem single_chunk_digest (n : Nat) :
    poolDigest [⟨0, n⟩] = digestRange (List.range n) := by
  rw [poolDigest_eq_digestRange]
  simp [rangeChunk, List.range_eq_range']

/-- The benchmark claim: the chunked arm and the single-chunk arm agree. -/
theorem equal_work_seq_par {n w : Nat} {ds : List ChunkDesc} (h : validBounds n w ds) :
    poolDigest ds = poolDigest [⟨0, n⟩] :=
  Eq.trans (equal_work_digest h) (single_chunk_digest n).symm

/-- Width irrelevance: two accepted chunk lists over the same domain agree. -/
theorem chunk_width_irrelevant {n w w' : Nat} {ds ds' : List ChunkDesc}
    (h : validBounds n w ds) (h' : validBounds n w' ds') :
    poolDigest ds = poolDigest ds' :=
  Eq.trans (equal_work_digest h) (equal_work_digest h').symm

/-! ## Non-vacuity: coverage and offsets are load-bearing -/

theorem kat_digest_n1 : digestRange (List.range 1) = 16294208416658607535 := by decide

theorem kat_coverage_matters : poolDigest [⟨0, 1⟩, ⟨2, 3⟩] ≠ digestRange (List.range 3) := by decide

theorem kat_width_split_agrees : poolDigest [⟨0, 2⟩, ⟨2, 4⟩] = poolDigest [⟨0, 1⟩, ⟨1, 4⟩] := by
  decide

theorem kat_offset_matters : poolDigest [⟨0, 1⟩, ⟨1, 2⟩] ≠ poolDigest [⟨1, 2⟩, ⟨2, 3⟩] := by decide

end LeanNative.Driver.EqualWorkPool
