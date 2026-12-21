import LeanNative.Dataflow.Lower

namespace LeanNative.Driver.ParallelPool

open LeanNative.Dataflow LeanNative.IR.LNIR0

/-- Check the actual lowering result before compressing adjacent bounds to cuts.
    Equality to the canonical list also rules out gaps and reordered chunks. -/
def validBounds (n w : Nat) (ds : List ChunkDesc) : Prop :=
  2 ≤ w ∧ w ≤ maxWorkers ∧ w ≤ n ∧ ds.length = w ∧
  ds.Pairwise (fun a b => a.hi ≤ b.lo) ∧ ds = descriptors n w

instance (n w : Nat) (ds : List ChunkDesc) : Decidable (validBounds n w ds) := by
  unfold validBounds
  infer_instance

theorem bounds_spec {n w : Nat} {ds : List ChunkDesc} (h : validBounds n w ds) :
    ds.Pairwise (fun a b => a.hi ≤ b.lo) ∧
    ds.flatMap (fun d => rangeChunk (d.lo, d.hi)) = List.range n := by
  obtain ⟨hw, _, _, _, disjoint, rfl⟩ := h
  refine ⟨disjoint, ?_⟩
  simpa [descriptors, List.flatMap_map, Function.comp_def] using chunkCoverage n w (by omega)

/-- C1 specializes only closed square/add jobs. The domain and seed are literals;
    there is no environment ABI, even for retained objects. -/
def checkedCuts (n : UInt64) (w : Nat) (captures : List Param)
    (ds : List ChunkDesc) : Option (List UInt64) := do
  guard captures.isEmpty
  guard (validBounds n.toNat w ds)
  return ((ds.take (w - 1)).map fun d => UInt64.ofNat d.hi) ++ List.replicate (16 - w) 0

/-- Staged hybrid consumer. Compile the returned module using `build-exe`
    with `--backend=hybrid --enable-dataflow` so the fallback is squareBodyParam.
    Each specialized function has a closed domain: no runtime n can invalidate
    the static cuts. The caller adds the seed once, including on replay. -/
def emitModule (n seed : UInt64) (hw : HardwareProfile) (widths : List Nat)
    (captures : List Param := []) : String := Id.run do
  let plan := DataflowPlan.fusedMapReduce n seed .square .u64Add
  let params := String.intercalate " " ((List.range 17).map fun i => s!"x{i}")
  let mut defs := "def sumSquares (n : UInt64) : UInt64 :=\n" ++
    "  (List.range n.toNat).foldl (fun acc i =>\n    let x := UInt64.ofNat i\n    acc + x * x) 0\n"
  let mut calls := "def main : IO Unit := do\n  pure ()\n"
  let mut usesPool := false
  for (w, i) in widths.zipIdx do
    let mut expr := "sumSquares bound"
    if let .multicore _ _ ds := lowerChecked (squareBody 0 n seed) plan {} hw (.parChunked w) then
      if let some cuts := checkedCuts n w captures ds then
        usesPool := true
        let args := String.intercalate " " (cuts.map toString)
        expr := s!"if bound != {n} then sumSquares bound else\n    let r := pool bound {w} {args}\n    if r == 0 then sumSquares bound else r"
    defs := defs ++ s!"@[noinline] def job{i} (bound : UInt64) : UInt64 :=\n  {expr}\n"
    calls := calls ++ s!"  IO.println (\"{n} 0 \" ++ toString (job{i} {n} + {seed}))\n"
  let decl := if usesPool then
    s!"@[extern \"ln_pool_sumsq\"] opaque pool ({params} : UInt64) : UInt64\n" else ""
  return decl ++ defs ++ calls

end LeanNative.Driver.ParallelPool
