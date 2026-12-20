import LeanNative.Driver.BuildExe
import LeanNative.Proofs.Dataflow.ExtractProofs
import LeanNative.Proofs.Dataflow.ParamSoundness
import LeanNative.Proofs.Dataflow.ZetaSoundness

namespace LeanNative.Dataflow
open IR IR.LNIR0 Semantics Extract Driver.BuildExe

/-- Probing at zero identifies the producer, operation and seed, never the trip count. -/
private theorem specializeSquare {k : Kernel} {f : UInt64 → DataflowPlan} {probe z : UInt64}
    (h : Extract.extract k = some f) (shape : f 0 = .fusedMapReduce probe z .square .u64Add) :
    ∀ n, f n = .fusedMapReduce n z .square .u64Add := by
  cases k <;> simp only [Extract.extract, bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, reduceCtorEq] at h
  case map => subst f; contradiction
  case scanl => obtain ⟨_, _, rfl⟩ := h; contradiction
  case pair => obtain ⟨_, _, _, _, rfl⟩ := h; contradiction
  case foldl xs seed op =>
    obtain ⟨_, _, rfl⟩ := h
    cases xs <;> cases shape
    intro n; rfl

theorem recognizeSquareSound {src : Lean.Expr} {probe z : UInt64}
    (h : extractNormalized src 0 = some (.fusedMapReduce probe z .square .u64Add)) :
    ∃ norm, zetaNorm 64 src = some norm ∧ ∀ n : UInt64,
      evalRecognizedExpr norm (exprEnv n) = some (.scalar ((List.range n.toNat).foldl squareStep z)) := by
  simp only [extractNormalized, extractZeta?, recognizeZeta?, bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨k, ⟨norm, hz, hk⟩, f, hf, shape⟩ := h
  refine ⟨norm, hz, fun n => ?_⟩
  have run := (recognize_sound noExtensions.sound hk (show ValRel (exprEnv n) n from fun _ => rfl)).trans
    (extract_sound hf (show ValRel (exprEnv n) n from fun _ => rfl))
  rw [specializeSquare hf shape n] at run
  exact run

theorem lowerCheckedSeqSound {df body : Code} {p : DataflowPlan} {b : VarId}
    (h : lowerCheckedSeq? df p b {} = some body) :
    ∃ probe z, p = .fusedMapReduce probe z .square .u64Add ∧
      (body == df) = false ∧ ∀ n : UInt64, OmniEval {} [(b,word n)] [] {} body
        (returns ((List.range n.toNat).foldl squareStep z)) := by
  unfold lowerCheckedSeq? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i ne
  cases h
  exact ⟨_, _, rfl, Bool.not_eq_true _ |>.mp ne, fun n => squareBodyParamSound b n _⟩

theorem sig_shape {d : Decl} {b : VarId} (h : dataflowSig? d = some b) :
    ∃ p, d.params = [p] ∧ p.id = b ∧ (p.ty == .scalar .i64) = true ∧
      d.retTy = .scalar .i64 ∧ ∀ v, bindParamList d.params [v] [] = some [(b, v)] := by
  unfold dataflowSig? at h
  split at h <;> try contradiction
  rename_i p params ret
  split at h <;> try contradiction
  rename_i ty
  cases h
  exact ⟨p, params, rfl, ty, ret, fun v => by rw [params]; rfl⟩

/-- The driver's three optional checks, retaining the actual signature parameter. -/
def checkedCandidate (d : Decl) (src : Lean.Expr) : Option (VarId × Code) := do
  let b ← dataflowSig? d
  let p ← extractNormalized src 0
  return (b, ← lowerCheckedSeq? d.body p b {})

theorem tryCheckedDataflow_fallback {d : Decl} {src : Lean.Expr}
    (h : checkedCandidate d src = none) : tryCheckedDataflow d src = d := by
  unfold tryCheckedDataflow
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i b hb _ p hp _ body hc
  simp [checkedCandidate, hb, hp, hc] at h

theorem tryCheckedDataflow_sound {d : Decl} {src : Lean.Expr} {b : VarId} {body : Code}
    (h : checkedCandidate d src = some (b,body)) :
    dataflowSig? d = some b ∧ tryCheckedDataflow d src = {d with body := body} ∧
    ∃ norm z, zetaNorm 64 src = some norm ∧ ∀ n : UInt64,
      let sum := (List.range n.toNat).foldl squareStep z
      evalRecognizedExpr norm (exprEnv n) = some (.scalar sum) ∧
      ∃ env, bindParamList d.params [word n] [] = some env ∧
        OmniEval {} env [] {} (tryCheckedDataflow d src).body (returns sum) := by
  simp only [checkedCandidate, bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, hb, _, hp, _, hc, rfl, rfl⟩ := h
  obtain ⟨_, _, rfl, ne, run⟩ := lowerCheckedSeqSound hc
  obtain ⟨norm, hz, source⟩ := recognizeSquareSound hp
  simp only [tryCheckedDataflow, hb, hp, hc, ne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, _, _, _, _, bound⟩ := sig_shape hb
  exact ⟨trivial, trivial, norm, _, hz, fun n => ⟨source n, _, bound (word n), run n⟩⟩

/-- A changed declaration always comes from a successful candidate, even for
    clients that only observe the driver's declaration-valued interface. -/
theorem rewritten_sumSquares {d : Decl} {src : Lean.Expr} (changed : tryCheckedDataflow d src ≠ d) :
    ∃ b norm z, dataflowSig? d = some b ∧ zetaNorm 64 src = some norm ∧ ∀ n : UInt64,
      let sum := (List.range n.toNat).foldl (fun acc i => acc + UInt64.ofNat i * UInt64.ofNat i) z
      evalRecognizedExpr norm (exprEnv n) = some (.scalar sum) ∧
      ∃ env, bindParamList d.params [word n] [] = some env ∧
        OmniEval {} env [] {} (tryCheckedDataflow d src).body (returns sum) := by
  cases h : checkedCandidate d src with
  | none => exact False.elim (changed (tryCheckedDataflow_fallback h))
  | some pair =>
    obtain ⟨b, body⟩ := pair
    obtain ⟨sig, _, norm, z, hz, result⟩ := tryCheckedDataflow_sound h
    exact ⟨b, norm, z, sig, hz, result⟩

end LeanNative.Dataflow
