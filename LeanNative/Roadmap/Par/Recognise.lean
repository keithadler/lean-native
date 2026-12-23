import LeanNative.Roadmap.Par.Refine
import LeanNative.Proofs.Dataflow.ExtractProofs
import LeanNative.Proofs.Dataflow.ParamSoundness
import LeanNative.Proofs.Dataflow.ZetaSoundness
/-!
Contract draft 21, rule 2. Which loop term a source definition stands for, and why that is right.
The recogniser is the one production uses today (`extractNormalized`); only the start value 0 is taken.
-/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Dataflow LeanNative.Dataflow.Extract
open LeanNative.Replace (Exp K lower)

/-- One `u64` parameter and a `u64` result. -/
def wordFn (d : Decl) : Bool :=
  match d.params, d.retTy with
  | [p], .scalar .i64 => p.ty == .scalar .i64
  | _, _ => false

/-- The loop term of a source definition, if the recogniser knows it. -/
def parTerm? (d : Decl) (src : Lean.Expr) : Option Exp :=
  if wordFn d then
    match extractNormalized src 0 with
    | some (.fusedMapReduce _ z .square .u64Add) => if z = 0 then some sqE else none
    | _ => none
  else none

/-- What production writes in place of the ingested declaration. -/
def markPar (d : Decl) (src : Lean.Expr) : Option (Exp × Decl) :=
  (parTerm? d src).map fun e => (e, { lower d.name (seqK e) with recursive := true })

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

/-- Copy of `recognizeSquareSound` (`Proofs/Dataflow/CheckedSoundness.lean`), whose file imports the driver. -/
theorem squareSource {src : Lean.Expr} {probe z : UInt64}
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

/-- The recognised source definition is the loop `seqK e`, for every `n`. -/
theorem parTerm_source {d : Decl} {src : Lean.Expr} {e : Exp} (h : parTerm? d src = some e) :
    wordFn d = true ∧ ownE e = true ∧ ∃ norm, zetaNorm 64 src = some norm ∧
      ∀ n : UInt64, evalRecognizedExpr norm (exprEnv n) = some (.scalar ((seqK e).denote n)) := by
  unfold parTerm? at h
  split at h <;> try contradiction
  rename_i hw
  split at h <;> try contradiction
  rename_i probe z hx
  split at h <;> try contradiction
  rename_i hz; subst hz; cases h
  obtain ⟨norm, hn, run⟩ := squareSource hx
  refine ⟨hw, by decide, norm, hn, fun n => ?_⟩
  rw [run n, ← sumSquares_eq]; rfl

/-- The declaration production writes: it runs in every program and heap, leaves the heap as it is and
    returns exactly what the source definition evaluates to. -/
theorem markPar_sound {d d' : Decl} {src : Lean.Expr} {e : Exp} (h : markPar d src = some (e, d')) :
    d' = { lower d.name (seqK e) with recursive := true } ∧ ∃ norm, zetaNorm 64 src = some norm ∧
      ∀ (P : ProgEnv) (heap : Heap) (n : UInt64), ∃ s env,
        evalRecognizedExpr norm (exprEnv n) = some (.scalar s) ∧
        bindParamList d'.params [word n] [] = some env ∧
        OmniEval P env [] heap d'.body (fun v heap' => v = word s ∧ heap' = heap) := by
  unfold markPar at h
  cases ht : parTerm? d src with
  | none => simp [ht] at h
  | some e' =>
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, ho, norm, hn, run⟩ := parTerm_source ht
    refine ⟨rfl, norm, hn, fun P heap n => ⟨_, _, run n, rfl, ?_⟩⟩
    exact (seq_computes ho (f := d.name)).runs P heap n _ rfl

/-! ## It answers both ways -/
def okSrc (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x) 0
def seed1 (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x) 1
def subSrc (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc - x * x) 0
def shorter (n : UInt64) : UInt64 := (List.range (n.toNat - 1)).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x) 0
def cube (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x * x) 0
def cand : Decl := { name := "f", params := [{ id := 0, ty := i64 }], retTy := i64, body := .ret 0 }
def seen (c : Lean.Name) : Lean.CoreM Bool := do
  let some (.defnInfo i) := (← Lean.getEnv).find? c | throwError "no definition"
  return (markPar cand i.value).isSome
#eval seen ``okSrc -- true
#eval [``seed1, ``subSrc, ``shorter, ``cube].mapM seen -- all false
#eval return (markPar { cand with retTy := .scalar .i32 } ((← Lean.getEnv).find? ``okSrc |>.get!.value!)).isNone
#print axioms markPar_sound
end ThreadRules
