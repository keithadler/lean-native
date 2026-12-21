import LeanNative.Proofs.Dataflow.CheckedSoundness
import LeanNative.Admission.Contract

namespace LeanNative.Dataflow
open IR IR.LNIR0 Semantics Extract Driver.BuildExe

/- The unmatched branch never compares bodies. The observable zip count does,
so we need reflexivity of the actual nested IR comparator even on that branch. -/
deriving instance ReflBEq for ScalarTy, LNIRType, Lit, PrimOp, Param, GuardCond

theorem code_bne_self (c : Code) : (c != c) = false := by
  suffices Code.exactEq c c = true by
    change (!Code.exactEq c c) = false
    simp [this]
  induction c using Code.rec
    (motive_2 := fun xs => Code.exactEqAltList xs xs = true)
    (motive_3 := fun x => Code.exactEqOpt x x = true)
    (motive_4 := fun a => Code.exactEqAlt a a = true) <;>
    simp_all [Code.exactEq, Code.exactEqAltList, Code.exactEqOpt, Code.exactEqAlt]

variable (m : Module) (cs : List (String × Lean.Expr))

/-- Both counters together count exactly the declarations with a name hit,
even for duplicate names. Only changed bodies contribute to `rewritten`. -/
theorem wireCheckedDataflowModule_stats_bound :
    let (out, st) := wireCheckedDataflowModule m cs
    st.rewritten + st.fallback ≤ m.decls.length ∧
    st.rewritten = (m.decls.zip out.decls).countP (fun (d, d') => d'.body != d.body) ∧
    st.rewritten + st.fallback = m.decls.countP (fun d =>
      (cs.find? (fun c => c.1 == d.name)).isSome) := by
  unfold wireCheckedDataflowModule
  generalize m.decls = ds
  induction ds with
  | nil => simp [wireCheckedDataflowModule.go]
  | cons d ds ih =>
    cases ht : wireCheckedDataflowModule.go cs ds with
    | mk tail st =>
      rw [ht] at ih
      obtain ⟨le, count, hits⟩ := ih
      simp at count
      rw [wireCheckedDataflowModule.go, ht]
      cases hf : cs.find? (fun c => c.1 == d.name) with
      | none => simp [hf, code_bne_self] <;> omega
      | some p =>
        obtain ⟨name, src⟩ := p
        cases hc : ((tryCheckedDataflow d src).body != d.body) <;>
          simp [hf, hc, code_bne_self] <;> omega

/-- Positional correspondence, with first-match provenance and a semantic
witness for every changed output. No uniqueness premise on either list. -/
theorem wireCheckedDataflowModule_decl_sound :
    let ds := (wireCheckedDataflowModule m cs).1.decls
    ds.length = m.decls.length ∧
    ∀ d d', (d, d') ∈ m.decls.zip ds → d' = d ∨
      ∃ src, cs.find? (fun c => c.1 == d.name) = some (d.name, src) ∧
        d' = tryCheckedDataflow d src ∧ d' ≠ d ∧
        ∃ b norm z, checkedCandidate d src = some (b, d'.body) ∧
          zetaNorm 64 src = some norm ∧ ∀ n : UInt64,
            let sum := (List.range n.toNat).foldl squareStep z
            evalRecognizedExpr norm (exprEnv n) = some (.scalar sum) ∧
            ∃ env, bindParamList d.params [word n] [] = some env ∧
              OmniEval {} env [] {} d'.body (returns sum) := by
  unfold wireCheckedDataflowModule
  generalize m.decls = ds
  induction ds with
  | nil => simp [wireCheckedDataflowModule.go]
  | cons d ds ih =>
    rw [wireCheckedDataflowModule.go]
    generalize wireCheckedDataflowModule.go cs ds = result at ih ⊢
    obtain ⟨tail, st⟩ := result
    dsimp only at ih ⊢
    split <;> try split
    all_goals
      refine ⟨congrArg Nat.succ ih.1, ?_⟩
      intro x y h
      rcases List.mem_cons.mp h with e | e
      case inr => exact ih.2 _ _ e
      cases e
      try exact .inl rfl
    rename_i name src hf hc
    have hit := List.find?_some hf
    have hn : name = d.name := eq_of_beq hit
    subst name
    have ne : tryCheckedDataflow d src ≠ d := by
      intro eq
      simp [eq, code_bne_self] at hc
    refine .inr ⟨src, hf, rfl, ne, ?_⟩
    cases hck : checkedCandidate d src with
    | none => exact (ne (tryCheckedDataflow_fallback hck)).elim
    | some pair =>
      obtain ⟨b, body⟩ := pair
      obtain ⟨_, he, norm, z, hz, run⟩ := tryCheckedDataflow_sound hck
      exact ⟨b, norm, z, by rw [he], hz, run⟩

/-- Only the body can change. Parameters include names, types and borrow flags. -/
theorem wireCheckedDataflowModule_decls_length :
    let out := (wireCheckedDataflowModule m cs).1
    out.decls.length = m.decls.length ∧ out.moduleName = m.moduleName ∧
    out.externSigs = m.externSigs ∧ out.constReads = m.constReads ∧
    ∀ d d', (d, d') ∈ m.decls.zip out.decls →
      d'.name = d.name ∧ d'.params = d.params ∧ d'.retTy = d.retTy ∧ d'.recursive = d.recursive := by
  obtain ⟨len, sound⟩ := wireCheckedDataflowModule_decl_sound m cs
  refine ⟨len, rfl, rfl, rfl, ?_⟩
  intro d d' h
  rcases sound d d' h with rfl | ⟨src, _, eq, _, b, _, _, ck, _⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have frame := eq.trans (tryCheckedDataflow_sound ck).2.1
    rw [frame]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Only candidates actually selected by first-match lookup need to refuse. -/
theorem wireCheckedDataflowModule_fallback_preserves
    (fails : ∀ d ∈ m.decls, ∀ src, cs.find? (fun c => c.1 == d.name) = some (d.name, src) →
      tryCheckedDataflow d src = d) :
    (wireCheckedDataflowModule m cs).1 = m ∧ (wireCheckedDataflowModule m cs).2.rewritten = 0 := by
  suffices ∀ ds : List Decl, (∀ d ∈ ds, d ∈ m.decls) →
      (wireCheckedDataflowModule.go cs ds).1 = ds ∧
      (wireCheckedDataflowModule.go cs ds).2.rewritten = 0 by
    obtain ⟨same, zero⟩ := this m.decls (fun _ h => h)
    exact ⟨congrArg (fun ds => { m with decls := ds }) same, zero⟩
  intro ds
  induction ds with
  | nil => simp [wireCheckedDataflowModule.go]
  | cons d ds ih =>
    intro sub
    specialize ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    rw [wireCheckedDataflowModule.go]
    generalize wireCheckedDataflowModule.go cs ds = result at ih ⊢
    obtain ⟨tail, st⟩ := result
    dsimp only at ih ⊢
    split
    · simp [ih]
    next name src hf =>
      have hit := List.find?_some hf
      have hn : name = d.name := eq_of_beq hit
      subst name
      simp [fails d (sub d (by simp)) src hf, code_bne_self, ih]

theorem wireCheckedDataflowModule_empty_cands :
    wireCheckedDataflowModule m [] = (m, ⟨0, 0⟩) := by
  obtain ⟨same, zero⟩ := wireCheckedDataflowModule_fallback_preserves m [] (by simp)
  have total := (wireCheckedDataflowModule_stats_bound m []).2.2
  simp at total
  refine Prod.ext same ?_
  have noHits : (wireCheckedDataflowModule m []).2.fallback = 0 := total.2
  cases h : (wireCheckedDataflowModule m []).2
  simp_all

/-- Counting every name hit as a rewrite still respects the length bound.
The exact count rejects this mutant on a matched nullary declaration. -/
theorem wireCheckedDataflowModule_unguarded_mutant_refuted :
    let input : Module := { moduleName := "M", decls := [⟨"f", [], .scalar .i64, .unreachable, false⟩] }
    let (out, st) := wireCheckedDataflowModule input [("f", .bvar 0)]
    let mutant := st.rewritten + st.fallback
    out = input ∧ st = ⟨0, 1⟩ ∧ mutant ≤ input.decls.length ∧
      mutant ≠ (input.decls.zip out.decls).countP (fun (d, d') => d'.body != d.body) := by
  simp [wireCheckedDataflowModule, wireCheckedDataflowModule.go, tryCheckedDataflow,
    dataflowSig?, code_bne_self]

/-- Collection includes precisely local impure names resolving to definitions. -/
theorem dataflowCandidates_mem_iff (env : Lean.Environment) (pkg : String)
    (sym : String) (src : Lean.Expr) :
    (sym, src) ∈ dataflowCandidates env pkg ↔
      ∃ n ∈ (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name),
        ∃ ci, env.find? n = some (.defnInfo ci) ∧
          LCNFIngest.mangleDeclName pkg n = sym ∧ ci.value = src := by
  unfold dataflowCandidates
  rw [List.mem_filterMap]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  cases env.find? n with
  | none => simp
  | some info => cases info <;> simp

/-- Even a refused hit has an actual source definition and the ingested symbol. -/
theorem dataflowCandidates_lookup_sound (env : Lean.Environment) (pkg : String)
    (d : Decl) (sym : String) (src : Lean.Expr)
    (hit : (dataflowCandidates env pkg).find? (fun c => c.1 == d.name) = some (sym, src)) :
    sym = d.name ∧
      ∃ n ∈ (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name),
        ∃ ci, env.find? n = some (.defnInfo ci) ∧
          LCNFIngest.mangleDeclName pkg n = d.name ∧ ci.value = src := by
  have matchesName := List.find?_some hit
  have eq : sym = d.name := eq_of_beq matchesName
  subst sym
  exact ⟨rfl, (dataflowCandidates_mem_iff ..).mp (List.mem_of_find?_eq_some hit)⟩

/-- No recognized square/add plan means an exact declaration fallback. -/
theorem tryCheckedDataflow_unsupported (d : Decl) (src : Lean.Expr)
    (unsupported : ∀ probe seed, extractNormalized src 0 ≠
      some (.fusedMapReduce probe seed .square .u64Add)) : tryCheckedDataflow d src = d := by
  apply tryCheckedDataflow_fallback
  cases ck : checkedCandidate d src with
  | none => rfl
  | some pair =>
    simp only [checkedCandidate, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ck
    obtain ⟨_, _, _, hp, _, hc, _⟩ := ck
    obtain ⟨probe, seed, rfl, _⟩ := lowerCheckedSeqSound hc
    exact (unsupported probe seed hp).elim

/-- A miss or an unsupported first hit preserves this position even if other
declarations rewrite. Later duplicate keys cannot override a refusal. -/
theorem wireCheckedDataflowModule_preserve_position (d d' : Decl)
    (pos : (d, d') ∈ m.decls.zip (wireCheckedDataflowModule m cs).1.decls)
    (unsupported : ∀ src, cs.find? (fun c => c.1 == d.name) = some (d.name, src) →
      ∀ probe seed, extractNormalized src 0 ≠ some (.fusedMapReduce probe seed .square .u64Add)) :
    d' = d := by
  rcases (wireCheckedDataflowModule_decl_sound m cs).2 d d' pos with same |
    ⟨src, hit, eq, _⟩
  · exact same
  exact eq.trans (tryCheckedDataflow_unsupported d src (unsupported src hit))

theorem wireCheckedDataflowModule_untargeted (d d' : Decl)
    (pos : (d, d') ∈ m.decls.zip (wireCheckedDataflowModule m cs).1.decls)
    (miss : ∀ src, (d.name, src) ∉ cs) : d' = d := by
  apply wireCheckedDataflowModule_preserve_position m cs d d' pos
  intro src hit
  exact (miss src (List.mem_of_find?_eq_some hit)).elim

/-- Unsupported hits count as fallbacks; misses incur neither charge. -/
theorem wireCheckedDataflowModule_unsupported
    (unsupported : ∀ d ∈ m.decls, ∀ src, cs.find? (fun c => c.1 == d.name) = some (d.name, src) →
      ∀ probe seed, extractNormalized src 0 ≠ some (.fusedMapReduce probe seed .square .u64Add)) :
    wireCheckedDataflowModule m cs = (m, ⟨0, m.decls.countP (fun d =>
      (cs.find? (fun c => c.1 == d.name)).isSome)⟩) := by
  obtain ⟨same, zero⟩ := wireCheckedDataflowModule_fallback_preserves m cs
    (fun d hd src hit => tryCheckedDataflow_unsupported d src (unsupported d hd src hit))
  have total : (wireCheckedDataflowModule m cs).2.rewritten +
      (wireCheckedDataflowModule m cs).2.fallback = _ :=
    (wireCheckedDataflowModule_stats_bound m cs).2.2
  refine Prod.ext same ?_
  cases h : (wireCheckedDataflowModule m cs).2
  simp_all

open Admission in
/-- Pin changes refuse independently of verifier behavior. For emitted bodies
the pre-dispatch claim is about their measured fingerprint, not injectivity. -/
theorem admitCandidate_mutation_refused {P : LiveContext → Candidate → Prop}
    (verify : Verifier P) (ctx : LiveContext) (c : Candidate)
    (changed : c.manifest.plan ≠ ctx.expected.plan ∨ c.manifest.deps ≠ ctx.expected.deps ∨
      c.manifest.ranges ≠ ctx.expected.ranges ∨ c.manifest.seed ≠ ctx.expected.seed ∨
      c.manifest.bodyHash ≠ ctx.expected.bodyHash ∨ c.manifest.linkedHash ≠ ctx.expected.linkedHash ∨
      digest ctx.hashFn "body" c.artifact.body ≠ ctx.expected.bodyHash ∨
      c.artifact.linked.map (digest ctx.hashFn "linked") ≠ ctx.expected.linkedHash ∨
      c.artifact.postWrite ≠ c.artifact.linked) :
    ∃ reason, admitCandidate P verify ctx c = .error reason := by
  cases admitCandidate P verify ctx c with
  | error r => exact ⟨r, rfl⟩
  | ok w =>
    obtain ⟨body, linked, post, _⟩ := w.corresponds
    rw [w.binding.2.1] at body linked
    simp [w.binding.1, body, linked, post] at changed

open Admission in
/-- Dispatch compares exact bytes, even if a changed image has the same digest. -/
theorem dispatchChecked_changed_bytes {P : LiveContext → Candidate → Prop}
    {ctx : LiveContext} {c : Candidate} (w : AcceptedWitness P ctx c)
    (bytes : ByteArray) (input : Input) (stock : Input → Output)
    (changed : bytes ≠ c.artifact.executable) :
    dispatchReject? w bytes input = some .artifactDigestMismatchAtDispatch ∧
      dispatchChecked w bytes input stock = (stock input, ⟨1, 0⟩) := by
  have reject : dispatchReject? w bytes input = some .artifactDigestMismatchAtDispatch := by
    simp [dispatchReject?, changed]
  exact ⟨reject, by unfold dispatchChecked; rw [reject]; rfl⟩

end LeanNative.Dataflow
