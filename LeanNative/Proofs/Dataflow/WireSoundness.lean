import LeanNative.Proofs.Dataflow.CheckedSoundness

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

end LeanNative.Dataflow
