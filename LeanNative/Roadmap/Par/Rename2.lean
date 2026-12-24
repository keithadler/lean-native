import LeanNative.Proofs.Passes.OmniEvalRename
/-! `omniEval_rename` between two programs with the same declarations. The proof is the one of
`omniEval_rename`; only the hypothesis on external calls names two programs. In the product it
replaces that theorem, which is the case `prog = prog'`. -/
namespace LeanNative.Proofs.Passes.HeapRename
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- Every external step of `prog` is matched by `prog'` after renaming. -/
def ExtSim (n₀ : Nat) (prog prog' : ProgEnv) : Prop :=
  ∀ (fn : String) (args args' : List Val) (hR hO : Heap) (ρ : AMap) (Q : Val → Heap → Prop),
    prog.extCall fn args hR Q → HeapRel n₀ ρ hR hO → ValsRel ρ args args' →
    prog'.extCall fn args' hO (Lift n₀ ρ Q)

theorem omniEval_rename2 {n₀ : Nat} {prog prog' : ProgEnv} (hds : prog'.decls = prog.decls) (hX : ExtSim n₀ prog prog')
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog envR jpsR hR c Q) :
    ∀ {ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv} {D : List VarId},
      HeapRel n₀ ρ hR hO → EnvRel ρ D envR envO → (∀ x ∈ D, c.usesVar x = false) →
      RJpsRel ρ jpsR jpsO → OmniEval prog' envO jpsO hO c (Lift n₀ ρ Q) := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hx : x ∉ D := fun hm => by have := hU x hm; simp [Code.usesVar] at this
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE hx hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    refine .letLit (ih H (envRel_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) ?_ hJ)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this (fun e => h2 e.symm)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
    refine .letOp hm' he' (ih H (envRel_bind dst hv hE) ?_ hJ)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hobjs hm
    have hs' := scalars_rel hE hscs hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel' H hvs ha
    refine .alloc hm' hs' ha' (OmniEval.mono (ih H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ (rjpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hslot : slot ∉ D := fun hD => by have := hU slot hD; simp [Code.usesVar] at this
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE hslot hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hobjs hm
    have hs' := scalars_rel hE hscs hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    refine .reuse hsl' hm' hs' ha' (OmniEval.mono (ih H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ (rjpsRel_mono hext hJ))
      (fun _ _ hq => lift_mono hext hq))
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
    obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
    exact .rcInc hl' hi' (ih H' hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
    obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
    exact .rcDec hl' hi' (ih H' hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    refine .callInternal hm' (hds ▸ hf) hb' (ihb H hEc (fun x hx => by simp at hx) trivial) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    refine OmniEval.mono (ihk v hR' hq H' (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
      ?_ (rjpsRel_mono hext hJ)) (fun _ _ hq => lift_mono hext hq)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    refine .callExtern hm' (hds ▸ hf) (hX fn argVals ws h hO ρ Qmid hx H hvs) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    refine OmniEval.mono (ihk v hR' hq H' (envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE))
      ?_ (rjpsRel_mono hext hJ)) (fun _ _ hq => lift_mono hext hq)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hsc : scrut ∉ D := fun hD => by
      have := hU scrut hD; unfold Code.usesVar at this; simp at this
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE hsc hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_rel H hE hsv (fun a a' => a' = a ∧ a ∈ alts)
      (fun c c' => c' = c ∧ default? = some c)
      (altsRel_of_mem (P := fun a a' => a' = a ∧ a ∈ alts) alts (fun a ha => ⟨rfl, ha⟩))
      (fun c hc => ⟨c, hc, rfl, hc⟩) hmc
    rcases hor with ⟨a, a', -, ⟨rfl, hmem⟩, rfl, rfl, hE'⟩ | ⟨⟨rfl, hd⟩, hE'⟩
    · refine .cases hl' hmc' (ih H hE' ?_ hJ)
      intro x hx
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      have := hU x h1
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff] at this
      exact usesVarAlt_body (usesVarAltList_mem this.1.2 hmem) h2
    · refine .cases hl' hmc' (ih H hE' ?_ hJ)
      intro x hx
      have := hU x hx
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff, hd] at this
      exact this.2
  | @jp env jps h id params body k Q _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    refine .jp (ih H hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2)
      ⟨⟨rfl, rfl, rfl, hJ, D, hE, fun x hx hn => ?_⟩, rjpsRel_filter id hJ⟩)
    have := hU x hx
    have hn' : params.any (·.id == x) = false := by
      simpa [List.contains_map] using hn
    simp only [Code.usesVar, hn', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at this
    exact this.1
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := rjpsRel_find id hJ hf
    simp only [RJPRel] at hrel
    obtain ⟨rfl, rfl, rfl, hJc, Dc, hEc, hUc⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    refine .jmp hm' hf' hb' (ih H hE' (fun x hx => ?_)
      ⟨⟨rfl, rfl, rfl, hJc, Dc, hEc, hUc⟩, rjpsRel_filter id hJc⟩)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    exact hUc x h1 h2
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardTrue ((evalGuard_rel H hE cond hrv).trans hg) (ih H hE (fun x hx => ?_) hJ)
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.1.2
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO D H hE hU hJ
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardFalse ((evalGuard_rel H hE cond hrv).trans hg) (ih H hE (fun x hx => ?_) hJ)
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.2

end LeanNative.Proofs.Passes.HeapRename
