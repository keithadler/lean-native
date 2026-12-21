import LeanNative.Proofs.Passes.ScalarJoinArgsProofs
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.CopyForwardProofs
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Proofs.Passes.PerceusUniqPass
import LeanNative.Proofs.Passes.NatCountdownSpecProofs

/-!
# End-to-end refinement of the ten-stage default pipeline

`optimizeModule` runs `InlineCases`, two copy/unbox rounds with fresh initialization folding
and scalar join factoring in the first, `PerceusReuse`, `WordPeephole`
and guarded countdown specialization. The last stage requires the runtime contract and
a bound accumulator when enabled. The no-match corollary needs neither.
`ModRefines.optimizeModuleCore_refines_of_passes` needs all passes to be `PassSound` for one
common `WF`. That is false for `PerceusReuse` with `WF := True` (`perceus_not_passSound_anyOracle`).
So this file chains the stages directly, and every side condition is stated on the module that
stage actually receives:

* **`optimizeModule_refines`**: if
  1. the oracle is address-insensitive (`ExtRename`) and normalizing (`ExtNorm`),
  2. `InlineCases.runModule m` refines `m` under some admission `AdmI` (the single admitted stage,
     to be discharged by the InlineCases simulation), and
  3. the module Perceus receives, `twoRounds (InlineCases.runModule m)`, is
     `LocalUnique` (decidable, and implied by `FusionFree`), and
  4. the external oracle satisfies `ScalarSetter.SetterSpec` and `NatShimSpec`,

  then `(optimizeModule m).1` refines `m` under `pipelineAdm AdmI` and `admitted`.
* **`optimizeModule_refines_of_inlineId`**: the no-countdown theorem when InlineCases is
  the identity on `m`, requiring only the unboxing admission.
* **`optimizeModule_refines_witness`**: non-vacuity on `pipeModule`, where the whole pipeline really fuses
  `dec x; alloc` into `reuse` (`optimizeModule_pipe_fuses`).
-/

namespace LeanNative.Proofs.Passes.PipelineRefines

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec admitted natCountdownSpec_passSound)

/-- `ModRefines` is antitone in the admission: a smaller admission set gives a weaker claim. -/
theorem ModRefines.mono_adm {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefines ext A m m') : ModRefines ext A' m m' := by
  intro fn d hd
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

/-- The pipeline admission: the InlineCases admission plus `unboxAdm`. -/
def pipelineAdm (AdmI : DeclAdmitted) : DeclAdmitted := fun fn ps roots env h =>
  AdmI fn ps roots env h ∧ UnboxSim.unboxAdm fn ps roots env h

theorem unboxAdm_perceusAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : PerceusSim.perceusAdm fn ps roots env h :=
  ⟨hA.1, hA.2.1, hA.2.2.1⟩

theorem unboxAdm_wpAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : WordPeepholePass.wpAdm fn ps roots env h :=
  ⟨hA.2.2.2.1, hA.2.2.2.2⟩

def copyUnbox (m : Module) := UnboxScalarTuple.runModule (CopyForward.runModule m)
def initializers (m : Module) := ScalarJoinArgs.factorModule (FoldScalarInit.runModule m)
def firstRound (m : Module) := UnboxScalarTuple.runModule (initializers (CopyForward.runModule m))
def twoRounds (m : Module) := copyUnbox (firstRound m)

/-- Oracles without a setter contract can still use the pipeline when the
    exact input to the two initializer stages is unchanged by their composition. -/
def InitOK (ext : ExtOracle) (m : Module) : Prop :=
  ScalarSetter.SetterSpec ext ∨
    initializers (CopyForward.runModule m) = CopyForward.runModule m

theorem twoRounds_refines {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (m : Module) (hSet : InitOK ext m) :
    ModRefines ext UnboxSim.unboxAdm m (twoRounds m) := by
  have one (n : Module) : ModRefines ext UnboxSim.unboxAdm n (copyUnbox n) :=
    (CopyForwardProofs.copyForward_passSound ext _ n trivial).2.trans
      (UnboxSim.unbox_passSound hX hN _ trivial).2
  have fold : ModRefines ext UnboxSim.unboxAdm (CopyForward.runModule m)
      (initializers (CopyForward.runModule m)) := by
    rcases hSet with law | off
    · exact (FoldScalarInitProofs.foldScalarInit_passSound law _ _ trivial).2.trans
        (ScalarJoinArgsProofs.factor_passSound law _ _ trivial).2
    · rw [off]; exact ModRefines.refl _ _ _
  have first : ModRefines ext UnboxSim.unboxAdm m (firstRound m) :=
    (CopyForwardProofs.copyForward_passSound ext _ m trivial).2.trans
      (fold.trans
        (UnboxSim.unbox_passSound hX hN _ trivial).2)
  exact first.trans (one (firstRound m))

def beforeCountdown (m : Module) := WordPeephole.runModule (PerceusReuse.runModule
  (twoRounds (InlineCases.runModule m)))

/-- Identify the actual input of each stage, ignoring receipts. -/
theorem optimizeModule_fst (m : Module) :
    (optimizeModule m).1 = NatCountdownSpec.runModule (beforeCountdown m) := by
  rw [← optimizeModuleCore_eq]; rfl

private theorem before_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hLU : LocalUnique (twoRounds (InlineCases.runModule m))) :
    ModRefines ext (pipelineAdm AdmI) m (beforeCountdown m) := by
  have h1 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => hA.1) hInline
  have h2 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => hA.2)
    (twoRounds_refines hX hN (InlineCases.runModule m) (.inl hSet))
  have h3 := ModRefines.mono_adm (A' := pipelineAdm AdmI)
    (fun _ _ _ _ _ hA => unboxAdm_perceusAdm hA.2) (perceus_modRefines_of_localUnique hX _ hLU)
  have h4 := ModRefines.mono_adm (A' := pipelineAdm AdmI)
    (fun _ _ _ _ _ hA => unboxAdm_wpAdm hA.2)
    ((WordPeepholePass.wordPeephole_passSound hN
      (PerceusReuse.runModule (twoRounds (InlineCases.runModule m))) trivial).2)
  exact (h1.trans h2).trans (h3.trans h4)

/-- All ten stages refine the input under the shim laws and both entry admissions. -/
theorem optimizeModule_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hLU : LocalUnique (twoRounds (InlineCases.runModule m))) (spec : NatShimSpec ext) :
    ModRefines ext (fun f ps r e h => pipelineAdm AdmI f ps r e h ∧ admitted f ps r e h)
      m (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  exact (ModRefines.mono_adm (fun _ _ _ _ _ ha => ha.1) (before_refines hX hN hSet hInline hLU)).trans
    (ModRefines.mono_adm (fun _ _ _ _ _ ha => ha.2) (natCountdownSpec_passSound spec _ trivial).2)

theorem optimizeModule_refines_noCountdown {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hLU : LocalUnique (twoRounds (InlineCases.runModule m)))
    (off : NatCountdownSpec.enabled (beforeCountdown m) = false) :
    ModRefines ext (pipelineAdm AdmI) m (optimizeModule m).1 := by
  rw [optimizeModule_fst, NatCountdownSpec.runModule, off]
  exact before_refines hX hN hSet hInline hLU

/-- When InlineCases leaves `m` unchanged, no InlineCases admission is needed. -/
theorem optimizeModule_refines_of_inlineId {ext : ExtOracle} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hSet : ScalarSetter.SetterSpec ext)
    (hId : InlineCases.runModule m = m) (hLU : LocalUnique (twoRounds m))
    (off : NatCountdownSpec.enabled (beforeCountdown m) = false) :
    ModRefines ext UnboxSim.unboxAdm m (optimizeModule m).1 := by
  have hR := optimizeModule_refines_noCountdown (AdmI := fun _ _ _ _ _ => True) hX hN hSet
    (by rw [hId]; exact ModRefines.refl _ _ _) (by rw [hId]; exact hLU) off
  exact ModRefines.mono_adm (fun _ _ _ _ _ hA => ⟨trivial, hA⟩) hR

/-- Witness module `f () := let x1 := 7; x0 := ctor0 [] [x1]; x3 := x0.scalar[8]; dec x0;
    x2 := ctor0 [] [x3]; ret x2`. The slot is read before the `dec`, so `UnboxScalarTuple` keeps it. -/
def pipeCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
    (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.rcDec 0 1 (.alloc 2 0 [] [(3, .i64)] (.ret 2)))))

def pipeModule : Module :=
  { moduleName := "pipe", decls := [{ name := "f", params := [], retTy := .obj, body := pipeCode }] }

theorem pipeModule_inlineId : InlineCases.runModule pipeModule = pipeModule := rfl

theorem pipeModule_unbox_localUnique : LocalUnique (twoRounds pipeModule) := by
  decide

/-- The pipeline output on `pipeModule` really contains the fused `reuse`. -/
theorem optimizeModule_pipe_fuses : (optimizeModule pipeModule).1.decls.map (·.body) =
    [.letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
      (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.reuse 2 0 0 [] [(3, .i64)] (.ret 2))))] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity**: the whole pipeline refines `pipeModule`, on which Perceus fuses. -/
theorem optimizeModule_refines_witness :
    ModRefines (fun _ _ _ _ => False) UnboxSim.unboxAdm pipeModule (optimizeModule pipeModule).1 :=
  optimizeModule_refines_of_inlineId PerceusSim.perceus_extRename_false (fun _ _ _ _ _ hF _ _ => hF)
    ScalarSetter.spec_none pipeModule_inlineId pipeModule_unbox_localUnique rfl

open LeanNative.Transform.NatCountdownSpec LeanNative.Proofs.Passes.NatCountdownSpecProofs

/-- Omit the mutant countermodel's address-sensitive pointer clause for heap renaming. -/
def model' : ExtOracle
  | "lean_native_rt_is_scalar", [v], h, q => q (.word .i8 (if small v then 1 else 0)) h
  | "lean_native_rt_unbox", [.imm n], h, q => q (word n) h
  | "lean_native_rt_nat_dec_eq", [.imm n,.imm b], h, q => q (.word .i8 (if n = b then 1 else 0)) h
  | "lean_native_rt_nat_sub", [.imm n,.imm b], h, q => q (.imm (n-b)) h
  | "lean_native_rt_uint64_of_nat", [.imm n], h, q => q (word n) h
  | _, _, _, _ => False

theorem model'_spec : NatShimSpec model' := by constructor <;> intros <;> rfl

private theorem small_rel {ρ : AMap} {v w : Val} (hr : ValRel ρ v w) : small w = small v := by
  cases v <;> simp only [ValRel] at hr
  · subst hr; rfl
  · subst hr; rfl
  · obtain ⟨b, _, rfl⟩ := hr; rfl
  · subst hr; rfl

theorem model'_rename (n₀ : Nat) (m : Module) : ExtRename n₀ (progOf model' m) := by
  intro fn args args' hR hO ρ Q hc hH hV
  have keep : ∀ r, Q r hR → (∀ ρ', ValRel ρ' r r) → Lift n₀ ρ Q r hO :=
    fun r hq hv => ⟨ρ, aext_refl ρ, r, hR, hq, hv ρ, hH⟩
  simp only [progOf] at hc ⊢
  unfold model' at hc
  split at hc
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, and_true] at hV
      show Lift n₀ ρ Q (.word .i8 (if small w then 1 else 0)) hO
      rw [small_rel hV]
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; subst hV
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w1, w2], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; obtain ⟨rfl, rfl⟩ := hV
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w1, w2], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; obtain ⟨rfl, rfl⟩ := hV
      exact keep _ hc (fun _ => rfl)
  · match args', hV with
    | [w], hV =>
      simp only [ValsRel, ValRel, and_true] at hV; subst hV
      exact keep _ hc (fun _ => rfl)
  · exact absurd hc id

private theorem i8bit (c : Prop) [Decidable c] : ValNorm (.word .i8 (if c then 1 else 0)) := by
  show ScalarTy.i8.clamp (if c then 1 else 0) = (if c then 1 else 0)
  split <;> decide

theorem model'_norm (m : Module) : ExtNorm (progOf model' m) := by
  intro fn args h Q hc _ hh
  simp only [progOf] at hc ⊢
  unfold model' at hc
  split at hc
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, AiPccJoinProofs.i64_clamp _, hh⟩
  · exact ⟨hc, i8bit _, hh⟩
  · exact ⟨hc, trivial, hh⟩
  · exact ⟨hc, AiPccJoinProofs.i64_clamp _, hh⟩
  · exact absurd hc id

theorem model'_setter : ScalarSetter.SetterSpec model' := by
  intro s fn h tag pre post old off v Q hf _ _ hc
  cases s <;> cases hf <;> exact False.elim hc

/-- The pipeline premises hold together on an input that reaches the guarded loop. -/
theorem joint_firing :
    ModRefines model'
      (fun f ps r e h => pipelineAdm (fun _ _ _ _ _ => True) f ps r e h ∧ admitted f ps r e h)
      ref (optimizeModule ref).1 ∧
    (optimizeModule ref).1 = singleton (guarded (source exampleTail) inner) := by
  refine ⟨optimizeModule_refines model'_rename model'_norm model'_setter ?_ ?_ model'_spec, ?_⟩
  · have : InlineCases.runModule ref = ref := rfl
    rw [this]; exact ModRefines.refl _ _ _
  · decide
  · rw [← optimizeModuleCore_eq]; rfl

/-- A real setter, projection and drop, with no countdown or inlining. -/
def initModule : Module :=
  { moduleName := "init", decls := [{
    name := "read", params := [{ id := 0, ty := .scalar .i32 }],
    retTy := .scalar .i32, body :=
      .letLit 1 (.scalar .i32) (.word .i32 0) <|
      .alloc 2 3 [] [(1,.i32)] <|
      .letLit 3 (.scalar .i32) (.word .i32 0) <|
      .call 4 .unit "lean_native_rt_ctor_set_uint32" [2,3,0] <|
      .letOp 5 (.scalar .i32) (.projScalar 0 .i32) [2] <| .rcDec 2 1 (.ret 5) }] }

theorem init_firing :
    ModRefines ScalarSetter.model UnboxSim.unboxAdm initModule (optimizeModule initModule).1 ∧
    (optimizeModule initModule).1.decls.map (·.body) =
      [.letLit 1 (.scalar .i32) (.word .i32 0) <|
       .letLit 3 (.scalar .i32) (.word .i32 0) <| .letLit 4 .unit .unit (.ret 0)] := by
  refine ⟨optimizeModule_refines_of_inlineId ScalarSetter.model_extRename ScalarSetter.model_extNorm
    ScalarSetter.model_spec rfl ?_ rfl, ?_⟩
  · decide
  · rw [← optimizeModuleCore_eq]; rfl

/-- A literal dispatch with one direct tuple and one reverse-order initializer. -/
def joinModule : Module :=
  { moduleName := "join", decls := [{
    name := "choose", params := [{ id := 0, ty := .scalar .i8 },
      { id := 1, ty := .scalar .i64 }, { id := 2, ty := .scalar .i32 }],
    retTy := .scalar .i32, body :=
      .jp 1 [{ id := 3, ty := .obj }]
        (.letOp 4 (.scalar .i32) (.projScalar 8 .i32) [3] <| .rcDec 3 1 (.ret 4)) <|
      .cases 0 [
        .litAlt (.word .i8 0) (.alloc 5 0 [] [(1,.i64),(2,.i32)] (.jmp 1 [5])),
        .litAlt (.word .i8 1) <|
          .letLit 6 (.scalar .i64) (.word .i64 0) <|
          .letLit 7 (.scalar .i32) (.word .i32 0) <|
          .alloc 8 0 [] [(6,.i64),(7,.i32)] <|
          .letLit 9 (.scalar .i32) (.word .i32 8) <|
          .call 10 .unit "lean_native_rt_ctor_set_uint32" [8,9,2] <|
          .letLit 11 (.scalar .i32) (.word .i32 0) <|
          .call 12 .unit "lean_native_rt_ctor_set_uint64" [8,11,1] (.jmp 1 [8])] none }] }

theorem join_firing :
    ModRefines ScalarSetter.model UnboxSim.unboxAdm joinModule (optimizeModule joinModule).1 ∧
    (optimizeModule joinModule).1.decls.map (·.body) =
      [.jp 1 [{ id := 19, ty := .scalar .i64 }, { id := 20, ty := .scalar .i32 }] (.ret 20) <|
        .cases 0 [.litAlt (.word .i8 0) (.jmp 1 [1,2]),
          .litAlt (.word .i8 1) <| .letLit 6 (.scalar .i64) (.word .i64 0) <|
            .letLit 7 (.scalar .i32) (.word .i32 0) (.jmp 1 [1,2])] none] := by
  refine ⟨optimizeModule_refines_of_inlineId ScalarSetter.model_extRename ScalarSetter.model_extNorm
    ScalarSetter.model_spec rfl ?_ rfl, ?_⟩
  · decide
  · rw [← optimizeModuleCore_eq]; rfl

end LeanNative.Proofs.Passes.PipelineRefines
