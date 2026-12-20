import LeanNative.Proofs.Passes.ModRefines

namespace LeanNative.Proofs.Passes.CopyForwardProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.CopyForward LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/- A future binder has exactly itself as preimage. This permits shadowing of
   unrelated variables without assuming SSA, even in captured join bodies. -/
def Safe (σ : Rename) (xs : List VarId) := ∀ y ∈ xs, ∀ x, σ x = y ↔ x = y
def Agree (σ : Rename) (e o : VarEnv) := ∀ x, o.lookup? (σ x) = e.lookup? x

variable {σ : Rename} {e o : VarEnv} {x : VarId} {xs ys : List VarId}

private theorem safeCons : Safe σ (x :: xs) ↔ (∀ z, σ z = x ↔ z = x) ∧ Safe σ xs := by
  simp [Safe]

private theorem safeAppend : Safe σ (xs ++ ys) ↔ Safe σ xs ∧ Safe σ ys := by
  simp [Safe, or_imp, forall_and]

private theorem Agree.bind (a : Agree σ e o) (hx : ∀ z, σ z = x ↔ z = x) (v : Val) :
    Agree σ (e.bind x v) (o.bind x v) := by
  intro z
  simp only [lookup_bind, hx, a z]

private theorem foldBind (vs : List Val) (a : Agree σ e o) (h : Safe σ xs) :
    Agree σ ((xs.zip vs).foldl (fun r p => r.bind p.1 p.2) e)
      ((xs.zip vs).foldl (fun r p => r.bind p.1 p.2) o) := by
  induction xs generalizing vs e o with
  | nil => exact a
  | cons x xs ih =>
    cases vs with
    | nil => exact a
    | cons v vs => exact ih vs (a.bind (safeCons.mp h).1 v) (safeCons.mp h).2

private theorem bindPs {ps : List Param} {vs : List Val} {e' : VarEnv}
    (a : Agree σ e o) (h : Safe σ (ps.map Param.id)) (hb : bindParamList ps vs e = some e') :
    ∃ o', bindParamList ps vs o = some o' ∧ Agree σ e' o' := by
  induction ps generalizing vs e o with
  | nil => cases vs <;> cases hb; exact ⟨_, rfl, a⟩
  | cons p ps ih =>
    cases vs with
    | nil => cases hb
    | cons v vs =>
      simp only [List.map_cons, safeCons] at h
      exact ih (vs := vs) (a.bind h.1 v) h.2 hb

private theorem branchSim {v : Val} {h : Heap} {as : List (Alt Code)} {df : Option Code}
    {e' : VarEnv} {b : Code} (ts : Types) (a : Agree σ e o)
    (hs : Safe σ (altBinders as)) (hd : Safe σ (optBinders df))
    (hm : matchCases v h e as df = some (e', b)) :
    ∃ o' ts', matchCases v h o (forwardAlts ts σ as) (forwardOpt ts σ df) =
      some (o', forward ts' σ b) ∧ Agree σ e' o' ∧ Safe σ (binders b) := by
  induction as with
  | nil => cases df <;> cases hm; exact ⟨_, ts, rfl, a, hd⟩
  | cons alt as ih =>
    cases alt with
    | litAlt l body =>
      simp only [altBinders, safeAppend] at hs
      simp only [forwardAlts, matchCases] at hm ⊢
      split at hm
      · rename_i hit
        rw [ite_eq_left hit]
        cases hm
        exact ⟨_, ts, rfl, a, hs.1⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hs.2 hm
    | ctorAlt t os ss body =>
      simp only [altBinders, safeAppend] at hs
      obtain ⟨⟨⟨ho, hsc⟩, hb⟩, hr⟩ := hs
      cases v <;> simp only [forwardAlts, matchCases] at hm ⊢
      all_goals
        repeat' first | split at hm | contradiction
      all_goals simp_all only [↓reduceIte, reduceCtorEq, Option.some.injEq, Prod.mk.injEq]
      all_goals first | exact ih hr hm | skip
      all_goals obtain ⟨rfl, rfl⟩ := hm
      all_goals refine ⟨_, fields ts os ss, ⟨rfl, rfl⟩, ?_, trivial⟩
      all_goals first | exact a | exact foldBind _ (foldBind _ a ho) hsc

/- As in OmniEvalRename, relate each closure to its own captured stack.
   Here the heap is identical and the renaming belongs to the definition site. -/
mutual
def Entry : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' o ks b' =>
    i = i' ∧ ps = ps' ∧ Stack js ks ∧ ∃ σ ts, Agree σ e o ∧ Safe σ (ps.map Param.id) ∧
      Safe σ (binders b) ∧ b' = forward ts σ b
def Stack : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry r s ∧ Stack rs ss
  | _, _ => False
end

private theorem sameId {r s : JPEntry} (a : Entry r s) : r.id = s.id := by
  cases r; cases s; exact a.1

private theorem filterStack (i : JoinPointId) : ∀ {js ks : JPEnv}, Stack js ks →
    Stack (js.filter (·.id != i)) (ks.filter (·.id != i))
  | [], [], _ => trivial
  | r :: rs, s :: ss, a => by
    simp only [List.filter_cons, sameId (show Entry r s from a.1)]
    split
    · exact ⟨a.1, filterStack i a.2⟩
    · exact filterStack i a.2
  | [], _ :: _, a | _ :: _, [], a => a.elim

private theorem findStack (i : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack js ks →
    js.find? (·.id == i) = some r → ∃ s, ks.find? (·.id == i) = some s ∧ Entry r s
  | [], _, _, _, h => by cases h
  | r :: rs, s :: ss, _, a, h => by
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId (show Entry r s from a.1)]
    split at h
    · cases h; exact ⟨_, rfl, a.1⟩
    · exact findStack i a.2 h
  | _ :: _, [], _, a, _ => a.elim

private theorem guardEq (a : Agree σ e o) (c : GuardCond) (h : Heap) :
    evalGuard (c.renameVars σ) o h = evalGuard c e h := by
  induction c <;> simp_all only [GuardCond.renameVars, evalGuard, Agree]

private theorem argsEq (a : Agree σ e o) (xs : List VarId) :
    (xs.map σ).mapM o.lookup? = xs.mapM e.lookup? := by
  induction xs <;> simp_all only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Agree]

private theorem removed {d s : VarId} {ts : Types} {t : LNIRType} {k : Code} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val} {h : Heap}
    (a : Agree σ e o) (hs : Safe σ (binders k)) (hc : candidate ts d t k op args = some s)
    (ha : args.mapM e.lookup? = some vs) (hv : evalPrimOp op vs h = some v) :
    let τ := fun x => if x = d then σ s else σ x
    Agree τ (e.bind d v) o ∧ Safe τ (binders k) := by
  unfold candidate at hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  rename_i src ok
  cases hc
  obtain ⟨w, ws, hw, hws, rfl⟩ := mapM_cons_some ha
  cases hws
  simp only [evalPrimOp] at hv
  repeat' first | split at hv | contradiction
  cases hv
  have hwv : w = v := (List.cons.inj (show w :: [].reverse = [v] by assumption)).1
  subst w
  simp [bindsVar] at ok
  constructor
  · intro x
    by_cases hx : x = d <;> simp [hx, lookup_bind, a _, hw]
  · intro y hy x
    dsimp only
    split
    · subst x; simp [hs y hy, show s ≠ y from fun h => ok.2.2 (h.symm ▸ hy),
        show d ≠ y from fun h => ok.2.1 (h.symm ▸ hy)]
    · exact hs y hy x

private theorem findDecl (m : Module) (fn : String) :
    (runModule m).decls.find? (·.name == fn) = (m.decls.find? (·.name == fn)).map runDecl := by
  unfold runModule
  rw [List.find?_map]; rfl

theorem forward_sim {ext : ExtOracle} {m : Module} {js : JPEnv} {h : Heap} {c : Code}
    {Q : Val → Heap → Prop} (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ ts σ o ks, Agree σ e o → Stack js ks → Safe σ (binders c) →
      OmniEval (progOf ext (runModule m)) o ks h (forward ts σ c) Q := by
  induction he <;> intro ts σ o ks a j hs <;>
    simp only [binders, safeCons, safeAppend] at hs <;> rw [forward]
  case ret hx hw hq => exact .ret ((a _).trans hx) hw hq
  case letLit ih => exact .letLit (ih _ _ _ _ (a.bind hs.1 _) j hs.2)
  case letOp ha hv _ ih =>
    split
    · rename_i s hc
      obtain ⟨a', hs'⟩ := removed a hs.2 hc ha hv
      exact ih _ _ _ _ a' j hs'
    · exact .letOp ((argsEq a _).trans ha) hv (ih _ _ _ _ (a.bind hs.1 _) j hs.2)
  case alloc ha hsc hh _ ih =>
    refine .alloc ((argsEq a _).trans ha) ?_ hh (ih _ _ _ _ (a.bind hs.1 _) j hs.2)
    simpa only [List.mapM_map, Function.comp_def, a _] using hsc
  case reuse hx ha hsc hh _ ih =>
    refine .reuse ((a _).trans hx) ((argsEq a _).trans ha) ?_ hh (ih _ _ _ _ (a.bind hs.1 _) j hs.2)
    simpa only [List.mapM_map, Function.comp_def, a _] using hsc
  case rcInc hx hh _ ih => exact .rcInc ((a _).trans hx) hh (ih _ _ _ _ a j hs)
  case rcDec hx hh _ ih => exact .rcDec ((a _).trans hx) hh (ih _ _ _ _ a j hs)
  case callInternal ha hd hp _ _ ib ik =>
    refine .callInternal (d := runDecl _) ((argsEq a _).trans ha) ((findDecl m _).trans
      (congrArg (Option.map runDecl) hd)) hp (ib _ id _ [] (fun _ => rfl) trivial (fun _ _ _ => Iff.rfl)) ?_
    exact fun v h q => ik v h q _ _ _ _ (a.bind hs.1 _) j hs.2
  case callExtern ha hd hx _ ik =>
    refine .callExtern ((argsEq a _).trans ha) ((findDecl m _).trans
      (congrArg (Option.map runDecl) hd)) hx ?_
    exact fun v h q => ik v h q _ _ _ _ (a.bind hs.1 _) j hs.2
  case cases hx hm _ ih =>
    obtain ⟨_, _, hm', a', hs'⟩ := branchSim ts a hs.1 hs.2 hm
    exact .cases ((a _).trans hx) hm' (ih _ _ _ _ a' j hs')
  case jp ih =>
    refine .jp (ih _ _ _ _ a ?_ hs.2)
    exact ⟨⟨rfl, rfl, j, σ, _, a, hs.1.1, hs.1.2, rfl⟩, filterStack _ j⟩
  case jmp ha hj hp _ ih =>
    obtain ⟨⟨i, ps, cap, cj, body⟩, hf, hr⟩ := findStack _ j hj
    have entry := hr
    simp only [Entry] at hr
    obtain ⟨rfl, rfl, jc, τ, us, ac, sp, sb, rfl⟩ := hr
    obtain ⟨_, hp', a'⟩ := bindPs ac sp hp
    exact .jmp ((argsEq a _).trans ha) hf hp' (ih us τ _ _ a' ⟨entry, filterStack _ jc⟩ sb)
  case guardTrue hg _ ih => exact .guardTrue ((guardEq a _ _).trans hg) (ih _ _ _ _ a j hs.1)
  case guardFalse hg _ ih => exact .guardFalse ((guardEq a _ _).trans hg) (ih _ _ _ _ a j hs.2)

theorem copyForward_passSound (ext : ExtOracle) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  intro fn d hd
  refine ⟨runDecl d, by rw [findDecl, hd]; rfl, rfl, ?_⟩
  intro roots env h Q _ _ he
  exact forward_sim he _ id _ [] (fun _ => rfl) trivial (fun _ _ _ => Iff.rfl)

theorem forward_chain : forward [(0, .obj)] id
    (.letOp 1 .obj .copy [0] (.letOp 2 .obj .copy [1] (.ret 2))) = .ret 0 := rfl

theorem reject_rebound : forward [(0, .obj)] id
    (.letOp 1 .obj .copy [0] (.alloc 0 0 [] [] (.ret 1))) =
    .letOp 1 .obj .copy [0] (.alloc 0 0 [] [] (.ret 1)) := rfl

theorem reject_type_mismatch : forward [(0, .scalar .i64)] id
    (.letOp 1 .obj .copy [0] (.ret 1)) = .letOp 1 .obj .copy [0] (.ret 1) := rfl

/-- `f x0 := let x1 := copy x0; let x0 := 2; ret x1` -/
def reboundDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .scalar .i64 }], retTy := .scalar .i64,
    body := .letOp 1 (.scalar .i64) .copy [0] (.letLit 0 (.scalar .i64) (.word .i64 2#64) (.ret 1)) }
/-- What a pass without the `bindsVar k s` guard would emit. -/
def reboundMutant : Decl :=
  { reboundDecl with body := .letLit 0 (.scalar .i64) (.word .i64 2#64) (.ret 0) }
def refM : Module := { moduleName := "M", decls := [reboundDecl] }
def mutM : Module := { moduleName := "M", decls := [reboundMutant] }

theorem forward_rebound_mutant_not_modRefines :
    ¬ ModRefines (fun _ _ _ _ => False) (fun _ _ _ _ _ => True) refM mutM := by
  intro hR
  obtain ⟨d', hd', -, hr⟩ := hR "f" reboundDecl rfl
  simp only [mutM, reboundMutant, reboundDecl, List.find?, beq_self_eq_true, Option.some.injEq] at hd'
  subst hd'
  have hRef : OmniEval (progOf (fun _ _ _ _ => False) refM) [(0, .word .i64 1#64)] [] {}
      reboundDecl.body (fun v _ => v = .word .i64 1#64) :=
    .letOp (argVals := [.word .i64 1#64]) rfl rfl (.letLit (.ret rfl rfl rfl))
  have hOpt := hr [] [(0, .word .i64 1#64)] {} _ trivial (AiPccJoinProofs.obsClosed_word 1#64) hRef
  cases hOpt with
  | letLit hk =>
    cases hk with
    | ret hx _ hQ =>
      simp only [VarEnv.bind, VarEnv.lookup?, evalLit, List.filter, List.find?] at hx
      cases hx
      exact absurd hQ (by decide)

end LeanNative.Proofs.Passes.CopyForwardProofs
