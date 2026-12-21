import LeanNative.Proofs.Passes.ScalarSetter

namespace LeanNative.Proofs.Passes.FoldScalarInitProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.FoldScalarInit LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ScalarSetter
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

variable {ext : ExtOracle} {m : Module} {e : VarEnv} {js : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop}

theorem findDecl (m : Module) (fn : String) :
    (runModule m).decls.find? (·.name == fn) =
      (m.decls.find? (·.name == fn)).map (runDecl m.decls) := by
  unfold runModule applyModule
  rw [List.find?_map]; rfl

def readSlot (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) :=
  fun (x, s) => do
    match ← env.lookup? x with
    | .word s' bv => if s == s' then some (s, s.clamp bv) else none
    | _ => none

theorem slot_cons {x : VarId} {s : ScalarTy} {ss : Slots} {fs : Fields}
    (hs : ((x,s)::ss).mapM (readSlot e) = some fs) :
    ∃ w post, fs = (s,w)::post ∧ ss.mapM (readSlot e) = some post := by
  rw [List.mapM_cons] at hs
  cases ht : ss.mapM (readSlot e) with
  | none => simp [ht, Option.bind_eq_bind] at hs
  | some post =>
    cases hu : e.lookup? x with
    | none => simp [readSlot, hu] at hs
    | some v =>
      cases v <;> simp [readSlot, hu, ht] at hs
      split at hs <;> simp_all
      exact ⟨_,hs.symm⟩

/-- The allocated prefix contains the completed writes. Remaining source
    operands still resolve in the pre-allocation environment. -/
theorem collect_sim (law : SetterSpec ext) {ts : Facts} {d tag : Nat} {ss vs : Slots}
    {k body : Code} {pre fs : Fields} {bound : List VarId} {cur : VarEnv}
    (hc : collect m.decls ts d (bytes pre) bound ss k = some (vs, body))
    (hs : ss.mapM (readSlot e) = some fs)
    (hd : cur.lookup? d = some (.ptr h.nextAddr))
    (ha : ∀ x, x ∉ bound → cur.lookup? x = e.lookup? x)
    (he : OmniEval (progOf ext (runModule m)) cur js (fresh h tag (pre ++ fs)) k Q) :
    ∃ out, vs.mapM (readSlot e) = some out ∧
      OmniEval (progOf ext (runModule m)) cur js (fresh h tag (pre ++ out)) body Q := by
  induction ss generalizing vs k body pre fs bound cur with
  | nil =>
    rw [collect] at hc
    split at hc <;> cases hc
    cases hs; exact ⟨[], rfl, he⟩
  | cons p ss ih =>
    obtain ⟨z,s⟩ := p
    obtain ⟨old,post,rfl,ht⟩ := slot_cons hs
    unfold collect at hc
    split at hc <;> try contradiction
    rename_i i off r fn a b x k eq
    cases eq
    split at hc <;> try contradiction
    rename_i ok
    obtain ⟨rfl,rfl,hi,hr,hxi,hx,_,_,hf,hn,ho,_,hal,_⟩ := ok
    split at hc <;> try contradiction
    rename_i vs' body' hc'
    cases hc
    cases he with
    | letLit he =>
      cases he with
      | callInternal _ hfn =>
        simp [progOf, findDecl, hn] at hfn
      | callExtern args _ hxcall cont =>
        obtain ⟨_,_,hd',ht',rfl⟩ := mapM_cons_some args
        obtain ⟨_,_,hi',ht2,rfl⟩ := mapM_cons_some ht'
        obtain ⟨v,_,hv,ht3,rfl⟩ := mapM_cons_some ht2
        cases ht3
        simp only [lookup_bind, ite_eq_right (Ne.symm hi), hd, Option.some.injEq] at hd'
        simp only [lookup_bind, ↓reduceIte, Option.some.injEq] at hi'
        rw [← hd', ← hi'] at hxcall
        obtain ⟨w,rfl,hq⟩ := law s fn h tag pre post old _ v _ hf ho (ho.symm ▸ hal) hxcall
        simp only [lookup_bind, ite_eq_right hxi, ha x hx] at hv
        rw [← bytes_snoc pre s (s.clamp w)] at hc'
        have next := cont _ _ hq
        rw [show pre ++ (s,s.clamp w)::post = (pre ++ [(s,s.clamp w)]) ++ post by simp] at next
        obtain ⟨out,hout,ev⟩ := ih hc' ht (by simp [lookup_bind, Ne.symm hr, Ne.symm hi, hd])
          (by intro y hy; simp only [List.mem_cons, not_or] at hy
              simp [lookup_bind, hy.1, hy.2.1, ha y hy.2.2]) next
        refine ⟨(s,s.clamp w)::out, ?_, .letLit (.letLit ?_)⟩
        · rw [List.mapM_cons, hout]; simp [readSlot, hv, show (s == s) = true by cases s <;> rfl]
        · simpa only [List.append_assoc, List.singleton_append, evalLit] using ev

/-- A matching allocation and all its setters refine to one allocation, with
    exactly the same postcondition, heap and lexical stack. -/
theorem window_sim (law : SetterSpec ext) (ts : Facts) {d tag : Nat} {os : List VarId}
    {ss : Slots} {k : Code}
    (he : OmniEval (progOf ext (runModule m)) e js h (.alloc d tag os ss k) Q) :
    OmniEval (progOf ext (runModule m)) e js h (window m.decls ts d tag os ss k) Q := by
  unfold window
  split
  case isFalse => exact he
  rename_i ok
  obtain ⟨rfl,_⟩ := ok
  split
  case h_2 => exact he
  rename_i vs body hc
  cases he with
  | alloc ha hs hh ev =>
    cases ha
    cases hh
    obtain ⟨out,hout,ev'⟩ := collect_sim (pre := []) (h := h) (tag := tag) (e := e)
      (ext := ext) (m := m) law hc hs (by simp [lookup_bind])
      (by intro x hx; simp at hx; simp [lookup_bind,hx]) ev
    exact .alloc (objVals := []) rfl hout rfl ev'

theorem branchSim {v : Val} {as : List (Alt Code)} {df : Option Code}
    {e' : VarEnv} {b : Code} (ds : Rule) (ts : Facts)
    (hm : matchCases v h e as df = some (e', b)) :
    ∃ ts', matchCases v h e (foldAlts ds ts as) (foldOpt ds ts df) =
      some (e', foldCode ds ts' b) := by
  induction as with
  | nil => cases df <;> cases hm; exact ⟨ts, rfl⟩
  | cons alt as ih =>
    cases alt with
    | litAlt l body =>
      simp only [foldAlts, matchCases] at hm ⊢
      split at hm
      · rename_i hit
        rw [ite_eq_left hit]
        cases hm
        exact ⟨ts,rfl⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hm
    | ctorAlt t os ss body =>
      cases v <;> simp only [foldAlts, matchCases] at hm ⊢
      all_goals repeat' first | split at hm | contradiction
      all_goals simp_all only [↓reduceIte, reduceCtorEq, Option.some.injEq, Prod.mk.injEq]
      all_goals first | exact ih hm | skip
      all_goals obtain ⟨rfl, rfl⟩ := hm; exact ⟨_, trivial, rfl⟩

variable {ds : Decl → Rule}
mutual
def Entry (ds : Decl → Rule) : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' o ks b' =>
    i = i' ∧ ps = ps' ∧ e = o ∧ Stack ds js ks ∧ ∃ d ts, b' = foldCode (ds d) ts b
def Stack (ds : Decl → Rule) : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry ds r s ∧ Stack ds rs ss
  | _, _ => False
end

theorem sameId {r s : JPEntry} (a : Entry ds r s) : r.id = s.id := by
  cases r; cases s; exact a.1

theorem filterStack (i : JoinPointId) : ∀ {js ks : JPEnv}, Stack ds js ks →
    Stack ds (js.filter (·.id != i)) (ks.filter (·.id != i))
  | [], [], _ => trivial
  | r :: rs, s :: ss, a => by
    simp only [List.filter_cons, sameId (show Entry ds r s from a.1)]
    split
    · exact ⟨a.1, filterStack i a.2⟩
    · exact filterStack i a.2
  | [], _ :: _, a | _ :: _, [], a => a.elim

theorem findStack (i : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack ds js ks →
    js.find? (·.id == i) = some r → ∃ s, ks.find? (·.id == i) = some s ∧ Entry ds r s
  | [], _, _, _, h => by cases h
  | r :: rs, s :: ss, _, a, h => by
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId (show Entry ds r s from a.1)]
    split at h
    · cases h; exact ⟨_, rfl, a.1⟩
    · exact findStack i a.2 h
  | _ :: _, [], _, a, _ => a.elim

def RuleSound (prog : ProgEnv) (r : Rule) : Prop :=
  (∀ ts d tag os ss k e js h Q, OmniEval prog e js h (.alloc d tag os ss k) Q →
    OmniEval prog e js h (r.alloc ts d tag os ss k) Q) ∧
  (∀ ts i ps b k e js h Q, OmniEval prog e js h (.jp i ps b k) Q →
    OmniEval prog e js h (r.join ts i ps b k) Q)

theorem findApply (ds : Decl → Rule) (m : Module) (fn : String) :
    (applyModule ds m).decls.find? (·.name == fn) =
      (m.decls.find? (·.name == fn)).map (applyDecl ds) := by
  unfold applyModule
  rw [List.find?_map]; rfl

theorem fold_sim (sound : ∀ d, RuleSound (progOf ext (applyModule ds m)) (ds d)) {c : Code}
    (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ d ts ks, Stack ds js ks →
      OmniEval (progOf ext (applyModule ds m)) e ks h (foldCode (ds d) ts c) Q := by
  induction he <;> intro dcl ts ks j <;> rw [foldCode]
  case ret hx hw hq => exact .ret hx hw hq
  case letLit ih => exact .letLit (ih dcl _ _ j)
  case letOp ha hv _ ih => exact .letOp ha hv (ih dcl _ _ j)
  case alloc ha hs hh _ ih => exact (sound dcl).1 ts _ _ _ _ _ _ _ _ _ (.alloc ha hs hh (ih dcl _ _ j))
  case reuse hx ha hs hh _ ih => exact .reuse hx ha hs hh (ih dcl _ _ j)
  case rcInc hx hh _ ih => exact .rcInc hx hh (ih dcl _ _ j)
  case rcDec hx hh _ ih => exact .rcDec hx hh (ih dcl _ _ j)
  case callInternal ha hd hp _ _ ib ik =>
    refine .callInternal (d := applyDecl ds _) ha ((findApply ds m _).trans
      (congrArg (Option.map (applyDecl ds)) hd)) hp (ib _ _ [] trivial) ?_
    exact fun v h q => ik v h q dcl _ _ j
  case callExtern ha hd hx _ ik =>
    refine .callExtern ha ((findApply ds m _).trans
      (congrArg (Option.map (applyDecl ds)) hd)) hx ?_
    exact fun v h q => ik v h q dcl _ _ j
  case cases hx hm _ ih =>
    obtain ⟨_,hm'⟩ := branchSim (ds dcl) ts hm
    exact .cases hx hm' (ih dcl _ _ j)
  case jp ih => exact (sound dcl).2 ts _ _ _ _ _ _ _ _ (.jp (ih dcl _ _ ⟨⟨rfl,rfl,rfl,j,dcl,_,rfl⟩, filterStack _ j⟩))
  case jmp ha hj hp _ ih =>
    obtain ⟨⟨i, ps, cap, cj, body⟩, hf, hr⟩ := findStack _ j hj
    have entry := hr
    simp only [Entry] at hr
    obtain ⟨rfl,rfl,rfl,jc,decl,us,rfl⟩ := hr
    exact .jmp ha hf hp (ih decl us _ ⟨entry, filterStack _ jc⟩)
  case guardTrue hg _ ih => exact .guardTrue hg (ih dcl _ _ j)
  case guardFalse hg _ ih => exact .guardFalse hg (ih dcl _ _ j)

theorem apply_refines (sound : ∀ d, RuleSound (progOf ext (applyModule ds m)) (ds d))
    (Adm : DeclAdmitted) : ModRefines ext Adm m (applyModule ds m) := by
  intro fn d hd
  refine ⟨applyDecl ds d, by rw [findApply, hd]; rfl, rfl, ?_⟩
  intro roots env h Q _ _ he
  exact fold_sim sound he d _ [] trivial

theorem foldScalarInit_passSound (law : SetterSpec ext) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, apply_refines (ds := initRule m.decls) ?_ Adm⟩
  intro d
  exact ⟨fun ts _ _ _ _ _ _ _ _ _ he => window_sim (m := m) law ts he,
    fun _ _ _ _ _ _ _ _ _ he => he⟩

end LeanNative.Proofs.Passes.FoldScalarInitProofs
