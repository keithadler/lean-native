import LeanNative.Transform.JoinInit
import LeanNative.Proofs.Passes.FoldScalarInitProofs

namespace LeanNative.Proofs.Passes.JoinInitProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.FoldScalarInit LeanNative.Transform.JoinInit
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ScalarSetter
open LeanNative.Proofs.Passes.FoldScalarInitProofs (readSlot slot_cons)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem isJump_eq {d j : Nat} {k : Code} (h : isJump d j k) : k = .jmp j [d] := by
  unfold isJump at h
  split at h <;> simp_all

/-- Track the object and all still-visible sources across a setter. -/
theorem step_sim {ext : ExtOracle} {m : Module} {ds : List Decl} {ts : Facts} {d tag z x : Nat}
    {s : ScalarTy} {bound bound' : List VarId} {k rest : Code} {e cur : VarEnv}
    {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {pre post : Fields} {old : BitVec 64}
    (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (hc : step ds ts d (bytes pre) bound z s k = some (x, bound', rest))
    (hd : cur.lookup? d = some (.ptr h.nextAddr))
    (ha : ∀ a, a ∉ bound → cur.lookup? a = e.lookup? a)
    (he : OmniEval (progOf ext m) cur js (fresh h tag (pre ++ (s,old)::post)) k Q) :
    ∃ (w : BitVec 64) (next : VarEnv), readSlot e (x,s) = some (s,w) ∧ next.lookup? d = some (.ptr h.nextAddr) ∧
      (∀ a, a ∉ bound' → next.lookup? a = e.lookup? a) ∧
      OmniEval (progOf ext m) next js (fresh h tag (pre ++ (s,w)::post)) rest Q := by
  unfold step at hc
  split at hc <;> try contradiction
  rename_i i off r fn a b y k
  split at hc <;> try contradiction
  rename_i ok
  obtain ⟨rfl,rfl,hi,hr,hyi,hy,_,_,hf,hfnNone,ho,_,hal,_⟩ := ok
  cases hc
  cases he with
  | letLit he =>
    cases he with
    | callInternal _ hfn => simp [progOf, hn fn hfnNone] at hfn
    | callExtern args _ hxcall cont =>
      obtain ⟨_,_,hd',ht,rfl⟩ := mapM_cons_some args
      obtain ⟨_,_,hi',ht2,rfl⟩ := mapM_cons_some ht
      obtain ⟨v,_,hv,ht3,rfl⟩ := mapM_cons_some ht2
      cases ht3
      simp only [lookup_bind, ite_eq_right (Ne.symm hi), hd, Option.some.injEq] at hd'
      simp only [lookup_bind, ↓reduceIte, Option.some.injEq] at hi'
      rw [← hd', ← hi'] at hxcall
      obtain ⟨w,rfl,hq⟩ := law s fn h tag pre post old _ v _ hf ho (ho.symm ▸ hal) hxcall
      simp only [lookup_bind, ite_eq_right hyi, ha _ hy] at hv
      refine ⟨s.clamp w, _, ?_, ?_, ?_, cont _ _ hq⟩
      · simp [readSlot, hv, show (s == s) = true by cases s <;> rfl]
      · simp [lookup_bind, Ne.symm hr, Ne.symm hi, hd]
      · intro a ha'
        simp only [List.mem_cons, not_or] at ha'
        simp [lookup_bind, ha'.1, ha'.2.1, ha a ha'.2.2]

theorem sources_sim {ext : ExtOracle} {m : Module} {ds : List Decl} {ts : Facts} {d j tag : Nat}
    {ss vs : Slots} {k : Code} {e : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (hc : sources ds ts d j ss k = some vs)
    (he : OmniEval (progOf ext m) e js h (.alloc d tag [] ss k) Q) :
    OmniEval (progOf ext m) e js h (.alloc d tag [] vs (.jmp j [d])) Q := by
  unfold sources at hc
  split at hc
  · rename_i hj
    cases hc
    rwa [isJump_eq hj] at he
  split at hc <;> try contradiction
  rename_i z s u t
  cases he with
  | alloc ha hs hh ev =>
    cases ha
    cases hh
    obtain ⟨w,post,rfl,ht⟩ := slot_cons hs
    obtain ⟨v,tail,rfl,hend⟩ := slot_cons ht
    cases hend
    have finish (x y : VarId) (w' v' : BitVec 64) (next : VarEnv)
        (hx : readSlot e (x,s) = some (s,w')) (hy : readSlot e (y,t) = some (t,v'))
        (hd : next.lookup? d = some (.ptr h.nextAddr))
        (ev' : OmniEval (progOf ext m) next js (fresh h tag [(s,w'),(t,v')]) (.jmp j [d]) Q) :
        OmniEval (progOf ext m) e js h (.alloc d tag [] [(x,s),(y,t)] (.jmp j [d])) Q := by
      refine .alloc (objVals := []) (scPairs := [(s,w'),(t,v')]) rfl ?_ rfl ?_
      · change [(x,s),(y,t)].mapM (readSlot e) = _
        simp [List.mapM_cons, hx, hy]
      · cases ev' with
        | jmp args find bind body =>
          refine .jmp ?_ find bind body
          simpa [List.mapM_cons, hd, lookup_bind] using args
    split at hc <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    · obtain ⟨⟨x,bound,rest⟩,h₁,⟨y,bound',last⟩,h₂,hout⟩ := hc
      dsimp only at hout
      split at hout <;> try contradiction
      rename_i hj
      cases hout
      rw [isJump_eq hj] at h₂
      obtain ⟨w',cur,hx,hd,hcur,ev₁⟩ := step_sim (m := m) (e := e) (h := h) (tag := tag)
        (pre := []) (old := w) (post := [(t,v)]) law hn h₁
        (by simp [lookup_bind]) (by intro a ha; simp at ha; simp [lookup_bind,ha]) ev
      obtain ⟨v',next,hy,hd',_,ev₂⟩ := step_sim (m := m) (pre := [(s,w')]) (post := [])
        (old := v) (tag := tag) law hn (by simpa [bytes] using h₂) hd hcur ev₁
      exact finish x y w' v' next hx hy hd' ev₂
    · obtain ⟨⟨y,bound,rest⟩,h₂,⟨x,bound',last⟩,h₁,hout⟩ := hc
      dsimp only at hout
      split at hout <;> try contradiction
      rename_i hj
      cases hout
      rw [isJump_eq hj] at h₁
      obtain ⟨v',cur,hy,hd,hcur,ev₂⟩ := step_sim (m := m) (e := e) (h := h) (tag := tag)
        (pre := [(s,w)]) (old := v) (post := []) law hn (by simpa [bytes] using h₂)
        (by simp [lookup_bind]) (by intro a ha; simp at ha; simp [lookup_bind,ha]) ev
      obtain ⟨w',next,hx,hd',_,ev₁⟩ := step_sim (m := m) (pre := []) (post := [(t,v')])
        (old := w) (tag := tag) law hn h₁ hd hcur ev₂
      exact finish x y w' v' next hx hy hd' ev₁

end LeanNative.Proofs.Passes.JoinInitProofs
