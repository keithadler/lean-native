import LeanNative.Proofs.Passes.FoldScalarInitProofs
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.JoinInitProofs
import LeanNative.Transform.ScalarJoinArgs

namespace LeanNative.Proofs.Passes.ScalarJoinArgsProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform LeanNative.Transform.ScalarJoinArgs
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.ScalarSetter
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

variable {n j : Nat} {e o cap : VarEnv} {js outer : JPEnv} {h : Heap} {b k : Code}
    {p : Param} {l : Layout} {Q : Val → Heap → Prop} {prog : ProgEnv}
    {ds : List Decl} {ts : FoldScalarInit.Facts} {ext : ExtOracle} {m : Module}

def Agree (n : Nat) (e o : VarEnv) :=
  ∀ x, x ≠ n → x ≠ n+1 → o.lookup? x = e.lookup? x

theorem Agree.bind (a : Agree n e o) (d : VarId) (v : Val) :
    Agree n (e.bind d v) (o.bind d v) := by
  intro x hx hy; simp only [lookup_bind, a x hx hy]

theorem Agree.args (a : Agree n e o) {xs : List VarId} (hc : clean n xs) :
    xs.mapM o.lookup? = xs.mapM e.lookup? := by
  simp [clean] at hc
  exact UnboxSim.mapM_congr' fun x hx => a x (fun h => hc.1 (h ▸ hx)) (fun h => hc.2 (h ▸ hx))

theorem Agree.one (a : Agree n e o) {x : VarId} (hc : clean n [x]) :
    o.lookup? x = e.lookup? x := by
  simp [clean] at hc
  exact a x (Ne.symm hc.1) (Ne.symm hc.2)

/-- The nonrecursive consumer cannot observe the extra bindings or jump
back to the changed closure. Internal calls start with an empty stack. -/
theorem linear_sim (he : OmniEval prog e js h b Q) (hc : linear n b) (a : Agree n e o)
    (ks : JPEnv) : OmniEval prog o ks h b Q := by
  induction he generalizing o <;> simp only [linear, Bool.and_eq_true] at hc <;> try contradiction
  case ret hx hw hq => exact .ret ((a.one hc).trans hx) hw hq
  case letLit ih => exact .letLit (ih hc (a.bind _ _))
  case letOp ha hv _ ih => exact .letOp ((a.args hc.1).trans ha) hv (ih hc.2 (a.bind _ _))
  case rcDec hx hh _ ih => exact .rcDec ((a.one hc.1).trans hx) hh (ih hc.2 a)
  case callInternal ha hd hp hb _ _ ik =>
    exact .callInternal ((a.args hc.1).trans ha) hd hp hb fun v h q => ik v h q hc.2 (a.bind _ _)
  case callExtern ha hd hx _ ik =>
    exact .callExtern ((a.args hc.1).trans ha) hd hx fun v h q => ik v h q hc.2 (a.bind _ _)

def push (j : Nat) (ps : List Param) (cap : VarEnv) (outer : JPEnv) (body : Code) :=
  JPEntry.mk j ps cap outer body :: outer.filter (·.id != j)

def target (j n : Nat) (p : Param) (l : Layout) (cap : VarEnv) (outer : JPEnv) (b : Code) :=
  push j (l.params n) cap outer (.alloc p.id l.tag [] (l.slots n (n+1)) b)

/-- Allocation and jump commute: the scalar arguments are evaluated before
leaving the arm; the allocation reads the same values in the captured scope. -/
theorem jump_sim {x y d : VarId} (hc : linear n b)
    (he : OmniEval prog e (push j [p] cap outer b) h
      (.alloc d l.tag [] (l.slots x y) (.jmp j [d])) Q) :
    OmniEval prog e (target j n p l cap outer b) h (.jmp j [x,y]) Q := by
  cases he with
  | alloc ha hs hh ev =>
    cases ha
    cases ev with
    | jmp args hj hp body =>
      simp [push,  JPEntry.id] at hj
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hj
      simp [List.mapM_cons, lookup_bind] at args
      subst_vars
      simp [bindParamList] at hp
      subst_vars
      change (l.slots x y).mapM (FoldScalarInitProofs.readSlot e) = _ at hs
      cases hx : e.lookup? x with
      | none => simp [Layout.slots, List.mapM_cons, FoldScalarInitProofs.readSlot,hx] at hs
      | some vx =>
        cases hy : e.lookup? y with
        | none => simp [Layout.slots, List.mapM_cons, FoldScalarInitProofs.readSlot,hy] at hs
        | some vy =>
          refine .jmp (argVals := [vx,vy]) (params := l.params n) (capEnv := cap)
            (capJps := outer) (body := .alloc p.id l.tag [] (l.slots n (n+1)) b)
            (by simp [List.mapM_cons,hx,hy]) (by simp [target,push,JPEntry.id])
            (env' := (cap.bind n vx).bind (n+1) vy) rfl ?_
          refine .alloc (objVals := []) rfl ?_ hh (linear_sim body hc (Agree.bind ?_ _ _) _)
          · change (l.slots n (n+1)).mapM (FoldScalarInitProofs.readSlot _) = _
            simpa only [Layout.slots,List.mapM_cons,List.mapM_nil,FoldScalarInitProofs.readSlot,hx,hy,
              lookup_bind,Nat.ne_add_one,↓reduceIte] using hs
          · intro z hz hw; simp [lookup_bind,hz,hw]

theorem arms_sim {as bs : List (Alt Code)} {v : Val} {e' : VarEnv}
    (ha : arms ds l j ts as = some bs) (hm : matchCases v h e as none = some (e',b)) :
    ∃ b', edges ds l j ts b = some b' ∧ matchCases v h e bs none = some (e',b') := by
  induction as generalizing bs with
  | nil => cases hm
  | cons a as ih =>
    cases a with
    | ctorAlt => cases ha
    | litAlt lit body =>
      rw [arms] at ha
      cases hf : edges ds l j ts body <;> simp [hf] at ha
      cases hr : arms ds l j ts as <;> simp [hr] at ha
      subst bs
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i hit; cases hm; exact ⟨_,hf,by simp [hit]⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hr hm

theorem edge_sim {d tag : Nat} {os : List VarId} {ss : FoldScalarInit.Slots} {out : Code}
    (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (hc : linear n b) (hf : edge ds l j ts d tag os ss k = some out)
    (he : OmniEval (progOf ext m) e (push j [p] cap outer b) h (.alloc d tag os ss k) Q) :
    OmniEval (progOf ext m) e (target j n p l cap outer b) h out Q := by
  unfold edge at hf
  split at hf <;> try contradiction
  rename_i ok
  obtain ⟨rfl,rfl,_⟩ := ok
  split at hf <;> try contradiction
  rename_i x s y t hs
  split at hf <;> try contradiction
  rename_i checked
  obtain ⟨rfl,rfl,_⟩ := checked
  cases hf
  exact jump_sim hc (JoinInitProofs.sources_sim law hn hs he)

theorem edges_sim {out : Code} (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (hc : linear n b) (hf : edges ds l j ts k = some out)
    (he : OmniEval (progOf ext m) e (push j [p] cap outer b) h k Q) :
    OmniEval (progOf ext m) e (target j n p l cap outer b) h out Q := by
  generalize eq : push j [p] cap outer b = js at he
  induction he generalizing ts out <;> subst_vars
  all_goals try simp only [edges] at hf
  all_goals try contradiction
  case letLit ih =>
    obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp hf
    exact .letLit (ih hr rfl)
  case letOp ha hv _ ih =>
    split at hf <;> try contradiction
    obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp hf
    exact .letOp ha hv (ih hr rfl)
  case alloc ha hs hh ev _ => exact edge_sim law hn hc hf (.alloc ha hs hh ev)
  case cases df _ _ _ hx hm _ ih =>
    cases df <;> simp only [edges] at hf <;> try contradiction
    split at hf <;> try contradiction
    obtain ⟨_,hr,rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨_,hf',hm'⟩ := arms_sim hr hm
    exact .cases hx hm' (ih hf' rfl)

theorem factor_sim {base : Nat} {ps : List Param} (law : SetterSpec ext)
    (hn : ∀ fn : String, ds.find? (·.name == fn) = none → m.decls.find? (·.name == fn) = none)
    (he : OmniEval (progOf ext m) e js h (.jp j ps b k) Q) :
    OmniEval (progOf ext m) e js h (factor ds base ts j ps b k) Q := by
  unfold factor
  dsimp only
  split <;> try exact he
  split <;> try exact he
  rename_i checked
  split <;> try exact he
  rename_i _ hf
  cases he with
  | jp ev => exact .jp (edges_sim law hn checked.2.2.2.2.2.1 hf ev)

theorem factor_passSound (law : SetterSpec ext) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) factorModule := by
  intro m _
  refine ⟨trivial, FoldScalarInitProofs.apply_refines (ds := rules m.decls) ?_ Adm⟩
  intro d
  unfold rules
  split
  · refine ⟨fun _ _ _ _ _ _ _ _ _ _ he => he, ?_⟩
    intro ts j ps b k e js h Q he
    exact factor_sim law (fun fn hn => by rw [FoldScalarInitProofs.findApply, hn]; rfl) he
  · exact ⟨fun _ _ _ _ _ _ _ _ _ _ he => he, fun _ _ _ _ _ _ _ _ _ he => he⟩

/-- The factorization preserves the exact heap. Only the subsequent verified
unboxing needs normalization and address-insensitivity. -/
theorem scalarJoinArgs_passSound (law : SetterSpec ext)
    (hX : ∀ n₀ m, HeapRename.ExtRename n₀ (progOf ext m))
    (hN : ∀ m, ValNorm.ExtNorm (progOf ext m)) :
    PassSound ext UnboxSim.unboxAdm (fun _ => True) runModule := by
  intro m _
  exact ⟨trivial, (factor_passSound law _ m trivial).2.trans
    (UnboxSim.unbox_passSound hX hN _ trivial).2⟩

end LeanNative.Proofs.Passes.ScalarJoinArgsProofs
