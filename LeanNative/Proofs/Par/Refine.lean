import LeanNative.Proofs.Par.ParCheck
import LeanNative.Proofs.Par.Rename2
import LeanNative.Proofs.Passes.HeapRenameObs
/-! # P1: the module with threads refines the module without

From every run of the module before `installPar`, with ordinary external functions `E`, follows a run
of the installed module with `E` and the thread operations, up to a renaming of addresses. This is for sums;
for folds `par_call` and `seqDecl_call` give the same value of the parent and of the sequential form. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (lower lower_ok K Exp word)
open LeanNative.Proofs.Passes.HeapRename

abbrev Oracle := String → List LeanNative.Semantics.Val → Heap → (LeanNative.Semantics.Val → Heap → Prop) → Prop

/-! ## `nextAddr` never goes down -/

theorem dec_next : ∀ (fuel : Nat),
    (∀ (h : Heap) v n h', heapRcDecAux fuel h v n = some h' → h'.nextAddr = h.nextAddr) ∧
    (∀ (vs : List LeanNative.Semantics.Val) (h h' : Heap), heapRcDecList fuel h vs = some h' → h'.nextAddr = h.nextAddr) := by
  intro fuel
  induction fuel with
  | zero =>
    have one : ∀ (h : Heap) v n h', heapRcDecAux 0 h v n = some h' → h'.nextAddr = h.nextAddr := by
      intro h v n h' e
      cases n with
      | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; rfl
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
          obtain ⟨o, _, e⟩ := e
          split at e
          · cases e
          · split at e
            · cases e; rfl
            · cases e
        | _ => simp only [heapRcDecAux] at e; cases e; rfl
    refine ⟨one, fun vs => ?_⟩
    induction vs with
    | nil => intro h h' e; simp only [heapRcDecList] at e; cases e; rfl
    | cons v vs ih =>
      intro h h' e
      simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨h1, e1, e2⟩ := e
      rw [ih _ _ e2, one _ _ _ _ e1]
  | succ f ihf =>
    have one : ∀ (h : Heap) v n h', heapRcDecAux (f + 1) h v n = some h' → h'.nextAddr = h.nextAddr := by
      intro h v n h' e
      cases n with
      | zero => simp only [heapRcDecAux] at e; split at e <;> cases e; rfl
      | succ n =>
        cases v with
        | ptr a =>
          simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
          obtain ⟨o, _, e⟩ := e
          split at e
          · cases e
          · split at e
            · cases e; rfl
            · exact (ihf.2 _ (h.eraseCell a) _ e).trans rfl
        | _ => simp only [heapRcDecAux] at e; cases e; rfl
    refine ⟨one, fun vs => ?_⟩
    induction vs with
    | nil => intro h h' e; simp only [heapRcDecList] at e; cases e; rfl
    | cons v vs ih =>
      intro h h' e
      simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨h1, e1, e2⟩ := e
      rw [ih _ _ e2, one _ _ _ _ e1]

theorem inc_next {h : Heap} {v n h'} (e : heapRcInc h v n = some h') : h'.nextAddr = h.nextAddr := by
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; rfl
  · split at e
    · cases e; rfl
    · cases e; rfl
    · cases e; rfl
    · split at e <;> cases e; rfl

theorem alloc_next {h : Heap} {t os ss v h'} (e : heapAlloc h t os ss = some (v, h')) : h.nextAddr ≤ h'.nextAddr := by
  unfold heapAlloc at e
  split at e
  · cases e
  · cases e; exact Nat.le_succ _

theorem reuse_next {h : Heap} {s t os ss v h'} (e : heapReuse h s t os ss = some (v, h')) : h.nextAddr ≤ h'.nextAddr := by
  unfold heapReuse at e
  split at e
  · exact alloc_next e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, _, e⟩ := e
    split at e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hD, e1, e⟩ := e
      have := (dec_next _).2 _ _ _ e1
      split at e
      · cases e
      · split at e
        · cases e; exact Nat.le_of_eq this.symm
        · exact Nat.le_trans (Nat.le_of_eq this.symm) (alloc_next e)
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hD, e1, e⟩ := e
      exact Nat.le_trans (Nat.le_of_eq ((dec_next _).1 _ _ _ _ e1).symm) (alloc_next e)
  · cases e

theorem omni_next {A : Arrays} {m : Module} {env jps h c Q} (hE : OmniEval (progOf A m) env jps h c Q) :
    OmniEval (progOf A m) env jps h c (fun v h' => Q v h' ∧ h.nextAddr ≤ h'.nextAddr) := by
  induction hE with
  | ret a b q => exact .ret a b ⟨q, Nat.le_refl _⟩
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b c _ ih => exact .alloc a b c (ih.mono fun _ _ q => ⟨q.1, Nat.le_trans (alloc_next c) q.2⟩)
  | reuse a b c d _ ih => exact .reuse a b c d (ih.mono fun _ _ q => ⟨q.1, Nat.le_trans (reuse_next d) q.2⟩)
  | rcInc a b _ ih => exact .rcInc a b (ih.mono fun _ _ q => ⟨q.1, inc_next b ▸ q.2⟩)
  | rcDec a b _ ih => exact .rcDec a b (ih.mono fun _ _ q => ⟨q.1, (dec_next _).1 _ _ _ _ b ▸ q.2⟩)
  | callInternal a b c _ _ ihb ihk =>
    exact .callInternal a b c ihb fun v h' q => (ihk v h' q.1).mono fun _ _ r => ⟨r.1, Nat.le_trans q.2 r.2⟩
  | @callExtern env jps h dst ty fn args argVals k Q Qmid a b hx _ ihk =>
    refine .callExtern a b (Qmid := fun v h' => Qmid v h' ∧ h.nextAddr ≤ h'.nextAddr) ?_
      fun v h' q => (ihk v h' q.1).mono fun _ _ r => ⟨r.1, Nat.le_trans q.2 r.2⟩
    rcases hx with ⟨e, c, p, a, sc, r, e1, e2, e3, hq⟩ | ⟨e, d, hd, e1, e2, c, a, t0, r0, sc, r, f1, f2, f3, f4, f5, f6, f7, f8⟩ |
      ⟨e, a, d, e1, e2, e3, q⟩ | ⟨e, a, d, e1, e2, e3, q⟩ | ⟨e, a, i, x, e1, e2, q⟩
    · exact .inl ⟨e, c, p, a, sc, r, e1, e2, e3, fun t => ⟨hq t, Nat.le_refl _⟩⟩
    · exact .inr <| .inl ⟨e, d, hd, e1, e2, c, a, t0, r0, sc, r, f1, f2, f3, f4, f5, f6,
        fun e t h1 h2 => ⟨f7 e t h1 h2, Nat.le_refl _⟩, f8, Nat.le_succ _⟩
    · exact .inr <| .inr <| .inl ⟨e, a, d, e1, e2, e3, q, Nat.le_refl _⟩
    · exact .inr <| .inr <| .inr <| .inl ⟨e, a, d, e1, e2, e3, q, Nat.le_refl _⟩
    · exact .inr <| .inr <| .inr <| .inr ⟨e, a, i, x, e1, e2, q, Nat.le_refl _⟩
  | cases a b _ ih => exact .cases a b ih
  | jp _ ih => exact .jp ih
  | jmp a b c _ ih => exact .jmp a b c ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

/-- More external functions change no run. -/
theorem omni_more {ds : List Decl} {X Y : Oracle} (hXY : ∀ fn args h Q, X fn args h Q → Y fn args h Q)
    {env jps h c Q} (hE : OmniEval { decls := ds, extCall := X } env jps h c Q) :
    OmniEval { decls := ds, extCall := Y } env jps h c Q := by
  induction hE with
  | ret a b q => exact .ret a b q
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b c _ ih => exact .alloc a b c ih
  | reuse a b c d _ ih => exact .reuse a b c d ih
  | rcInc a b _ ih => exact .rcInc a b ih
  | rcDec a b _ ih => exact .rcDec a b ih
  | callInternal a b c _ _ ihb ihk => exact .callInternal a b c ihb ihk
  | callExtern a b hx _ ihk => exact .callExtern a b (hXY _ _ _ _ hx) ihk
  | cases a b _ ih => exact .cases a b ih
  | jp _ ih => exact .jp ih
  | jmp a b c _ ih => exact .jmp a b c ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

/-! ## Three steps -/

/-- `f` as an external function that leaves the heap alone. -/
def pureCall (E : Oracle) (f : String) (F : UInt64 → UInt64) : Oracle := fun fn args h Q =>
  (fn ≠ f ∧ E fn args h Q) ∨ (fn = f ∧ ∃ n, args = [word n] ∧ Q (word (F n)) h)

/-- `f` as an external function that needs a calm heap and may reorder cells and use up addresses. -/
def calmCall (E : Oracle) (f : String) (F : UInt64 → UInt64) : Oracle := fun fn args h Q =>
  (fn ≠ f ∧ E fn args h Q) ∨ (fn = f ∧ ∃ n, args = [word n] ∧ Calm h ∧
    ∀ h', Calm h' → h'.cells.Perm h.cells → h.nextAddr ≤ h'.nextAddr → Q (word (F n)) h')

/-- The original `f` computes `F`: on a word it ends with `F` and the same heap, and it runs on nothing else. -/
structure Computes (d : Decl) (F : UInt64 → UInt64) : Prop where
  runs : ∀ (P : ProgEnv) h n env, bindParamList d.params [word n] [] = some env →
    OmniEval P env [] h d.body (fun v h' => v = word (F n) ∧ h' = h)
  only : ∀ (P : ProgEnv) h vs env Q, bindParamList d.params vs [] = some env →
    OmniEval P env [] h d.body Q → ∃ n, vs = [word n]

theorem find_drop {ds : List Decl} {f fn : String} (h : fn ≠ f) :
    (ds.filter (·.name != f)).find? (·.name == fn) = ds.find? (·.name == fn) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filter_cons]
    by_cases hd : d.name = fn
    · have : (d.name != f) = true := by simp [hd, h]
      rw [ite_eq_left this]; simp [hd]
    · split
      · rw [List.find?_cons_of_neg (by simpa using hd), List.find?_cons_of_neg (by simpa using hd), ih]
      · rw [ih, List.find?_cons_of_neg (by simpa using hd)]

theorem find_drop_self (ds : List Decl) (f : String) : (ds.filter (·.name != f)).find? (·.name == f) = none := by
  rw [List.find?_eq_none]; intro d hd; simpa using (List.mem_filter.mp hd).2

theorem step1 {ds : List Decl} {E : Oracle} {f d F} (hdet : ExternDet { decls := ds, extCall := E })
    (hser : ExternSerial { decls := ds, extCall := E }) (hf : ds.find? (·.name == f) = some d) (hc : Computes d F)
    {env jps h c Q} (hE : OmniEval { decls := ds, extCall := E } env jps h c Q) :
    OmniEval { decls := ds.filter (·.name != f), extCall := pureCall E f F } env jps h c Q := by
  induction hE with
  | ret a b q => exact .ret a b q
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b c _ ih => exact .alloc a b c ih
  | reuse a b c d _ ih => exact .reuse a b c d ih
  | rcInc a b _ ih => exact .rcInc a b ih
  | rcDec a b _ ih => exact .rcDec a b ih
  | @callInternal env jps h dst ty fn args argVals d' calleeEnv k Q Qmid a b c hb hk ihb ihk =>
    by_cases hn : fn = f
    · subst hn
      obtain rfl : d' = d := Option.some.inj (b.symm.trans hf)
      obtain ⟨n, rfl⟩ := hc.only _ _ _ _ _ c hb
      obtain ⟨v, h', q, rfl, rfl⟩ := OmniEval.nonempty hser (OmniEval.conj hdet hb (hc.runs _ _ _ _ c))
      exact .callExtern a (find_drop_self _ _) (.inr ⟨rfl, n, rfl, q⟩) ihk
    · exact .callInternal a ((find_drop hn).trans b) c ihb ihk
  | @callExtern env jps h dst ty fn args argVals k Q Qmid a b hx _ ihk =>
    have hn : fn ≠ f := fun e => by subst e; cases b.symm.trans hf
    exact .callExtern a ((find_drop hn).trans b) (.inl ⟨hn, hx⟩) ihk
  | cases a b _ ih => exact .cases a b ih
  | jp _ ih => exact .jp ih
  | jmp a b c _ ih => exact .jmp a b c ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

theorem calm_of_rel {n₀ ρ} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) : Calm hO := by
  have hq : recs hO = [] := by
    rw [recs, List.filter_eq_nil_iff]; intro x hx
    have := H.posO x hx
    simp only [isRec, beq_iff_eq]; omega
  have hh : held hO = [] := by rw [held, hq]; rfl
  refine ⟨⟨H.nodupO, by rw [hh]; exact .nil, by rw [hh]; nofun, fun a ha => ?_, by rw [hh]; nofun⟩, hq⟩
  obtain ⟨o, ho⟩ := mem_addrs.mp ha
  have hl : hO.lookup? a = some o := by
    unfold Heap.lookup?
    have hp := H.posO _ ho
    cases hf : hO.cells.find? (fun x => x.1 == a) with
    | none => have := List.find?_eq_none.mp hf _ ho; simp at this
    | some y =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      obtain ⟨b, o'⟩ := y
      simp only [beq_iff_eq] at h2; subst h2
      cases once H.nodupO h1 ho
      have hp' : o.rc ≠ 0 := by have : 1 ≤ o.rc := hp; omega
      simpa using hp'
  obtain ⟨b, hb⟩ := H.liveO a (by simp [Heap.isLive, hl])
  exact (H.bound b a hb).2

theorem rel_perm {n₀ ρ} {hR hO h' : Heap} (H : HeapRel n₀ ρ hR hO) (hc : Calm h')
    (hp : h'.cells.Perm hO.cells) (hn : hO.nextAddr ≤ h'.nextAddr) : HeapRel n₀ ρ hR h' := by
  have hl := lookup_perm (calm_of_rel H).inv hc.inv hp
  refine ⟨H.inj, H.fixes, H.n0R, Nat.le_trans H.n0O hn, fun a b e => ⟨(H.bound a b e).1, Nat.lt_of_lt_of_le (H.bound a b e).2 hn⟩,
    H.liveR, fun b e => H.liveO b (by simpa only [Heap.isLive, hl] using e), fun a b e => by rw [hl]; exact H.corr a b e,
    H.posR, fun c e => H.posO c (hp.mem_iff.mp e), H.nodupR, hc.inv.cellsOnce⟩

theorem step2 {n₀} {ds ds0 : List Decl} {E : Oracle} {f F} (hX : ExtRename n₀ { decls := ds, extCall := E }) :
    ExtSim n₀ { decls := ds0, extCall := pureCall E f F } { decls := ds0, extCall := calmCall E f F } := by
  intro fn args args' hR hO ρ Q hx H hv
  rcases hx with ⟨hn, hx⟩ | ⟨rfl, n, rfl, q⟩
  · exact .inl ⟨hn, hX fn args args' hR hO ρ Q hx H hv⟩
  · match args', hv with
    | [w], ⟨hw, _⟩ =>
      obtain rfl : w = word n := hw
      exact .inr ⟨rfl, n, rfl, calm_of_rel H, fun h' c p l => ⟨ρ, aext_refl ρ, _, hR, q, rfl, rel_perm H c p l⟩⟩

/-- The external functions of the installed program. -/
def withThreads (E : Oracle) (ds : List Decl) : Oracle := fun fn args h Q => E fn args h Q ∨ ext Arrays.none ds fn args h Q

theorem step3 {m' : Module} {ds : List Decl} {E : Oracle} {f d'} {e : Exp}
    (hp : ParCallOK Arrays.none (progOf Arrays.none m') f (.sum e)) (hf : m'.decls.find? (·.name == f) = some d')
    (hi : ∀ fn d, fn ≠ f → ds.find? (·.name == fn) = some d → m'.decls.find? (·.name == fn) = some d)
    (hx : ∀ fn args h Q, fn ≠ f → ds.find? (·.name == fn) = none → E fn args h Q → m'.decls.find? (·.name == fn) = none)
    {env jps h c Q}
    (hE : OmniEval { decls := ds.filter (·.name != f), extCall := calmCall E f (fun n => (seqK (.sum e)).value [n]) } env jps h c Q) :
    OmniEval { decls := m'.decls, extCall := withThreads E m'.decls } env jps h c Q := by
  induction hE with
  | ret a b q => exact .ret a b q
  | letLit _ ih => exact .letLit ih
  | letOp a b _ ih => exact .letOp a b ih
  | alloc a b c _ ih => exact .alloc a b c ih
  | reuse a b c d _ ih => exact .reuse a b c d ih
  | rcInc a b _ ih => exact .rcInc a b ih
  | rcDec a b _ ih => exact .rcDec a b ih
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid a b c _ _ ihb ihk =>
    have hn : fn ≠ f := fun e => by subst e; cases b.symm.trans (find_drop_self _ _)
    exact .callInternal a (hi fn d hn ((find_drop hn).symm.trans b)) c ihb ihk
  | @callExtern env jps h dst ty fn args argVals k' Q Qmid a b x _ ihk =>
    rcases x with ⟨hn, x⟩ | ⟨rfl, n, rfl, hc, q⟩
    · exact .callExtern a (hx fn _ _ _ hn ((find_drop hn).symm.trans b) x) (.inl x) ihk
    · -- run `f` once with an empty continuation, and take the run of its body
      have r := hp [(0, word n)] [] h 0 (word n) n [] [] 1 (.ret 1)
        (fun v h' => v = word ((seqK (.sum e)).value [n]) ∧ Calm h' ∧ h'.cells.Perm h.cells) hc (.sum e h n) (by simp [VarEnv.lookup?])
        fun h' c p => .ret (look_same _ _ _) rfl ⟨rfl, c, p⟩
      cases r with
      | callExtern _ b' _ _ => cases hf.symm.trans b'
      | @callInternal _ _ _ _ _ _ _ vs d2 env2 _ _ Qm a' b' c' hb hk =>
        have hvs : vs = [word n] := by
          simp only [List.mapM_cons, List.mapM_nil] at a'; simpa [VarEnv.lookup?] using a'.symm
        subst hvs
        refine .callInternal a b' c' (omni_more (Y := withThreads E m'.decls) (fun _ _ _ _ => .inr) (omni_next hb)) ?_
        rintro v h' ⟨qm, l⟩
        have := hk v h' qm
        cases this with
        | ret z _ q3 =>
          simp [VarEnv.lookup?, VarEnv.bind] at z; subst z
          obtain ⟨rfl, c3, p3⟩ := q3
          exact ihk _ _ (q h' c3 p3 l)
  | cases a b _ ih => exact .cases a b ih
  | jp _ ih => exact .jp ih
  | jmp a b c _ ih => exact .jmp a b c ih
  | guardTrue a _ ih => exact .guardTrue a ih
  | guardFalse a _ ih => exact .guardFalse a ih

/-! ## The whole claim -/

/-- `E` knows neither the thread operations nor the new declarations. -/
def Ordinary (E : Oracle) (f : String) : Prop :=
  ∀ fn args h Q, E fn args h Q → ¬ Reserved fn ∧ fn ≠ seqName f ∧ fn ≠ workerName f

theorem installPar_refines {m m' : Module} {f} {e : Exp} {W minN} (hi : installPar m f (.sum e) W minN = some m')
    {E : Oracle} (hE : Ordinary E f) (hdet : ExternDet { decls := m.decls, extCall := E })
    (hser : ExternSerial { decls := m.decls, extCall := E })
    {n₀} (hren : ExtRename n₀ { decls := m.decls, extCall := E })
    {d} (hd : m.decls.find? (·.name == f) = some d) (hc : Computes d (fun n => (seqK (.sum e)).value [n]))
    {envR envO jpsR jpsO hR hO c Q ρ D}
    (hrun : OmniEval { decls := m.decls, extCall := E } envR jpsR hR c Q)
    (H : HeapRel n₀ ρ hR hO) (hEnv : EnvRel ρ D envR envO) (hD : ∀ x ∈ D, c.usesVar x = false)
    (hJ : RJpsRel ρ jpsR jpsO) :
    OmniEval { decls := m'.decls, extCall := withThreads E m'.decls } envO jpsO hO c (Lift n₀ ρ Q) := by
  obtain ⟨hp, pre, post, hm, hpar, _, hm'⟩ := installPar_ok hi
  have hn0 : (seqDecl f (.sum e)).name = f := rfl
  have names : Names m' := by
    simp only [parOk, Bool.and_eq_true] at hpar; exact (namesOk_iff m').mp hpar.1.1.2
  have hds : m'.decls = pre ++ parallelParts f (.sum e) W minN ++ post := by rw [hm']
  have hfm : parDecl f (.sum e) W minN ∈ m'.decls := by rw [hds]; simp [parallelParts]
  refine step3 (hp _) (find_decl names.once hfm) ?_ ?_ (omniEval_rename2 (by rfl) (step2 hren) (step1 hdet hser hd hc hrun) H hEnv hD hJ)
  · intro fn d1 hn h1
    have hmem := List.mem_of_find?_eq_some h1
    have hname : d1.name = fn := by simpa using List.find?_some h1
    subst hname
    refine find_decl names.once ?_
    rw [hm] at hmem; rw [hds]
    simp only [List.mem_append, List.mem_cons] at hmem ⊢
    rcases hmem with h | rfl | h
    · exact .inl (.inl h)
    · exact (hn hn0).elim
    · exact .inr h
  · intro fn args h Q hn h1 hx
    obtain ⟨_, n1, n2⟩ := hE _ _ _ _ hx
    rw [List.find?_eq_none] at h1 ⊢
    intro d1 hd1
    rw [hds] at hd1
    simp only [parallelParts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd1
    rcases hd1 with (h | rfl | rfl | rfl) | h
    · exact h1 d1 (by rw [hm]; simp [h])
    · simpa [lower] using n1.symm
    · simpa [loopWorker] using n2.symm
    · simpa [parDecl] using hn.symm
    · exact h1 d1 (by rw [hm]; simp [h])

/-! ## The known sequential loop -/

theorem sum_ok {e : Exp} (he : ownE e = true) : (Plan.sum e).ok = true := by
  simp only [Plan.ok, he, Bool.true_and]; rfl

theorem seq_computes {f : String} {e : Exp} (he : ownE e = true) :
    Computes (lower f (seqK (.sum e))) (fun n => (seqK (.sum e)).value [n]) := by
  have wfs : (seqK (.sum e)).wf = true := seqK_wf (sum_ok he)
  constructor
  · intro P h n env hb
    cases (show some (VarEnv.bind [] 0 (word n)) = some env from hb)
    have hi := Input.sum (A := Arrays.none) e n
    refine LeanNative.Replace.body_ok (vs := [.u64 n]) wfs (LeanNative.Replace.reads_scalar (by simp [seqK, Plan.extra]))
      (seqK_runs (sum_ok he) hi).2 (hi.args.holds (Nat.le_refl _) fun q x hq => ?_)
    match q, hq with
    | 0, hq => cases hq; rfl
  · intro P h vs env Q hb hr
    match vs, hb with
    | [v], hb =>
      cases (show some (VarEnv.bind [] 0 v) = some env from hb)
      -- the first thing the loop does with its argument is a comparison of two `i64` words
      have key : ∀ (E : VarEnv) (i : VarId) b, E.lookup? 0 = some v → evalGuard (.wordUlt .i64 i 0) E h = some b → ∃ n, v = word n := by
        intro E i b h0 hg
        simp only [evalGuard, h0, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
        obtain ⟨x, _, w, hw, hg⟩ := hg
        cases hw
        split at hg
        · split at hg
          · next hs => simp at hs; obtain ⟨_, rfl⟩ := hs; exact ⟨UInt64.ofBitVec _, rfl⟩
          · cases hg
        · cases hg
      simp only [lower, K.body, seqK, Exp.code, LeanNative.Replace.loopParams, List.length_cons] at hr
      cases hr with | letLit hr =>
      cases hr with | letLit hr =>
      cases hr with | jp hr =>
      cases hr with | jmp _ hf hb2 hr =>
      simp at hf
      obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hf
      have hl : ∀ {vals E}, bindParamList (LeanNative.Replace.loopParams 3) vals
          (((VarEnv.bind [] 0 v).bind 1 (evalLit (.word .i64 (BitVec.ofNat 64 0)))).bind 2 (evalLit (.word .i64 0#64))) = some E →
          E.lookup? 0 = some v := by
        intro vals E hE
        match vals, hE with
        | [a, b], hE =>
          simp only [LeanNative.Replace.loopParams, bindParamList, Option.some.injEq] at hE
          subst hE; simp [VarEnv.lookup?, VarEnv.bind]
      have h0 := hl hb2
      cases hr with
      | guardTrue hg _ => obtain ⟨n, rfl⟩ := key _ _ _ h0 hg; exact ⟨n, rfl⟩
      | guardFalse hg _ => obtain ⟨n, rfl⟩ := key _ _ _ h0 hg; exact ⟨n, rfl⟩

/-- The same for a whole run from a proper heap: whatever can be observed of the original (result and
    the objects at `roots`, not addresses) also holds of the program with threads. -/
theorem installPar_observes {m m' : Module} {f} {e : Exp} {W minN} (hi : installPar m f (.sum e) W minN = some m')
    {E : Oracle} (hE : Ordinary E f) (hdet : ExternDet { decls := m.decls, extCall := E })
    (hser : ExternSerial { decls := m.decls, extCall := E })
    {env h c Q roots} (hren : ExtRename h.nextAddr { decls := m.decls, extCall := E })
    (hw : HeapWF h) (he : ∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr)
    (hr : ∀ r ∈ roots, r < h.nextAddr) (hQ : ObsClosed roots Q)
    (hrun : OmniEval { decls := m.decls, extCall := E } env [] h c Q) :
    OmniEval { decls := m'.decls, extCall := withThreads E m'.decls } env [] h c Q := by
  obtain ⟨_, pre, post, hm, hpar, _, hm'⟩ := installPar_ok hi
  simp only [parOk, Bool.and_eq_true] at hpar
  have hown : ownE e = true := by have := hpar.1.1.1.1.1.1.1; simp only [Plan.ok, Bool.and_eq_true] at this; exact this.1
  have hd : m.decls.find? (·.name == f) = some (lower f (seqK (.sum e))) := by
    have hu := ((namesOk_iff m').mp hpar.1.1.2).once
    rw [hm'] at hu
    simp only [parallelParts, List.map_append, List.nodup_append] at hu
    have hpre : pre.find? (·.name == f) = none := by
      rw [List.find?_eq_none]; intro x hx hf
      exact hu.1.2.2 x.name (List.mem_map_of_mem hx) f (by simp [parDecl]) (by simpa using hf)
    rw [hm, List.find?_append, hpre]; simp [lower, seqDecl]
  exact (installPar_refines hi hE hdet hser hren hd (seq_computes hown) hrun (heapRel_init hw)
    (envRel_init he) nofun (by simp [RJpsRel])).mono fun _ _ q => lift_obsClosed hQ hr q

end ThreadRules
