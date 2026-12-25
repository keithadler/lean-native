import LeanNative.Proofs.Replace.LowerProof
import LeanNative.Proofs.Par.ManyChunks
import LeanNative.Proofs.Par.Fold.Words
/-! From a loop to its chunks: a worker that contains a loop, cuts, and the proof that the chunks joined
in order are the sequential loop, for every plan. The loops are data (`K`), their code is `lower`. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (K Exp Ty word arg)

/-! ## The words that stand for the arguments of a loop -/

/-- `ws` are the machine words for the arguments `vs`: a word itself, an array by the address of its first byte. -/
structure Args (A : Arrays) (ps : List Ty) (vs : List LeanNative.Replace.Val) (ws : List UInt64) : Prop where
  len : ws.length = ps.length
  u64 : ∀ p : Nat, ps[p]? = some .u64 → ws[p]? = some (arg vs p).word
  bytes : ∀ p : Nat, ps[p]? = some .bytes → ∃ b, ws[p]? = some b ∧
    ∀ i < (arg vs p).size, ∃ x, A.byte b i = some x ∧ x.toUInt64 = (arg vs p).get i

variable {A : Arrays} {ps : List Ty} {vs : List LeanNative.Replace.Val} {ws : List UInt64}

theorem Args.reads (h : Args A ps vs ws) {P} (hp : ReadsBytes A P) :
    LeanNative.Replace.Reads P ps vs fun p => ws.getD p 0 := by
  intro p hb
  obtain ⟨b, e, hr⟩ := h.bytes p hb
  refine ⟨hp.1, fun i hi h Q hq => ?_⟩
  obtain ⟨x, hx, ex⟩ := hr _ hi
  refine hp.2 _ _ _ ⟨b, i, x, ?_, hx, by rw [ex]; exact hq⟩
  simp [List.getD_eq_getElem?_getD, e]

theorem Args.holds (h : Args A ps vs ws) {env : VarEnv} {c : Nat} (hc : ps.length ≤ c)
    (hl : ∀ (p : Nat) x, ws[p]? = some x → env.lookup? p = some (word x)) :
    LeanNative.Replace.Holds ps vs (fun p => ws.getD p 0) false false 0 0 0 0 c env := by
  have lt : ∀ {p : Nat} {t}, ps[p]? = some t → p < c := fun h => Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 hc
  refine ⟨fun p hp => ⟨lt hp, hl p _ (h.u64 p hp)⟩, nofun, nofun, fun p hp => ⟨lt hp, ?_⟩⟩
  obtain ⟨b, e, _⟩ := h.bytes p hp
  rw [hl p _ e]; simp [List.getD_eq_getElem?_getD, e]

/-! ## A worker with a loop -/

/-- Word-only code without a load is accepted as it stands. -/
theorem workerCode_of_word {args w vars c} (h : LeanNative.Replace.wordCode true vars [] c = true) :
    workerCode args w vars c = true := by
  unfold workerCode
  split
  · simp [LeanNative.Replace.wordCode, LeanNative.Replace.wordOp] at h
  · exact h

theorem loadWords_ok {a L : Nat} {r : Code} : ∀ (c i : Nat) {vars : List (VarId × ScalarTy)}, i + c ≤ L →
    (∀ p : Nat, p < i → vars.lookup p = some .i64) →
    (∀ vars' : List (VarId × ScalarTy), (∀ p : Nat, p < i + c → vars'.lookup p = some .i64) → LeanNative.Replace.wordCode true vars' [] r = true) →
    workerCode a L vars (loadWords a c i r) = true
  | 0, i, vars, _, hv, hr => workerCode_of_word (hr vars hv)
  | c + 1, i, vars, hL, hv, hr => by
    simp only [loadWords, workerCode, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by simp, rfl⟩, by simp⟩, by omega⟩, loadWords_ok c (i + 1) (by omega) (fun p hp => ?_) fun vars' h => hr vars' fun p hp => h p (by omega)⟩
    rw [LeanNative.Replace.lookup_cons]
    split
    · rfl
    · exact hv p (by omega)

theorem loadWords_binders (a : VarId) (r : Code) : ∀ c i : Nat, LeanNative.Replace.binders (loadWords a c i r) =
    (List.range' i c ++ (LeanNative.Replace.binders r).1, (LeanNative.Replace.binders r).2)
  | 0, i => by simp [loadWords]
  | c + 1, i => by simp [loadWords, LeanNative.Replace.binders, loadWords_binders a r c (i + 1), List.range'_succ]

theorem loopWorker_ok (name : String) {k : K} (hw : k.wf = true) (hl : k.low true = true) :
    workerOk k.params.length (loopWorker name k) = true := by
  obtain ⟨m, hm⟩ := LeanNative.Replace.body_binders k
  have hc : ∀ L, k.params.length ≤ L → workerCode (k.params.length + m) L [] (loadWords (k.params.length + m) k.params.length 0 k.body) = true := by
    intro L hL
    refine loadWords_ok _ 0 (by omega) (fun p hp => by omega) fun vars' h => ?_
    have at' : ∀ {p : Nat} {t}, k.params[p]? = some t → p < k.params.length ∧ vars'.lookup p = some .i64 := fun hq => by
      have := (List.getElem?_eq_some_iff.mp hq).1; exact ⟨this, h _ (by omega)⟩
    exact LeanNative.Replace.body_typed hw hl ⟨fun p => at', nofun, nofun, fun p => at'⟩
  have r1 : List.range' 0 k.params.length ++ List.range' k.params.length m = List.range' 0 (k.params.length + m) := by
    rw [← List.range'_append_1, Nat.zero_add]
  simp only [loopWorker, workerOk, loadWords_binders, hm, List.length_range', r1, hc _ (Nat.le_refl _)]
  simp only [List.nodup_cons, List.mem_range'_1, Bool.and_true, Bool.not_false, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨rfl, rfl⟩, by omega, List.nodup_range'⟩, by simp⟩

theorem lookup_words : ∀ (l : List UInt64) (i : Nat) (x : UInt64), l[i]? = some x →
    lookupScalarAtByte? (8 * i) .i64 (l.map fun x => (ScalarTy.i64, x.toBitVec)) = some x.toBitVec
  | [], _, _, h => by simp at h
  | y :: l, 0, x, h => by simp at h; subst h; simp [lookupScalarAtByte?, LeanNative.Replace.clamp_i64]
  | y :: l, i + 1, x, h => by
    have ih := lookup_words l i x (by simpa using h)
    rw [List.map_cons, show 8 * (i + 1) = (8 * i + 7) + 1 by omega]
    simp only [lookupScalarAtByte?, ScalarTy.byteSize]
    refine Eq.trans (ite_eq_right (show ¬ 8 * i + 7 + 1 < 8 by omega)) ?_
    rw [show 8 * i + 7 + 1 - 8 = 8 * i by omega]; exact ih

/-- The loads give the words of the argument object. -/
theorem loadWords_run {P : ProgEnv} {ws : List UInt64} {a : Nat} {b : Addr} {h : Heap} {o : HeapObj} {jps r Q} (hh : h.lookup? b = some o)
    (ho : o.scalars = ws.map fun x => (ScalarTy.i64, x.toBitVec)) (h0 : o.objs = []) (ha : ws.length ≤ a) :
    ∀ (c i : Nat) {env : VarEnv}, i + c = ws.length → env.lookup? a = some (.ptr b) →
      (∀ (p : Nat) x, p < i → ws[p]? = some x → env.lookup? p = some (word x)) →
      (∀ env' : VarEnv, (∀ (p : Nat) x, ws[p]? = some x → env'.lookup? p = some (word x)) → OmniEval P env' jps h r Q) →
      OmniEval P env jps h (loadWords a c i r) Q
  | 0, i, env, hi, _, hv, hr => hr env fun p x hx => hv p x (by have := (List.getElem?_eq_some_iff.mp hx).1; omega) hx
  | c + 1, i, env, hi, he, hv, hr => by
    have hx : ws[i]? = some ws[i] := List.getElem?_eq_getElem (by omega)
    refine .letOp (argVals := [.ptr b]) (v := word (ws[i]'(by omega))) (by simp [he]) ?_ ?_
    · simp [evalPrimOp, hh, ho, h0, lookup_words ws i _ hx, word]
    · refine loadWords_run hh ho h0 ha c (i + 1) (by omega) ?_ (fun p x hp hx' => ?_) hr
      · rw [LeanNative.Replace.lookup_bind, ite_eq_right (by omega)]; exact he
      · rw [LeanNative.Replace.lookup_bind]
        split
        · next e => subst e; rw [hx] at hx'; cases hx'; rfl
        · exact hv p x (by omega) hx'

theorem loopWorker_yields (name : String) {k : K} (hw : k.wf = true) (hl : k.low true = true)
    (hr : k.Runs vs) (h : Args A k.params vs ws) (a : Addr) :
    Yields A (loopWorker name k) a (argsObj (ws.map fun x => (.i64, x.toBitVec))) (k.run vs).toBitVec := by
  refine ⟨by simpa [argsObj, h.len] using loopWorker_ok name hw hl, [(_, .ptr a)], rfl, ?_⟩
  simp only [loopWorker]
  rw [← h.len]
  refine loadWords_run (b := a) (o := argsObj (ws.map fun x => (.i64, x.toBitVec))) (by simp [one, Heap.lookup?, argsObj]) rfl rfl
    (Nat.le_add_right _ _) _ 0 (Nat.zero_add _) (by simp [VarEnv.lookup?]) (fun p x hp => by omega) fun env hv => ?_
  exact (LeanNative.Replace.body_ok hw (h.reads (readEnv_ok A)) hr (h.holds (Nat.le_refl _) hv)).mono fun v t hv => hv.1

/-! ## The arguments of the replaced function -/

abbrev LVal := LeanNative.Replace.Val

/-- What `f` is called with: for a sum the number `n` of turns; for a fold a byte array of `n` bytes.
    `ex` are the arguments of the loop behind `n`, `ws` their machine words. -/
def Input (A : Arrays) (p : Plan) (n : UInt64) (ex : List LVal) (ws : List UInt64) : Prop :=
  match p with
  | .sum _ => ex = [] ∧ ws = []
  | .fold _ => ∃ (a : Addr) (d : ByteArray), A.data a = some d ∧ d.size < 2 ^ 64 ∧
      n = UInt64.ofNat d.size ∧ ex = [.bytes d] ∧ ws = [A.base a]

theorem Input.sum {A : Arrays} (e : Exp) (n : UInt64) : Input A (.sum e) n [] [] := ⟨rfl, rfl⟩

variable {p : Plan} {n : UInt64} {ex : List LVal}

theorem Input.args (h : Input A p n ex ws) : Args A (.u64 :: p.extra) (.u64 n :: ex) (n :: ws) := by
  cases p with
  | sum e => obtain ⟨rfl, rfl⟩ := h; refine ⟨rfl, fun p hp => ?_, fun p hp => ?_⟩ <;> match p, hp with | 0, hp => simp_all [arg, LeanNative.Replace.Val.word]
  | fold F =>
    obtain ⟨a, d, hd, hn, rfl, rfl, rfl⟩ := h
    refine ⟨rfl, fun p hp => ?_, fun p hp => ?_⟩
    · match p, hp with
      | 0, _ => rfl
      | 1, hp => cases hp
    · match p, hp with
      | 1, _ => exact ⟨_, rfl, fun i hi => ⟨_, A.inside _ _ _ hd hi, rfl⟩⟩

theorem Args.three (h : Args A (.u64 :: ps) (.u64 n :: vs) (n :: ws)) (w k : UInt64) :
    Args A (three ++ ps) (.u64 n :: .u64 w :: .u64 k :: vs) (n :: w :: k :: ws) := by
  have l := h.len
  refine ⟨by simpa [ThreadRules.three] using l, fun p hp => ?_, fun p hp => ?_⟩
  · match p, hp with
    | 0, _ | 1, _ | 2, _ => rfl
    | p + 3, hp => exact h.u64 (p + 1) hp
  · match p, hp with
    | p + 3, hp => exact h.bytes (p + 1) hp

theorem extra_ty (p : Plan) : ∀ t ∈ p.extra, t = .bytes := by cases p <;> simp [Plan.extra]

/-- Every array has `n` bytes. -/
theorem Input.size (h : Input A p n ex ws) : ∀ q : Nat, p.extra[q]? = some .bytes → (arg ex q).size = n.toNat := by
  cases p with
  | sum => intro q hq; simp [Plan.extra] at hq
  | fold F =>
    obtain ⟨a, d, hd, hn, rfl, rfl, rfl⟩ := h
    intro q hq
    match q, hq with
    | 0, _ => simp [arg, LeanNative.Replace.Val.size, UInt64.toNat_ofNat_of_lt' hn]

/-! ## The step of a plan, and of its chunk -/

section
variable {X : List Ty}

theorem wf_mono {ps : List Ty} {ai : Bool} : ∀ e : Exp, e.wf ps ai false = true → e.wf ps ai true = true := by
  intro e
  induction e with
  | acc => intro h; simp [Exp.wf] at h
  | bin op a b iha ihb => intro h; simp only [Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b t e iha ihb iht ihe =>
    intro h; simp only [Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨iha h.1.1.1, ihb h.1.1.2⟩, iht h.1.2⟩, ihe h.2⟩
  | read p j ih => intro h; simp only [Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  | _ => exact id

theorem own_reads : ∀ e : Exp, ownE e = true → readsAtIdx e = true := by
  unfold ownE
  intro e
  induction e with
  | bin op a b iha ihb => intro h; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b t e iha ihb iht ihe =>
    intro h; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨iha h.1.1.1, ihb h.1.1.2⟩, iht h.1.2⟩, ihe h.2⟩
  | size p => intro h; match p, h with | 0, h | p + 1, h => simp [Exp.wf] at h
  | read p j => intro h; match p, h with | 0, h | p + 1, h => simp [Exp.wf] at h
  | _ => intro _; rfl

theorem Plan.ok_step (h : p.ok = true) : p.step.wf (.u64 :: p.extra) true true = true ∧ readsAtIdx p.step = true := by
  simp only [Plan.ok, Bool.and_eq_true] at h
  cases p with
  | sum e =>
    have h : ownE e = true := h.1
    refine ⟨?_, ?_⟩
    · simp only [Plan.step, Plan.extra, Exp.wf, Bool.true_and]; exact wf_mono e h
    · simp only [Plan.step, readsAtIdx, Bool.true_and]; exact own_reads e h
  | fold F =>
    have h := h.1
    simp only [Bool.and_eq_true, K.wf] at h
    exact ⟨h.1.2.1.2, h.2⟩

/-- An index in the parameters behind the first. -/
theorem behind {q : Nat} {t : Ty} (h : (Ty.u64 :: X)[q]? = some t) (ht : t ≠ .u64) : ∃ r, q = r + 1 ∧ X[r]? = some t := by
  match q, h with
  | 0, h => simp at h; exact absurd h.symm ht
  | r + 1, h => exact ⟨r, rfl, by simpa using h⟩

theorem read_bytes {q : Nat} (hX : ∀ t ∈ X, t = .bytes) (h : ((Ty.u64 :: X)[q]? == some .arr64 || (Ty.u64 :: X)[q]? == some .bytes) = true) :
    ∃ r, q = r + 1 ∧ X[r]? = some .bytes := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · obtain ⟨r, _, hr⟩ := behind h (by simp); cases hX _ (List.mem_of_getElem? hr)
  · exact behind h (by simp)

theorem param_zero {q : Nat} (hX : ∀ t ∈ X, t = .bytes) (h : ((Ty.u64 :: X)[q]? == some .u64) = true) : q = 0 := by
  match q, h with
  | 0, _ => rfl
  | q + 1, h =>
    simp only [List.getElem?_cons_succ, beq_iff_eq] at h
    cases hX _ (List.mem_of_getElem? h)

/-- The step with the index `i` of the loop, before and after `shift`. -/
theorem step_runs (hX : ∀ t ∈ X, t = .bytes) (hs : ∀ q : Nat, X[q]? = some .bytes → (arg ex q).size = n.toNat) {i a : UInt64} :
    ∀ e : Exp, e.wf (.u64 :: X) true true = true → readsAtIdx e = true → e.low true (.u64 :: X) = true ∧ (i.toNat < n.toNat → e.Runs (.u64 :: X) (.u64 n :: ex) i a) := by
  intro e
  induction e with
  | bin op a b iha ihb =>
    intro h hr; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h hr
    have a := iha h.1 hr.1; have b := ihb h.2 hr.2
    exact ⟨by simp only [Exp.low, a.1, b.1]; rfl, fun l => ⟨a.2 l, b.2 l⟩⟩
  | ite c a b t e iha ihb iht ihe =>
    intro h hr; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h hr
    have a := iha h.1.1.1 hr.1.1.1; have b := ihb h.1.1.2 hr.1.1.2; have t := iht h.1.2 hr.1.2; have e := ihe h.2 hr.2
    exact ⟨by simp only [Exp.low, a.1, b.1, t.1, e.1]; rfl, fun l => ⟨a.2 l, b.2 l, t.2 l, e.2 l⟩⟩
  | size => intro _ h; simp [readsAtIdx] at h
  | read q j =>
    intro h hr
    cases j <;> simp only [readsAtIdx, Bool.false_eq_true] at hr
    simp only [Exp.wf, Bool.and_true] at h
    obtain ⟨r, rfl, hr⟩ := read_bytes hX h
    refine ⟨by simp [Exp.low, hr], fun hi => ⟨by simpa using hr, trivial, ?_⟩⟩
    show i.toNat < (arg ex r).size
    rw [hs r hr]; exact hi
  | _ => intro _ _; exact ⟨rfl, fun _ => trivial⟩

theorem shift_runs (hX : ∀ t ∈ X, t = .bytes) (hs : ∀ q : Nat, X[q]? = some .bytes → (arg ex q).size = n.toNat) {w k i a : UInt64} :
    ∀ e : Exp, e.wf (.u64 :: X) true true = true → readsAtIdx e = true →
      ((shift e).wf (three ++ X) true true = true ∧ (shift e).low true (three ++ X) = true) ∧
      ((k * (n / w) + i).toNat < n.toNat → (shift e).Runs (three ++ X) (.u64 n :: .u64 w :: .u64 k :: ex) i a) := by
  intro e
  induction e with
  | bin op a b iha ihb =>
    intro h hr; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h hr
    have a := iha h.1 hr.1; have b := ihb h.2 hr.2
    exact ⟨⟨by simp only [shift, Exp.wf, a.1.1, b.1.1]; rfl, by simp only [shift, Exp.low, a.1.2, b.1.2]; rfl⟩, fun l => ⟨a.2 l, b.2 l⟩⟩
  | ite c a b t e iha ihb iht ihe =>
    intro h hr; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h hr
    have a := iha h.1.1.1 hr.1.1.1; have b := ihb h.1.1.2 hr.1.1.2; have t := iht h.1.2 hr.1.2; have e := ihe h.2 hr.2
    exact ⟨⟨by simp only [shift, Exp.wf, a.1.1, b.1.1, t.1.1, e.1.1]; rfl, by simp only [shift, Exp.low, a.1.2, b.1.2, t.1.2, e.1.2]; rfl⟩,
      fun l => ⟨a.2 l, b.2 l, t.2 l, e.2 l⟩⟩
  | size => intro _ h; simp [readsAtIdx] at h
  | read q j =>
    intro h hr
    cases j <;> simp only [readsAtIdx, Bool.false_eq_true] at hr
    simp only [Exp.wf, Bool.and_true] at h
    obtain ⟨r, rfl, hr⟩ := read_bytes hX h
    have e3 : (three ++ X)[r + 1 + 2]? = some .bytes := by simpa [three] using hr
    refine ⟨⟨by simp [shift, Exp.wf, e3]; rfl, by simp [shift, Exp.low, e3]; rfl⟩, fun l => ⟨e3, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, ?_⟩⟩
    show (k * (n / w) + i).toNat < (arg ex r).size
    rw [hs r hr]; exact l
  | param q => intro h _; cases param_zero hX h; exact ⟨⟨rfl, rfl⟩, fun _ => trivial⟩
  | lit => intro h _; exact ⟨⟨h, rfl⟩, fun _ => trivial⟩
  | idx => intro _ _; exact ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩
  | acc => intro _ _; exact ⟨⟨rfl, rfl⟩, fun _ => trivial⟩

theorem shift_eval (hX : ∀ t ∈ X, t = .bytes) (n w k i z : UInt64) :
    ∀ e : Exp, e.wf (.u64 :: X) true true = true → readsAtIdx e = true →
      (shift e).eval (.u64 n :: .u64 w :: .u64 k :: ex) i z = e.eval (.u64 n :: ex) (k * (n / w) + i) z := by
  intro e
  induction e with
  | lit | idx | acc => intro _ _; rfl
  | param q => intro h _; cases param_zero hX h; rfl
  | bin op a b iha ihb =>
    intro h hr; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h hr; simp only [shift, Exp.eval, iha h.1 hr.1, ihb h.2 hr.2]
  | ite c a b t e iha ihb iht ihe =>
    intro h hr; simp only [Exp.wf, readsAtIdx, Bool.and_eq_true] at h hr
    simp only [shift, Exp.eval, iha h.1.1.1 hr.1.1.1, ihb h.1.1.2 hr.1.1.2, iht h.1.2 hr.1.2, ihe h.2 hr.2]
  | size => intro _ h; simp [readsAtIdx] at h
  | read q j =>
    intro h hr
    cases j <;> simp only [readsAtIdx, Bool.false_eq_true] at hr
    simp only [Exp.wf, Bool.and_true] at h
    obtain ⟨r, rfl, hr⟩ := read_bytes hX h
    rfl
end

/-! ## Turns -/

/-- `m` turns of the loop from index `lo` and accumulator `z`. -/
def turns (p : Plan) (n : UInt64) (ex : List LVal) (lo m : Nat) (z : UInt64) : UInt64 :=
  m.fold (fun i _ a => p.step.eval (.u64 n :: ex) (UInt64.ofNat (lo + i)) a) z

theorem turns_succ (p : Plan) (n ex lo m z) : turns p n ex lo (m + 1) z =
    p.step.eval (.u64 n :: ex) (UInt64.ofNat (lo + m)) (turns p n ex lo m z) := by simp [turns, Nat.fold_succ]

theorem turns_add (p : Plan) (n ex) (x y : Nat) (z) : turns p n ex 0 (x + y) z = turns p n ex x y (turns p n ex 0 x z) := by
  induction y with
  | zero => rfl
  | succ y ih => rw [← Nat.add_assoc, turns_succ, turns_succ, ih, Nat.zero_add]

theorem seqK_run (p : Plan) (n ex) : (seqK p).run (.u64 n :: ex) = turns p n ex 0 n.toNat (UInt64.ofNat p.seed) := by
  simp only [K.run, seqK, turns, Exp.eval, Nat.zero_add]; rfl

/-- Length of chunk k. -/
def len (n W k : Nat) : Nat := if k + 1 = W then n - k * (n / W) else n / W

theorem lo_le (n W k : Nat) (h : k < W) : k * (n / W) ≤ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) (Nat.mul_div_le n W)

theorem lo_len (n W k : Nat) (h : k < W) : k * (n / W) + len n W k ≤ n := by
  have := lo_le n W k h
  unfold len; split
  · omega
  · rw [← Nat.succ_mul]; exact lo_le' h
where lo_le' {n W k : Nat} (h : k < W) : (k + 1) * (n / W) ≤ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le n W)

theorem lo_word {W k : Nat} (hW : W < 2 ^ 64) (hk : k < W) (n : UInt64) :
    UInt64.ofNat k * (n / UInt64.ofNat W) = UInt64.ofNat (k * (n.toNat / W)) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (Nat.lt_trans hk hW)]

/-- The length of a chunk, as the parent computes it. -/
theorem lenE_eval {W k : Nat} (hW : W < 2 ^ 64) (hk : k < W) (n r s : UInt64) :
    (chunkLenExp W k).eval [.u64 n, .u64 (UInt64.ofNat W)] r s = UInt64.ofNat (len n.toNat W k) := by
  have hlo := lo_le n.toNat W k hk
  have hn := n.toNat_lt
  unfold chunkLenExp len
  split
  · show n - UInt64.ofNat k * (n / UInt64.ofNat W) = _
    rw [lo_word hW hk]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · show n / UInt64.ofNat W = _
    apply UInt64.toNat_inj.mp
    have := Nat.div_le_self n.toNat W
    simp [UInt64.toNat_div, Nat.mod_eq_of_lt hW]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The length of a chunk, as the worker computes it. -/
theorem count_eval {W k : Nat} (hW : W < 2 ^ 64) (hk : k < W) (p : Plan) (n : UInt64) (ex : List LVal) :
    (chunkK p).count.eval (.u64 n :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat k) :: ex) 0 0 = UInt64.ofNat (len n.toNat W k) := by
  rw [← lenE_eval hW hk n 0 0]
  have hk1 : (UInt64.ofNat k + UInt64.ofNat 1 == UInt64.ofNat W) = decide (k + 1 = W) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show k + 1 ≤ W from hk) hW)]
  show (if (UInt64.ofNat k + UInt64.ofNat 1 == UInt64.ofNat W) = true then n - UInt64.ofNat k * (n / UInt64.ofNat W) else n / UInt64.ofNat W) = _
  rw [hk1]
  unfold chunkLenExp
  by_cases h : k + 1 = W
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, ite_false]; rfl

theorem len_lt {n W k : Nat} (hn : n < 2 ^ 64) : len n W k < 2 ^ 64 := by
  have := Nat.div_le_self n W
  unfold len; split <;> omega

theorem chunkK_run (hp : p.ok = true) (n : UInt64) (ex : List LVal) {W k : Nat} (hW : W < 2 ^ 64) (hk : k < W) :
    (chunkK p).run (.u64 n :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat k) :: ex) =
      turns p n ex (k * (n.toNat / W)) (len n.toNat W k) 0 := by
  obtain ⟨hw, hr⟩ := Plan.ok_step hp
  have hs : ∀ i z, (chunkK p).step.eval (.u64 n :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat k) :: ex) (UInt64.ofNat i) z =
      p.step.eval (.u64 n :: ex) (UInt64.ofNat (k * (n.toNat / W) + i)) z := by
    intro i z
    rw [UInt64.ofNat_add, ← lo_word hW hk]
    exact shift_eval (extra_ty p) _ _ _ _ _ _ hw hr
  simp only [K.run]
  rw [count_eval hW hk, UInt64.toNat_ofNat_of_lt' (len_lt n.toNat_lt)]
  simp only [hs, turns]
  rfl

/-- The loops only read inside the array. -/
theorem seqK_runs (hp : p.ok = true) (hi : Input A p n ex ws) : (seqK p).low true = true ∧ (seqK p).Runs (.u64 n :: ex) := by
  obtain ⟨hw, hr⟩ := Plan.ok_step hp
  have st := fun {i a : UInt64} => step_runs (i := i) (a := a) (extra_ty p) hi.size _ hw hr
  refine ⟨?_, trivial, trivial, fun j a hj => st.2 ?_, fun _ => trivial⟩
  · simp only [K.low, seqK, (st (i := 0) (a := 0)).1]; rfl
  · have hj : j < n.toNat := hj
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hj n.toNat_lt)]; exact hj

theorem chunkK_ok (hp : p.ok = true) (hi : Input A p n ex ws) : (chunkK p).wf = true ∧ (chunkK p).low true = true ∧
    ∀ {W k : Nat}, W < 2 ^ 64 → k < W → (chunkK p).Runs (.u64 n :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat k) :: ex) := by
  obtain ⟨hw, hr⟩ := Plan.ok_step hp
  have st := fun {w k i a : UInt64} => shift_runs (w := w) (k := k) (i := i) (a := a) (extra_ty p) hi.size _ hw hr
  have s0 := (st (w := 0) (k := 0) (i := 0) (a := 0)).1
  refine ⟨?_, ?_, fun {W k} hW hk => ⟨⟨⟨trivial, trivial⟩, trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩⟩, trivial, trivial⟩, trivial, fun j a hj => st.2 ?_, fun _ => trivial⟩⟩
  · simp only [K.wf, chunkK, s0.1]; rfl
  · simp only [K.low, chunkK, s0.2]; rfl
  · rw [count_eval hW hk, UInt64.toNat_ofNat_of_lt' (len_lt n.toNat_lt)] at hj
    have := lo_len n.toNat W k hk
    have := n.toNat_lt
    rw [lo_word hW hk, ← UInt64.ofNat_add, UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]; omega

/-! ## The joining law of a plan -/

theorem ownE_acc (n i z : UInt64) : ∀ e : Exp, ownE e = true → e.eval [.u64 n] i z = e.eval [.u64 n] i 0 := by
  intro e
  unfold ownE
  induction e with
  | acc => intro h; simp [Exp.wf] at h
  | bin op a b iha ihb => intro h; simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.eval, iha h.1, ihb h.2]
  | ite c a b t e iha ihb iht ihe =>
    intro h; simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [Exp.eval, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2]
  | read p j ih => intro h; simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.eval, ih h.2]
  | _ => intro _; rfl

theorem turns_sum {e : Exp} (h : ownE e = true) (n : UInt64) (lo : Nat) (z : UInt64) :
    ∀ m, turns (.sum e) n [] lo m z = z + turns (.sum e) n [] lo m 0
  | 0 => by simp [turns]
  | m + 1 => by
    rw [turns_succ, turns_succ, turns_sum h n lo z m]
    show _ + e.eval _ _ _ = _ + (_ + e.eval _ _ _)
    rw [ownE_acc n _ _ e h, ownE_acc n _ (turns _ _ _ _ _ 0) e h]
    exact UInt64.add_assoc _ _ _

/-- The bytes `lo .. lo + m - 1` of an array, as numbers. -/
def bytesAt (d : ByteArray) (lo m : Nat) : List Nat := (List.range' lo m).map fun i => (d.data.getD i 0).toNat

theorem bytesAt_le (d lo m) : ∀ x ∈ bytesAt d lo m, x ≤ 255 := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have := (d.data.getD i 0).toNat_lt; omega

theorem bytesAt_length (d lo m) : (bytesAt d lo m).length = m := by simp [bytesAt]

theorem bytesAt_add (d x y) : bytesAt d 0 (x + y) = bytesAt d 0 x ++ bytesAt d x y := by
  rw [bytesAt, ← List.range'_append_1, List.map_append, Nat.zero_add]; rfl

/-- The turns of the packed loop are the steps of the source over the bytes. -/
theorem turns_fold {F : Fold} (h : F.Ok) (d : ByteArray) (n : UInt64) {lo : Nat} {z : UInt64} {s : List Nat} (hs : Below F.dim F.m s)
    (hz : z.toNat = F.packN s) : ∀ m, lo + m < 2 ^ 64 → (turns (.fold F) n [.bytes d] lo m z).toNat = F.packN ((bytesAt d lo m).foldl F.stepV s)
  | 0, _ => hz
  | m + 1, hm => by
    have ih := turns_fold h d n (lo := lo) hs hz m (by omega)
    have b := h.below_run hs (bytesAt_le d lo m)
    rw [turns_succ, show bytesAt d lo (m + 1) = bytesAt d lo m ++ [(d.data.getD (lo + m) 0).toNat] by
      simp [bytesAt, List.range'_concat], List.foldl_append]
    refine Fold.step_eval h b (by have := (d.data.getD (lo + m) 0).toNat_lt; omega) ih ?_
    show (d.data.getD (UInt64.ofNat (lo + m)).toNat 0).toUInt64.toNat = _
    rw [UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]; simp

theorem packN_zero (F : Fold) : ∀ k, F.packN (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, Fold.packN_cons, packN_zero F k]; simp

theorem seed_word {F : Fold} (h : F.Ok) : (UInt64.ofNat F.seed).toNat = F.packN F.seeds := by
  refine u_lit _ (Nat.lt_of_lt_of_le (Fold.packN_lt (Fold.Below.radix h h.seeds_below)) (Nat.pow_le_pow_right (by decide) ?_))
  rw [h.seeds]; exact Fold.radix_dim h

/-- The join of the state after `x` elements and the next chunk is the state after both. -/
theorem join_turns (hp : p.ok = true) (hi : Input A p n ex ws) {x y : Nat} (hxy : x + y ≤ n.toNat) {vs : List LVal} {L : Exp}
    (hL : ∀ r s, L.eval vs r s = UInt64.ofNat y) :
    (p.join L).eval vs (turns p n ex x y 0) (turns p n ex 0 x (UInt64.ofNat p.seed)) = turns p n ex 0 (x + y) (UInt64.ofNat p.seed) := by
  have hn := n.toNat_lt
  rw [turns_add]
  cases p with
  | sum e =>
    obtain ⟨rfl, rfl⟩ := hi
    have h : ownE e = true := by simp only [Plan.ok, Bool.and_eq_true] at hp; exact hp.1
    rw [turns_sum h n x (turns (.sum e) n [] 0 x _)]; rfl
  | fold F =>
    obtain ⟨a, d, hd, hs, rfl, rfl, rfl⟩ := hi
    have h : F.ok = true := by simp only [Plan.ok, Bool.and_eq_true] at hp; exact hp.1.1.1
    have ok := Fold.ok_iff h
    have b0 := below_zero (d := F.dim) (m := F.m) (by have := ok.m2; omega)
    have s1 := turns_fold ok d (UInt64.ofNat d.size) ok.seeds_below (seed_word ok) (lo := 0) x (by omega)
    have b1 := ok.below_run ok.seeds_below (bytesAt_le d 0 x)
    have r1 := turns_fold ok d (UInt64.ofNat d.size) b0 (z := 0) (by rw [packN_zero]; rfl) (lo := x) y (by omega)
    have r2 := turns_fold ok d (UInt64.ofNat d.size) b1 s1 (lo := x) y (by omega)
    have j := Fold.join_eval (vs := vs) (es := .acc) (er := .idx) (eL := L) ok b1 (ok.below_run b0 (bytesAt_le d x y)) s1 r1
      (show _ = y by rw [hL]; exact u_lit _ (by omega))
    apply UInt64.toNat_inj.mp
    refine Eq.trans j ?_
    rw [Fold.join_law h b1 (bytesAt_le d x y), bytesAt_length] at r2
    exact r2.symm

/-- The chunks joined in order are the sequential loop, for every W from 1 on. -/
theorem cuts_ok (hp : p.ok = true) (hi : Input A p n ex ws) {W : Nat} (h0 : 0 < W) (hW : W < 2 ^ 64) :
    total p n (UInt64.ofNat W) (fun k => (chunkK p).run (.u64 n :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat k) :: ex)) W =
      (seqK p).run (.u64 n :: ex) := by
  have key : ∀ j, j ≤ W → (List.range j).foldl (fun s k => joinWord p W n (UInt64.ofNat W) k
      ((chunkK p).run (.u64 n :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat k) :: ex)) s) (UInt64.ofNat p.seed) =
      turns p n ex 0 (if j = W then n.toNat else j * (n.toNat / W)) (UInt64.ofNat p.seed) := by
    intro j
    induction j with
    | zero => intro _; rw [ite_eq_right (by omega), Nat.zero_mul]; rfl
    | succ j ih =>
      intro hj
      have := ih (by omega)
      rw [ite_eq_right (by omega)] at this
      rw [List.range_succ, List.foldl_append, this]
      simp only [List.foldl_cons, List.foldl_nil, joinWord]
      rw [chunkK_run hp n ex hW hj, join_turns hp hi (lo_len _ _ _ hj) fun r s => lenE_eval hW hj n r s]
      congr 1
      have := lo_le n.toNat W j hj
      unfold len; split
      · omega
      · rw [Nat.succ_mul]
  refine (key W (Nat.le_refl _)).trans ?_
  rw [ite_eq_left rfl, seqK_run]

/-! ## Everything together -/

/-- The parent with W chunks computes the sequential loop and the result of the plan, whichever starts are refused. -/
theorem parallel_ok {m : Module} {name : String} (hp : p.ok = true) (hi : Input A p n ex ws) (hm : Names m)
    (hd : loopWorker name (chunkK p) ∈ m.decls) {W : Nat} (hc : codeOk p W = true) (h0 : 0 < W) (hW : W < 2 ^ 64)
    {env heap} (he : Entry env heap) (hb : Base p n (UInt64.ofNat W) ws env) :
    OmniEval (progOf A m) env [] heap (chunks p (loopWorker name (chunkK p)) W)
      (fun v h' => (v = p.out ((seqK p).run (.u64 n :: ex)) ∧ h'.cells.Perm heap.cells) ∧ Inv h' ∧ NoRec h') := by
  rw [← cuts_ok hp hi h0 hW]
  obtain ⟨w1, w2, w3⟩ := chunkK_ok hp hi
  have ff : p.finish.fresh < 249 := by simp only [Plan.ok, roomOk, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  exact chunks_ok hc ff hm hd (fun k hk a => loopWorker_yields name w1 w2 (w3 hW hk) (hi.args.three (UInt64.ofNat W) (UInt64.ofNat k)) a) he hb

end ThreadRules
