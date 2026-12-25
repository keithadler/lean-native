import LeanNative.Proofs.Par.LoopChunks
import LeanNative.Proofs.Replace.LowerProof
/-! # P1 and P2: installing the parallel loop, and a check of the finished module

`parallelParts` are the three declarations for `f`: the sequential loop, the worker and the parent.
`parOk` compares them, as exact code, with what a module really contains, so it can run on the last
module before LLVM code is made. `par_call` states what an accepted module promises about every call
of `f`: the value of the loop, no thread left, and a heap with the same cells. -/
namespace LeanNative.IR.LNIR0
open LeanNative.IR

/-! ## Exact equality is equality -/

deriving instance ReflBEq, LawfulBEq for ScalarTy
deriving instance ReflBEq, LawfulBEq for LNIRType
deriving instance ReflBEq, LawfulBEq for Lit
deriving instance ReflBEq, LawfulBEq for PrimOp
deriving instance ReflBEq, LawfulBEq for GuardCond
deriving instance ReflBEq, LawfulBEq for Param

mutual
theorem Code.exactEqAlt_sound : ∀ a b : Alt Code, Code.exactEqAlt a b = true → a = b
  | .ctorAlt .., .ctorAlt .., h => by
    simp only [Code.exactEqAlt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  | .litAlt .., .litAlt .., h => by
    simp only [Code.exactEqAlt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  | .ctorAlt .., .litAlt .., h => by simp [Code.exactEqAlt] at h
  | .litAlt .., .ctorAlt .., h => by simp [Code.exactEqAlt] at h
theorem Code.exactEqAltList_sound : ∀ a b : List (Alt Code), Code.exactEqAltList a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Code.exactEqAltList, Bool.and_eq_true] at h
    rw [Code.exactEqAlt_sound _ _ h.1, Code.exactEqAltList_sound _ _ h.2]
  | [], _ :: _, h => by simp [Code.exactEqAltList] at h
  | _ :: _, [], h => by simp [Code.exactEqAltList] at h
theorem Code.exactEqOpt_sound : ∀ a b : Option Code, Code.exactEqOpt a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by
    simp only [Code.exactEqOpt] at h; rw [Code.exactEq_sound _ _ h]
  | none, some _, h => by simp [Code.exactEqOpt] at h
  | some _, none, h => by simp [Code.exactEqOpt] at h
theorem Code.exactEq_sound : ∀ a b : Code, Code.exactEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [Code.exactEq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  case letLit.letLit => obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case letOp.letOp => obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case alloc.alloc => obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case reuse.reuse => obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case rcInc.rcInc => obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case rcDec.rcDec => obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case call.call => obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case cases.cases => obtain ⟨⟨rfl, h⟩, h'⟩ := h; rw [Code.exactEqAltList_sound _ _ h, Code.exactEqOpt_sound _ _ h']
  case jp.jp => obtain ⟨⟨⟨rfl, rfl⟩, h⟩, h'⟩ := h; rw [Code.exactEq_sound _ _ h, Code.exactEq_sound _ _ h']
  case jmp.jmp => obtain ⟨rfl, rfl⟩ := h; rfl
  case guard.guard => obtain ⟨⟨rfl, h⟩, h'⟩ := h; rw [Code.exactEq_sound _ _ h, Code.exactEq_sound _ _ h']
  case ret.ret => rw [h]
  case unreachable.unreachable => rfl
end

theorem Decl.exactEq_sound {a b : Decl} (h : Decl.exactEq a b = true) : a = b := by
  cases a; cases b
  simp only [Decl.exactEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
  rw [Code.exactEq_sound _ _ h]

end LeanNative.IR.LNIR0

namespace LeanNative.Replace
open LeanNative.IR.LNIR0

theorem splitAtName_some {name : String} : ∀ {ds pre d post},
    splitAtName name ds = some (pre, d, post) →
    ds = pre ++ d :: post ∧ d.name = name ∧ ∀ e ∈ pre, e.name ≠ name := by
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp [splitAtName] at h
  | cons a ds ih =>
    intro pre d post h
    unfold splitAtName at h
    split at h
    · next ha => cases h; exact ⟨rfl, ha, nofun⟩
    · next ha =>
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨p, e, q, hs, he⟩ := h
      cases he
      obtain ⟨h1, h2, h3⟩ := ih hs
      exact ⟨by rw [h1]; rfl, h2, List.forall_mem_cons.mpr ⟨ha, h3⟩⟩

end LeanNative.Replace

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (K Exp Ty lower word arg)

/-! ## Names -/

theorem reserved_iff (s : String) : reserved s = true ↔ Reserved s := by
  simp only [reserved, Reserved, Bool.or_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix, List.contains_iff_mem, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨t, h⟩
    exact ⟨String.ofList t, String.toList_inj.mp (by simp only [String.toList_append, String.toList_ofList, h])⟩
  · rintro ⟨t, h⟩
    exact ⟨t.toList, by rw [h, String.toList_append]⟩

theorem namesOk_iff (m : Module) : namesOk m = true ↔ Names m := by
  have r : ∀ s, (!reserved s) = true ↔ ¬ Reserved s := fun s => by rw [← reserved_iff]; simp
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, r, Option.isNone_iff_eq_none]
  exact ⟨fun ⟨⟨⟨⟨s, a⟩, b⟩, c⟩, d⟩ => ⟨a, b, c, d, s⟩, fun ⟨a, b, c, d, s⟩ => ⟨⟨⟨⟨s, a⟩, b⟩, c⟩, d⟩⟩

/-! ## The three declarations -/

theorem sitesOk_iff (m : Module) (f : String) : sitesOk m f = true ↔
    (∀ d ∈ m.decls, d.name ∉ [startName f, spawnName f, joinName f]) ∧
    (∀ d ∈ m.decls, d.name ≠ f → ∀ c ∈ d.body.callees ++ takenAddrs d.body, (¬ Reserved c ∧ c ∉ madeNames f) ∨
      (c = LeanNative.Replace.readByte ∧ d.name ∈ [seqName f, workerName f])) ∧
    ∀ c ∈ outsideNames m, ¬ Reserved c ∧ c ≠ f ∧ c ∉ madeNames f := by
  have r : ∀ s, reserved s = false ↔ ¬ Reserved s := fun s => by rw [← reserved_iff]; simp
  simp only [sitesOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, r, and_assoc]
  constructor
  · rintro ⟨x, h, y⟩
    exact ⟨x, fun d hd hn => (h d hd).resolve_left hn, y⟩
  · rintro ⟨x, h, y⟩
    exact ⟨x, fun d hd => (Classical.em (d.name = f)).imp id (h d hd), y⟩

/-! ## What an accepted module promises -/

/-- A heap between two operations: no thread runs, every address is used once, every reference is live. -/
structure Calm (h : Heap) : Prop where
  inv : Inv h
  quiet : NoRec h

theorem lookup_iff {h : Heap} (hi : Inv h) {a o} : h.lookup? a = some o ↔ (a, o) ∈ h.cells ∧ o.rc ≥ 1 := by
  refine ⟨fun e => ?_, fun ⟨x, y⟩ => mem_lookup hi x y⟩
  unfold Heap.lookup? at e
  split at e
  · next x o' hf =>
    split at e
    · next hr =>
      cases e
      have := List.find?_some hf
      simp only [beq_iff_eq] at this
      exact ⟨this ▸ List.mem_of_find?_eq_some hf, hr⟩
    · cases e
  · cases e

theorem lookup_perm {h h' : Heap} (hi : Inv h) (hi' : Inv h') (hp : h'.cells.Perm h.cells) (a : Addr) :
    h'.lookup? a = h.lookup? a := by
  apply Option.ext; intro o
  rw [lookup_iff hi, lookup_iff hi', hp.mem_iff]

/-- The argument of a call of `f`: a word for a sum; for a fold an array object, live in the heap. -/
def Arg (A : Arrays) (p : Plan) (h : Heap) (v : Val) (n : UInt64) (ex : List LVal) (ws : List UInt64) : Prop :=
  match p with
  | .sum _ => v = word n ∧ ex = [] ∧ ws = []
  | .fold _ => ∃ (a : Addr) (d : ByteArray), h.isLive a = true ∧ A.data a = some d ∧ d.size < 2 ^ 64 ∧
      v = .ptr a ∧ n = UInt64.ofNat d.size ∧ ex = [.bytes d] ∧ ws = [A.base a]

theorem Arg.sum {A : Arrays} (e : Exp) (h : Heap) (n : UInt64) : Arg A (.sum e) h (word n) n [] [] := ⟨rfl, rfl, rfl⟩
theorem Arg.fold {A : Arrays} (F : Fold) {h : Heap} {a : Addr} {d : ByteArray} (hl : h.isLive a = true) (hd : A.data a = some d)
    (hs : d.size < 2 ^ 64) : Arg A (.fold F) h (.ptr a) (UInt64.ofNat d.size) [.bytes d] [A.base a] :=
  ⟨a, d, hl, hd, hs, rfl, rfl, rfl, rfl⟩

theorem Arg.input {A p h v n ex ws} (ha : Arg A p h v n ex ws) : Input A p n ex ws := by
  cases p with
  | sum e => obtain ⟨rfl, rfl, rfl⟩ := ha; exact .sum _ _
  | fold F => obtain ⟨a, d, _, hd, hs, rfl, rfl, rfl, rfl⟩ := ha; exact ⟨a, d, hd, hs, rfl, rfl, rfl⟩

/-- What the sequential loop of the plan returns, as the value of `f`. -/
def Plan.value (p : Plan) (n : UInt64) (ex : List LVal) : Val := p.out ((seqK p).run (.u64 n :: ex))

/-- Any call of `f`, from a calm heap: the result is the value of the sequential loop, and what follows
    runs in a calm heap with the same cells. So the promise also covers the next call. The array of a fold
    is live before and after, with the same count. -/
def ParCallOK (A : Arrays) (P : ProgEnv) (f : String) (p : Plan) : Prop :=
  ∀ (env : VarEnv) (jps : JPEnv) (h : Heap) (x : VarId) (v : Val) (n : UInt64) (ex : List LVal) (ws : List UInt64)
    (dst : VarId) (rest : Code) (Q : Val → Heap → Prop),
    Calm h → Arg A p h v n ex ws → env.lookup? x = some v →
    (∀ h', Calm h' → h'.cells.Perm h.cells → OmniEval P (env.bind dst (p.value n ex)) jps h' rest Q) →
    OmniEval P env jps h (.call dst p.ret f [x] rest) Q

theorem evalLit_word (N : Nat) : evalLit (.word .i64 (BitVec.ofNat 64 N)) = word (UInt64.ofNat N) := by
  simp [evalLit, word]; rfl

/-- The words `n` and `ws` in the variables that the calls use. -/
structure Vars (p : Plan) (n : UInt64) (ws : List UInt64) (env : VarEnv) : Prop where
  n : env.lookup? 0 = some (word n)
  x : (extraVars p).mapM env.lookup? = some (ws.map word)

theorem extraVars_six (p : Plan) : ∀ x : Nat, x ∈ extraVars p → x = 6 := by cases p <;> simp [extraVars]

theorem Vars.bind {p n ws env} {y : Nat} {v} (h : Vars p n ws env) (h0 : y ≠ 0) (h6 : y ≠ 6) : Vars p n ws (env.bind y v) :=
  ⟨(look_other h0).trans h.n, (mapM_same fun x hx => look_other (by rw [extraVars_six p x hx]; exact h6)).trans h.x⟩

theorem arg_words : ∀ {l : List UInt64} {q : Nat} {x : UInt64}, l[q]? = some x → arg (l.map .u64) q = .u64 x
  | [], _, _, h => by simp at h
  | y :: l, 0, x, h => by simp at h; rw [h]; rfl
  | y :: l, q + 1, x, h => arg_words (l := l) (q := q) (by simpa using h)

theorem mapM_one {env : VarEnv} {x v} (h : env.lookup? x = some v) : [x].mapM env.lookup? = some [v] := by simp [h]

theorem seqK_wf {p : Plan} (hp : p.ok = true) : (seqK p).wf = true := by
  cases p with
  | sum e => have := (Plan.ok_step hp).1; simp only [K.wf, seqK, this]; rfl
  | fold F => simp only [Plan.ok, Bool.and_eq_true] at hp; exact hp.1.1.2

/-- A call of the sequential loop with the words `n` and `ws`. -/
theorem seq_call {A : Arrays} {P : ProgEnv} {p : Plan} {name : String} (hp : p.ok = true) (hr : ReadsBytes A P)
    (hd : P.decls.find? (·.name == name) = some (lower name (seqK p))) {n ex ws} (hi : Input A p n ex ws)
    {env jps h dst rest Q} (hv : Vars p n ws env)
    (hk : OmniEval P (env.bind dst (word ((seqK p).run (.u64 n :: ex)))) jps h rest Q) :
    OmniEval P env jps h (.call dst i64 name (0 :: extraVars p) rest) Q := by
  have wf := seqK_wf hp
  have runs := (seqK_runs hp hi).2
  have ar := hi.args
  obtain ⟨env', hb, _, hl⟩ := LeanNative.Replace.paramsFrom_bind (.u64 :: p.extra) 0 (n :: ws) [] ar.len
  refine .callInternal (argVals := (n :: ws).map word) (by simp only [List.mapM_cons, hv.n, hv.x]; rfl) hd hb
    (LeanNative.Replace.body_ok wf (ar.reads hr) runs (ar.holds (Nat.le_refl _) fun q x hq => ?_)) ?_
  · have hq' := (List.getElem?_eq_some_iff.mp hq).1
    have := hl q (by rw [← ar.len]; exact hq')
    rw [Nat.zero_add] at this
    rw [this, arg_words hq]; rfl
  · rintro v t ⟨rfl, rfl⟩; exact hk

theorem parBody_ok {A : Arrays} {m : Module} {f p W minN} (hk : parOk m f p W minN = true) {n ex ws} (hi : Input A p n ex ws)
    {env h} (he : Entry env h) (hv : Vars p n ws env) :
    OmniEval (progOf A m) env [] h (parBody f p W minN) fun v h' => v = p.value n ex ∧ Calm h' ∧ h'.cells.Perm h.cells := by
  simp only [parOk, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.any_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hc⟩, h0⟩, hW⟩, hN⟩, hn⟩, _⟩, hd⟩ := hk
  have hm := (namesOk_iff m).mp hn
  have mem : ∀ d ∈ parallelParts f p W minN, d ∈ m.decls := fun d hd' => by
    obtain ⟨d', h1, h2⟩ := hd d hd'
    rw [Decl.exactEq_sound h2]; exact h1
  have hs := mem _ (List.mem_cons_self ..)
  have hw := mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have ff : p.finish.fresh < 249 := by
    have hp := hp; simp only [Plan.ok, roomOk, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  refine .letLit ?_
  rw [evalLit_word]
  have v3 := hv.bind (y := 3) (v := word (UInt64.ofNat minN)) (by decide) (by decide)
  have hg := LeanNative.Replace.guard_ult (h := h) v3.n (look_same _ _ _)
  cases hb : LeanNative.Replace.Cmp.lt.eval n (UInt64.ofNat minN) with
  | true =>
    refine .guardTrue (hg.trans (by rw [hb])) (seq_call hp (progOf_reads A hm) (find_decl hm.once hs) hi v3 ?_)
    exact finish_ok (codeOk_iff hc).1 ff (look_same _ _ _) (by omega) ⟨rfl, ⟨he.inv, he.quiet⟩, .refl _⟩
  | false =>
    refine .guardFalse (hg.trans (by rw [hb])) (.letLit ?_)
    rw [evalLit_word]
    have v1 := v3.bind (y := 1) (v := word (UInt64.ofNat W)) (by decide) (by decide)
    refine (parallel_ok hp hi hm hw hc h0 hW ⟨he.inv, he.quiet, ?_⟩ ⟨v1.n, look_same _ _ _, v1.x⟩).mono ?_
    · intro y hy
      simp only [VarEnv.bind, List.mem_cons, List.mem_filter] at hy
      rcases hy with rfl | ⟨rfl | ⟨hy, _⟩, _⟩
      · rfl
      · rfl
      · exact he.vars y hy
    · rintro v h' ⟨⟨rfl, q⟩, i, r⟩
      exact ⟨rfl, ⟨i, r⟩, q⟩

theorem live_wf {h : Heap} {a} (hl : h.isLive a = true) : valWellFormed h (.ptr a) = true := by simpa [valWellFormed] using hl

theorem par_call {A : Arrays} {m : Module} {f p W minN} (hk : parOk m f p W minN = true) : ParCallOK A (progOf A m) f p := by
  have hk' := hk
  simp only [parOk, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.any_eq_true] at hk'
  obtain ⟨⟨_, _⟩, hds⟩ := hk'
  have hm : Names m := (namesOk_iff m).mp (by simp only [parOk, Bool.and_eq_true] at hk; exact hk.1.1.2)
  have hf : parDecl f p W minN ∈ m.decls := by
    obtain ⟨d', h1, h2⟩ := hds _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [Decl.exactEq_sound h2]; exact h1
  have hn : (parDecl f p W minN).name = f := by cases p <;> rfl
  have hff := find_decl hm.once hf
  rw [hn] at hff
  intro env jps h x v n ex ws dst rest Q hc ha hx hr
  have go : ∀ env', bindParamList (parDecl f p W minN).params [v] [] = some env' →
      OmniEval (progOf A m) env' [] h (parDecl f p W minN).body (fun v h' => v = p.value n ex ∧ Calm h' ∧ h'.cells.Perm h.cells) →
      OmniEval (progOf A m) env jps h (.call dst p.ret f [x] rest) Q := fun env' hb ho => by
    refine .callInternal (argVals := [v]) (by simp [hx]) hff hb ho ?_
    rintro v h' ⟨rfl, c, q⟩
    exact hr h' c q
  · cases p with
    | sum e =>
      obtain ⟨rfl, rfl, rfl⟩ := ha
      refine go [(0, word n)] rfl (parBody_ok hk (.sum e n) ⟨hc.inv, hc.quiet, ?_⟩ ⟨rfl, rfl⟩)
      simp; rfl
    | fold F =>
      obtain ⟨a, d, hl, hd, hs, rfl, rfl, rfl, rfl⟩ := ha
      refine go [(5, .ptr a)] rfl ?_
      refine .callExtern (argVals := [.ptr a]) (Qmid := fun v t => v = word (UInt64.ofNat d.size) ∧ t = h) rfl
        (not_decl hm (.inr (.inl (by simp [readOps])))) (.inr (.inr (.inl ⟨rfl, a, d, rfl, hl, hd, rfl, rfl⟩))) ?_
      rintro _ h ⟨rfl, rfl⟩
      refine .callExtern (argVals := [.ptr a]) (Qmid := fun v t => v = word (A.base a) ∧ t = h) rfl
        (not_decl hm (.inr (.inl (by simp [readOps])))) (.inr (.inr (.inr (.inl ⟨rfl, a, d, rfl, hl, hd, rfl, rfl⟩)))) ?_
      rintro _ h ⟨rfl, rfl⟩
      refine parBody_ok hk (p := .fold F) ⟨a, d, hd, hs, rfl, rfl, rfl⟩ ⟨hc.inv, hc.quiet, ?_⟩ ⟨rfl, rfl⟩
      intro y hy
      simp [VarEnv.bind] at hy
      rcases hy with rfl | ⟨rfl | ⟨rfl, _⟩, _⟩
      · rfl
      · rfl
      · exact live_wf hl

/-- The two operations on the array at the start of the sequential form. -/
theorem array_ops {A : Arrays} {P : ProgEnv} {x : Nat} (ne : x ≠ 0) {a d h env jps body Q} (hx : env.lookup? x = some (.ptr a))
    (hs : P.decls.find? (·.name == sizeOp) = none ∧ ∀ args h Q, sizeRule A args h Q → P.extCall sizeOp args h Q)
    (hv : P.decls.find? (·.name == viewOp) = none ∧ ∀ args h Q, viewRule A args h Q → P.extCall viewOp args h Q)
    (hl : h.isLive a = true) (hd : A.data a = some d)
    (hk : ∀ env' : VarEnv, env'.lookup? 0 = some (word (UInt64.ofNat d.size)) → env'.lookup? 1 = some (word (A.base a)) → OmniEval P env' jps h body Q) :
    OmniEval P env jps h (.call 0 i64 sizeOp [x] <| .call 1 i64 viewOp [x] body) Q := by
  refine .callExtern (argVals := [.ptr a]) (Qmid := fun v t => v = word (UInt64.ofNat d.size) ∧ t = h)
    (mapM_one hx) hs.1 (hs.2 _ _ _ ⟨a, d, rfl, hl, hd, rfl, rfl⟩) ?_
  rintro _ h ⟨rfl, rfl⟩
  refine .callExtern (argVals := [.ptr a]) (Qmid := fun v t => v = word (A.base a) ∧ t = h)
    (mapM_one ((look_other ne.symm).trans hx)) hv.1 (hv.2 _ _ _ ⟨a, d, rfl, hl, hd, rfl, rfl⟩) ?_
  rintro _ h ⟨rfl, rfl⟩
  exact hk _ ((look_other (by decide)).trans (look_same _ _ _)) (look_same _ _ _)

/-- The sequential form of the whole function makes the same promise, so exchanging the two changes no result. -/
theorem seqDecl_call {A : Arrays} {P : ProgEnv} {f : String} {p : Plan} (hp : p.ok = true) (hw : p.finish.wf [] false true = true) (hr : ReadsBytes A P)
    (hs : P.decls.find? (·.name == sizeOp) = none ∧ ∀ args h Q, sizeRule A args h Q → P.extCall sizeOp args h Q)
    (hv : P.decls.find? (·.name == viewOp) = none ∧ ∀ args h Q, viewRule A args h Q → P.extCall viewOp args h Q)
    (hd : P.decls.find? (·.name == f) = some (seqDecl f p)) : ParCallOK A P f p := by
  have ff : p.finish.fresh < 249 := by
    have hp := hp; simp only [Plan.ok, roomOk, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  intro env jps h x v n ex ws dst rest Q hc ha hx hk
  have hi := ha.input
  have wf := seqK_wf hp
  have runs := (seqK_runs hp hi).2
  cases p with
  | sum e =>
    obtain ⟨rfl, rfl, rfl⟩ := ha
    refine .callInternal (argVals := [word n]) (by simp [hx]) hd rfl
      (LeanNative.Replace.body_ok wf (hi.args.reads hr) runs (hi.args.holds (Nat.le_refl _) fun q x hq => ?_)) ?_
    · match q, hq with
      | 0, hq => cases hq; rfl
    · rintro v t ⟨rfl, rfl⟩; exact hk _ hc (.refl _)
  | fold F =>
    obtain ⟨a, d, hl, hd', hz, rfl, rfl, rfl, rfl⟩ := ha
    have ne : ∀ k : Nat, 2 + k ≠ 0 := by omega
    refine .callInternal (argVals := [.ptr a]) (by simp [hx]) hd rfl (Qmid := fun v t => v = (Plan.fold F).value (UInt64.ofNat d.size) [.bytes d] ∧ t = h) ?_ ?_
    · refine array_ops (ne _) (look_same _ _ _) hs hv hl hd' fun env' h0 h1 => ?_
      refine LeanNative.Replace.body_run wf (hi.args.reads hr) runs (fun env jps r c hrc hl => finish_ok hw ff hl (.inl hrc) ⟨rfl, rfl⟩)
        (hi.args.holds (Nat.le_refl _) fun q x hq => ?_)
      match q, hq with
      | 0, hq => cases hq; exact h0
      | 1, hq => cases hq; exact h1
    · rintro v t ⟨rfl, rfl⟩; exact hk _ hc (.refl _)

/-- The value of a fold is the source's step over the bytes in order, and the source's result of that. -/
theorem fold_value {F : Fold} (hp : (Plan.fold F).ok = true) {d : ByteArray} (hs : d.size < 2 ^ 64) :
    ((Plan.fold F).finish.eval [] 0 ((seqK (.fold F)).run [.u64 (UInt64.ofNat d.size), .bytes d])).toNat =
      F.finish.val ((d.data.toList.map (·.toNat)).foldl F.stepV F.seeds) 0 := by
  have h : F.Ok := Fold.ok_iff (by simp only [Plan.ok, Bool.and_eq_true] at hp; exact hp.1.1.1)
  have e : bytesAt d 0 d.size = d.data.toList.map (·.toNat) := by
    refine List.ext_getElem (by simp [bytesAt]) fun i h1 h2 => ?_
    have h3 : i < d.size := by simpa [bytesAt] using h1
    simp [bytesAt, Array.getD, h3]
  have hz : (UInt64.ofNat d.size).toNat = d.size := UInt64.toNat_ofNat_of_lt' hs
  have b := h.below_run h.seeds_below (bytesAt_le d 0 d.size)
  rw [← e]
  refine Fold.result_eval h b (e := .acc) ?_
  show ((seqK (.fold F)).run _).toNat = _
  rw [seqK_run, hz]
  exact turns_fold h d _ h.seeds_below (seed_word h) d.size (by omega)

/-! ## Installing -/

theorem installPar_ok {m m' : Module} {f} {e : Plan} {W minN} (h : installPar m f e W minN = some m') :
    (∀ A, ParCallOK A (progOf A m') f e) ∧ ∃ pre post, m.decls = pre ++ seqDecl f e :: post ∧ parOk m' f e W minN = true ∧
      (∀ s ∈ m.externSigs, (s.1 = f → s.2 = (e.params, e.ret)) ∧ s.1 ∉ [seqName f, workerName f]) ∧
      m' = { m with decls := pre ++ parallelParts f e W minN ++ post, externSigs := without f m.externSigs } := by
  unfold installPar at h
  split at h
  · cases h
  · next pre d post hs =>
    have a := (LeanNative.Replace.splitAtName_some hs).1
    dsimp only at h
    split at h
    · next hc => cases h; exact ⟨fun _ => par_call hc.2.2.2, pre, post, by rw [a, Decl.exactEq_sound hc.1], hc.2.2.2, hc.2.1, rfl⟩
    · cases h

/-! ## The unchanged program -/

/-- The demo program as written. -/
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

theorem range_fold {α} (f : α → Nat → α) (z : α) (n : Nat) :
    (List.range n).foldl f z = n.fold (fun i _ a => f a i) z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]; rfl

theorem sumSquares_eq : sumSquares = (seqK (.sum sqE)).denote := by
  funext n; exact range_fold _ _ _

/-- In an accepted module every call of the function returns what the source function returns. -/
theorem sumSquares_parallel {A : Arrays} {m m' : Module} {f W minN} (h : installPar m f (.sum sqE) W minN = some m')
    {env : VarEnv} {jps heap x n dst rest Q} (hc : Calm heap) (hx : env.lookup? x = some (word n))
    (hr : ∀ h', Calm h' → h'.cells.Perm heap.cells → OmniEval (progOf A m') (env.bind dst (word (sumSquares n))) jps h' rest Q) :
    OmniEval (progOf A m') env jps heap (.call dst i64 f [x] rest) Q :=
  (installPar_ok h).1 A _ _ _ _ _ _ _ _ _ _ _ hc (.sum _ _ n) hx (by rw [sumSquares_eq] at hr; exact hr)

end ThreadRules
