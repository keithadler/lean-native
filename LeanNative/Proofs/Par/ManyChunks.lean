import LeanNative.Proofs.Par.ThreadRules
import LeanNative.Proofs.Replace.LowerProof
/-! One module for calls and threads, safe entry and exit, and a parent with any number of chunks. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-! ## One module -/

/-- The names of the operations: join, the reads of a borrowed array, start. -/
def Reserved (s : String) : Prop := s = "thread_join" ∨ s ∈ readOps.map (·.1) ∨ ∃ t, s = "thread_start:" ++ t

/-- What the checker of a module must show about its names. -/
structure Names (m : Module) : Prop where
  once : (m.decls.map (·.name)).Nodup
  decls : ∀ d ∈ m.decls, ¬ Reserved d.name
  sigs : ∀ s ∈ m.externSigs, ¬ Reserved s.1
  consts : ∀ c ∈ m.constReads, ¬ Reserved c.1
  shim : ∀ d ∈ m.decls, LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? d.name = none

/-- Calls and thread starts look the worker up in the same list. -/
def progOf (A : Arrays) (m : Module) : ProgEnv := { decls := m.decls, extCall := ext A m.decls }

theorem find_decl {l : List Decl} (hn : (l.map (·.name)).Nodup) {d} (hd : d ∈ l) :
    l.find? (·.name == d.name) = some d := by
  induction l with
  | nil => cases hd
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · have : x.name ≠ d.name := fun e => hn.1 (e ▸ List.mem_map_of_mem hd)
      rw [List.find?_cons_of_neg (by simpa using this)]; exact ih hn.2 hd

theorem startOf_inj {d d' : Decl} (h : startOf d = startOf d') : d.name = d'.name := by
  have := congrArg String.toList h
  simp only [startOf, String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_inj.mp this

theorem not_decl {m : Module} (hm : Names m) {fn} (hr : Reserved fn) : m.decls.find? (·.name == fn) = none := by
  rw [List.find?_eq_none]; intro d hd e
  exact hm.decls d hd (by simp at e; rwa [e])

theorem progOf_reads (A : Arrays) {m : Module} (hm : Names m) : ReadsBytes A (progOf A m) :=
  ⟨not_decl hm (.inr (.inl (by simp [readOps]))), fun _ _ _ h => .inr (.inr (.inr (.inr ⟨rfl, h⟩)))⟩

theorem start_ext {A} {m : Module} (hm : Names m) {d} (hd : d ∈ m.decls) {args h Q} (hs : startRule A d args h Q) :
    ext A m.decls (startOf d) args h Q :=
  .inr <| .inl ⟨startOf_ne d, d, hd, rfl, fun d' hd' e => by
    have a := find_decl hm.once hd
    rw [startOf_inj e, find_decl hm.once hd'] at a; exact Option.some.inj a, hs⟩

/-! ## Safe entry and exit -/

/-- Heap and variables at the entry of `f`: no thread is running, and every reference is live. -/
structure Entry (env : VarEnv) (h : Heap) : Prop where
  inv : Inv h
  quiet : NoRec h
  vars : ∀ x ∈ env, valWellFormed h x.2 = true

/-! ## Cells up to order -/

abbrev Cells := List (Addr × HeapObj)

theorem mem_lookup {h : Heap} (hi : Inv h) {a o} (hm : (a, o) ∈ h.cells) (ho : o.rc ≥ 1) : h.lookup? a = some o := by
  unfold Heap.lookup?
  cases hf : h.cells.find? (·.1 == a) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hm) (by simp)
  | some x =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    obtain ⟨b, o'⟩ := x
    simp only [beq_iff_eq] at h2; subst h2
    cases once hi.cellsOnce hm h1
    simp [ho]

theorem nodup_of {h : Heap} (hi : Inv h) {l : Cells} (hp : h.cells.Perm l) : (l.map (·.1)).Nodup :=
  (hp.map _).nodup_iff.mp hi.cellsOnce

theorem filter_out {l : Cells} {a} (hn : a ∉ l.map (·.1)) : l.filter (·.1 != a) = l := by
  apply List.filter_eq_self.mpr
  intro x hx
  have : x.1 ≠ a := fun e => hn (e ▸ List.mem_map_of_mem hx)
  simpa using this

/-- Removing the cell at `a`. -/
theorem perm_erase {h : Heap} (hi : Inv h) {a o} {R : Cells} (hp : h.cells.Perm ((a, o) :: R)) :
    (h.eraseCell a).cells.Perm R := by
  have hn := nodup_of hi hp
  rw [List.map_cons, List.nodup_cons] at hn
  have := hp.filter (·.1 != a)
  rwa [List.filter_cons_of_neg (by simp), filter_out hn.1] at this

theorem perm_write {h : Heap} (hi : Inv h) {a o o'} {R : Cells} (hp : h.cells.Perm ((a, o) :: R)) :
    (h.writeCell a o').cells.Perm ((a, o') :: R) :=
  (perm_erase hi hp).cons _

/-- Writing a new cell. -/
theorem perm_new {h : Heap} {a o} {R : Cells} (hp : h.cells.Perm R) (hn : a ∉ addrs h) :
    (h.writeCell a o).cells.Perm ((a, o) :: R) := by
  have : h.cells.filter (·.1 != a) = h.cells := filter_out hn
  show List.Perm ((a, o) :: h.cells.filter (·.1 != a)) _
  rw [this]; exact hp.cons _

theorem next_new {h : Heap} (hi : Inv h) : h.nextAddr ∉ addrs h := fun x => Nat.lt_irrefl _ (hi.freshC _ x)

theorem alloc_step {h : Heap} (hi : Inv h) {R : Cells} (hp : h.cells.Perm R) (sc) :
    ∃ h', heapAlloc h 0 [] sc = some (.ptr h.nextAddr, h') ∧ Inv h' ∧
      h'.cells.Perm ((h.nextAddr, argsObj sc) :: R) := by
  refine ⟨_, rfl, (inv_alloc (h := h) (tag := 0) (objs := []) (sc := sc) rfl hi).1, ?_⟩
  exact perm_new hp (next_new hi)

theorem free_step {h : Heap} (hi : Inv h) {a o} {R : Cells} (hp : h.cells.Perm ((a, o) :: R))
    (hr : o.rc = 1) (ho : o.objs = []) :
    ∃ h', heapRcDec h (.ptr a) 1 = some h' ∧ Inv h' ∧ h'.cells.Perm R := by
  have hm : (a, o) ∈ h.cells := hp.mem_iff.mpr List.mem_cons_self
  have hl := mem_lookup hi hm (by omega)
  have he : heapRcDec h (.ptr a) 1 = some (h.eraseCell a) := by
    have : h.cells.length = R.length + 1 := by rw [hp.length_eq]; rfl
    simp [heapRcDec, this, heapRcDecAux, hl, hr, ho, heapRcDecList]
  exact ⟨_, he, ((keeps_dec _).1 _ _ _ _ he hi).inv, perm_erase hi hp⟩

theorem start_perm {h : Heap} (hi : Inv h) {c a oc oa sc r} {R : Cells}
    (hp : h.cells.Perm ((c, oc) :: (a, oa) :: R)) : (started h c a sc r).cells.Perm ((h.nextAddr, rec c a sc r) :: R) := by
  have hn := nodup_of hi hp
  have h1 := perm_erase hi hp
  have hn2 : a ∉ R.map (·.1) := by simp only [List.map_cons, List.nodup_cons] at hn; exact hn.2.1
  have h2 : ((h.eraseCell c).eraseCell a).cells.Perm R := by
    have := h1.filter (·.1 != a)
    rwa [List.filter_cons_of_neg (by simp), filter_out hn2] at this
  refine perm_new (h := (h.eraseCell c).eraseCell a) h2 ?_
  intro hx
  rw [addrs_erase, addrs_erase] at hx
  exact next_new hi (List.mem_filter.mp (List.mem_filter.mp hx).1).1

theorem join_perm {h : Heap} (hi : Inv h) {p c a sc t r} {R : Cells} (hp : h.cells.Perm ((p, rec c a sc r) :: R)) :
    (joined h p c a sc t r).cells.Perm ((c, cellObj t r) :: (a, argsObj sc) :: R) := by
  have hm : (p, rec c a sc r) ∈ h.cells := hp.mem_iff.mpr List.mem_cons_self
  obtain ⟨hc, ha⟩ := rec_held hm
  have h1 := perm_erase hi hp
  have out : ∀ b ∈ held h, b ∉ addrs (h.eraseCell p) := by
    intro b hb hx; rw [addrs_erase] at hx; exact hi.apart b hb (List.mem_filter.mp hx).1
  have h2 := perm_new (o := cellObj t r) h1 (out c hc)
  have hca : a ≠ c := by
    intro e; subst e
    have n := (inv_joined hi t hm).1.cellsOnce
    have k := hi.heldOnce
    obtain ⟨l1, l2, e⟩ := List.append_of_mem (mem_recs.mpr ⟨hm, rfl⟩ : (p, rec a a sc r) ∈ recs h)
    simp only [held, e, List.flatMap_append, List.flatMap_cons] at k
    have k := (List.nodup_append.mp (List.nodup_append.mp k).2.1).1
    simp [heldBy, rec, ptrOf] at k
  have h3 := perm_new (o := argsObj sc) h2 (a := a) (by
    rw [addrs_write]; intro hx
    rcases List.mem_cons.mp hx with e | hx
    · exact hca e
    · exact out a ha (List.mem_filter.mp hx).1)
  exact h3.trans (.swap _ _ _)

/-! ## A parent with any number of chunks -/

theorem look_same (env : VarEnv) (x v) : (env.bind x v).lookup? x = some v := by
  simp [VarEnv.lookup?, VarEnv.bind]
theorem look_other {env : VarEnv} {x y v} (h : x ≠ y) : (env.bind x v).lookup? y = env.lookup? y := by
  simp only [VarEnv.lookup?, VarEnv.bind, List.find?_cons, List.find?_filter]
  have : (x == y) = false := by simpa using h
  simp only [this]; congr 2; funext z; by_cases hz : z.1 = y <;> simp [hz, Ne.symm h]

/-- The words a worker gets: n, w, its number and the words that are the same for every chunk. -/
def words (n w : UInt64) (xs : List UInt64) (k : Nat) : List (ScalarTy × BitVec 64) :=
  [(.i64, n.toBitVec), (.i64, w.toBitVec), (.i64, BitVec.ofNat 64 k)] ++ xs.map fun x => (.i64, x.toBitVec)

/-- A chunk after its start: its number, objects, status word and the cells it occupies. -/
structure St where
  k : Nat
  c : Addr
  a : Addr
  s : Val
  blk : Cells

/-- Accepted: only the record exists. Refused: both objects are back, the thread id word is arbitrary. -/
def Good (n w : UInt64) (ws : List UInt64) (g : Nat → UInt64) (env : VarEnv) (x : St) : Prop :=
  env.lookup? (V x.k 1) = some (.ptr x.c) ∧ env.lookup? (V x.k 2) = some (.ptr x.a) ∧ env.lookup? (V x.k 3) = some x.s ∧
  ((x.s = .word .i32 0#64 ∧ ∃ p, x.blk = [(p, rec x.c x.a (words n w ws x.k) (g x.k).toBitVec)]) ∨
   (∃ e t r, e ≠ 0#64 ∧ x.s = .word .i32 e ∧ x.blk = [(x.c, cellObj t r), (x.a, argsObj (words n w ws x.k))]))

theorem Good.bind {n w ws g env x y v} (hg : Good n w ws g env x) (h1 : y ≠ V x.k 1) (h2 : y ≠ V x.k 2) (h3 : y ≠ V x.k 3) :
    Good n w ws g (env.bind y v) x := by
  obtain ⟨a, b, c, r⟩ := hg
  exact ⟨by rw [look_other h1, a], by rw [look_other h2, b], by rw [look_other h3, c], r⟩

theorem V_ne {k k' i j : Nat} (h : k ≠ k') (hi : i < 10) (hj : j < 10) : V k i ≠ V k' j := by
  unfold V; omega
theorem V_ne' {k i j : Nat} (h : i ≠ j) : V k i ≠ V k j := by unfold V; omega

theorem V_big {k i j : Nat} (h : j < 10) : V k i ≠ j := by unfold V; omega

theorem branch_run {e : BitVec 64} (h2 : e ≠ 0#64) (h : Heap) (env : VarEnv) (b c : Code) :
    matchCases (.word .i32 e) h env [.litAlt (.word .i32 0) b] (some c) = some (env, c) := by
  have hz : ScalarTy.i32.clamp (ScalarTy.i32.clamp 0#64) = 0#64 := by decide
  have : (Val.word .i32 0#64 == Val.word .i32 e) = false := by
    have h0 : (0#64 == e) = false := beq_eq_false_iff_ne.mpr (Ne.symm h2)
    show (ScalarTy.i32 == ScalarTy.i32 && 0#64 == e) = false
    rw [h0, Bool.and_false]
  simp [matchCases, evalLit, Lit.normalized, hz, this]

open LeanNative.Replace (word Ty)

variable {A : Arrays} {m : Module} {d : Decl} {n w : UInt64} {ws : List UInt64} {g : Nat → UInt64}

/-- One chunk: whichever branch runs, the continuation gets the chunk's word and both objects. -/
theorem collect_one {W : Nat} (hm : Names m) (hd : d ∈ m.decls)
    (hy : ∀ k < W, ∀ a, Yields A d a (argsObj (words n w ws k)) (g k).toBitVec) {env jps h R} {x : St} {body : Code} {Q}
    (hW : x.k < W) (hg : Good n w ws g env x) (hi : Inv h) (hp : h.cells.Perm (x.blk ++ R))
    (hk : ∀ jps' h' t r0, Inv h' → h'.cells.Perm ((x.c, cellObj t r0) :: (x.a, argsObj (words n w ws x.k)) :: R) →
      OmniEval (progOf A m) (env.bind (V x.k 4) (word (g x.k))) jps' h' body Q) :
    OmniEval (progOf A m) env jps h (.jp x.k [{ id := V x.k 4, ty := i64 }] body <|
      .cases (V x.k 3) [.litAlt (.word .i32 0)
        (.call (V x.k 6) i32 "thread_join" [V x.k 1] <| .letOp (V x.k 7) i64 (.projScalar 8 .i64) [V x.k 1] <| .jmp x.k [V x.k 7])]
      (some (.call (V x.k 8) i64 d.name [V x.k 2] <| .jmp x.k [V x.k 8]))) Q := by
  obtain ⟨h1, h2, h3, ⟨hs, p, hb⟩ | ⟨e, t, r1, he, hs, hb⟩⟩ := hg
  · rw [hb] at hp
    have hmem : (p, rec x.c x.a (words n w ws x.k) (g x.k).toBitVec) ∈ h.cells := hp.mem_iff.mpr List.mem_cons_self
    refine .jp (.cases h3 (by rw [hs]; rfl) ?_)
    refine .callExtern (argVals := [.ptr x.c])
      (Qmid := fun v h' => ∃ t, v = .word .i32 0#64 ∧ h' = joined h p x.c x.a (words n w ws x.k) t (g x.k).toBitVec)
      (by simp [h1]) (not_decl hm (.inl rfl)) (.inl ⟨rfl, x.c, p, x.a, _, (g x.k).toBitVec, rfl, hi, hmem, fun t => ⟨t, rfl, rfl⟩⟩) ?_
    rintro _ _ ⟨t, rfl, rfl⟩
    have i' := (inv_joined hi t hmem).1
    have p' := join_perm (t := t) hi hp
    have hl := mem_lookup i' (p'.mem_iff.mpr List.mem_cons_self) (Nat.le_refl 1)
    refine .letOp (argVals := [.ptr x.c]) (v := word (g x.k)) ?_ ?_ ?_
    · simp [look_other (V_ne' (k := x.k) (i := 6) (j := 1) (by decide)), h1]
    · simp [evalPrimOp, hl, word, cellObj, lookupScalarAtByte?, ScalarTy.byteSize]
    · exact .jmp (argVals := [word (g x.k)]) (by simp [look_same]) (by simp [JPEntry.id]; exact ⟨rfl, rfl, rfl⟩) rfl (hk _ _ t _ i' p')
  · rw [hb] at hp
    have hma : (x.a, argsObj (words n w ws x.k)) ∈ h.cells := hp.mem_iff.mpr (by simp)
    have hl := mem_lookup hi hma (Nat.le_refl 1)
    refine .jp (.cases h3 (by rw [hs]; exact branch_run he _ _ _ _) ?_)
    obtain ⟨cenv, hbind, hev⟩ := (hy x.k hW x.a).anyHeap (Nat.le_refl 1) (progOf_reads A hm) hl rfl rfl rfl
    refine .callInternal (argVals := [.ptr x.a]) (by simp [h2]) (find_decl hm.once hd) hbind hev ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .jmp (argVals := [word (g x.k)]) (by simp [look_same]; rfl) (by simp [JPEntry.id]; exact ⟨rfl, rfl, rfl⟩) rfl (hk _ _ t r1 hi hp)

/-- The accumulator after chunk `k`, from its result `r` and the accumulator before it. -/
def joinWord (p : Plan) (W : Nat) (n w : UInt64) (k : Nat) (r s : UInt64) : UInt64 :=
  (p.join (chunkLenExp W k)).eval [.u64 n, .u64 w] r s

/-- What the function returns for the last accumulator. -/
def Plan.out (p : Plan) (s : UInt64) : Val :=
  match p.ret with
  | .scalar .i64 => word (p.finish.eval [] 0 s)
  | .scalar t => .word t (t.clamp (p.finish.eval [] 0 s).toBitVec)
  | _ => .unit

theorem ret_cases (p : Plan) : p.ret = .scalar .i64 ∨ p.ret = .scalar .i32 ∨ p.ret = .scalar .i8 := by
  cases p with
  | sum => exact .inl rfl
  | fold F => simp only [Plan.ret]; split <;> simp

/-- The end of the function, for a last accumulator in the variable `s`. -/
theorem finish_ok {P : ProgEnv} {p : Plan} (hw : p.finish.wf [] false true = true) (_ : p.finish.fresh < 249)
    {c : Nat} {env jps h Q} {s iv : Nat} {acc : UInt64} (hs : env.lookup? s = some (word acc)) (hc : s < c ∨ c + p.finish.fresh ≤ s)
    (hq : Q (p.out acc) h) : OmniEval P env jps h (p.finish.code iv s c p.fin) Q := by
  refine LeanNative.Replace.code_run (ps := []) (vs := []) (base := fun _ => 0) (ai := false) (aa := true) (i := 0) (a := acc)
    (fun p hp => by simp at hp) (c + p.finish.fresh) p.finish (· = s) c _ env hw
    (LeanNative.Replace.Exp.runs_scalar (by simp) _ hw) (by rintro _ rfl; exact hc) (Nat.le_refl _)
    ⟨fun p hp => by simp at hp, nofun, fun _ => ⟨rfl, hs⟩, fun p hp => by simp at hp⟩ fun env' v c' _ _ _ hv => ?_
  rcases ret_cases p with hr | hr | hr
  · simp only [Plan.fin, Plan.out, hr] at hq ⊢; exact .ret hv rfl hq
  all_goals
    simp only [Plan.fin, Plan.out, hr] at hq ⊢
    refine .letOp (argVals := [word _]) (by simp [hv]; rfl) ?_ (.ret (look_same _ _ _) rfl hq)
    simp [evalPrimOp, word, ScalarTy.bits]

structure Base (p : Plan) (n w : UInt64) (ws : List UInt64) (env : VarEnv) : Prop where
  n : env.lookup? 0 = some (word n)
  w : env.lookup? 1 = some (word w)
  x : (extraVars p).mapM env.lookup? = some (ws.map word)

theorem extraVars_lt (p : Plan) : ∀ x : Nat, x ∈ extraVars p → x < 256 := by cases p <;> simp [extraVars]

theorem mapM_same {f g : VarId → Option Val} : ∀ {l : List VarId}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (by simp), mapM_same fun y hy => h y (by simp [hy])]

theorem Base.of_same {p env env'} (hb : Base p n w ws env) (h : ∀ x : Nat, x < 256 → env'.lookup? x = env.lookup? x) :
    Base p n w ws env' :=
  ⟨(h 0 (by decide)).trans hb.n, (h 1 (by decide)).trans hb.w,
    (mapM_same fun x hx => h x (extraVars_lt p x hx)).trans hb.x⟩

theorem Base.bind {p env k i v} (hb : Base p n w ws env) : Base p n w ws (env.bind (V k i) v) :=
  hb.of_same fun x hx => look_other (Nat.ne_of_gt (Nat.lt_of_lt_of_le hx (show 256 ≤ 256 * (k + 1) + i by omega)))

theorem collect_ok {p : Plan} {W : Nat} (hf : p.finish.wf [] false true = true) (hff : p.finish.fresh < 249)
    (hj : ∀ k < W, (p.join (chunkLenExp W k)).wf [.u64, .u64] true true = true ∧ (p.join (chunkLenExp W k)).fresh ≤ 247)
    (hm : Names m) (hd : d ∈ m.decls)
    (hy : ∀ k < W, ∀ a, Yields A d a (argsObj (words n w ws k)) (g k).toBitVec) {R : Cells} :
    ∀ (xs : List St) {env jps h} {s : Nat} {acc}, (xs.map (·.k)).Pairwise (· < ·) → (∀ x ∈ xs, x.k < W) →
      (∀ x ∈ xs, Good n w ws g env x) → Base p n w ws env →
      env.lookup? s = some (word acc) → (s < 7 ∨ 256 ≤ s) → (∀ x ∈ xs, s < V x.k 0) → Inv h → h.cells.Perm (xs.flatMap (·.blk) ++ R) →
      OmniEval (progOf A m) env jps h (collectAll p d W (xs.map (·.k)) s)
        (fun v h' => v = p.out (xs.foldl (fun z x => joinWord p W n w x.k (g x.k) z) acc) ∧ Inv h' ∧ h'.cells.Perm R)
  | [], env, jps, h, s, acc, _, _, _, _, hs, hs7, _, hi, hp => finish_ok hf hff hs (by omega) ⟨rfl, hi, hp⟩
  | x :: xs, env, jps, h, s, acc, hn, hW, hg, hb, hs, hs7, hsx, hi, hp => by
    rw [List.map_cons, List.pairwise_cons] at hn
    have gx := hg x List.mem_cons_self
    refine collect_one hm hd hy (hW x List.mem_cons_self) gx hi (by simpa [List.flatMap_cons, List.append_assoc] using hp) ?_
    intro jps' h1 t r0 i1 p1
    obtain ⟨h2, e2, i2, p2⟩ := free_step i1 p1 rfl rfl
    obtain ⟨h3, e3, i3, p3⟩ := free_step i2 p2 rfl rfl
    refine .rcDec (by rw [look_other (V_ne' (by decide))]; exact gx.1) e2 ?_
    refine .rcDec (by rw [look_other (V_ne' (by decide))]; exact gx.2.1) e3 ?_
    obtain ⟨jw, jf⟩ := hj x.k (hW x List.mem_cons_self)
    have s0 : s < 256 * (x.k + 1) + 0 := hsx x List.mem_cons_self
    have hb1 := hb.bind (k := x.k) (i := 4) (v := word (g x.k))
    have two : ∀ {q : Nat} {t : Ty}, [Ty.u64, Ty.u64][q]? = some t → t = .u64 := fun h => by
      have := List.mem_of_getElem? h; simpa using this
    have sc : ∀ t ∈ [Ty.u64, Ty.u64], t = Ty.u64 := by simp
    refine LeanNative.Replace.code_run (ps := [.u64, .u64]) (vs := [.u64 n, .u64 w]) (base := fun _ => 0) (ai := true) (aa := true)
      (i := g x.k) (a := acc) (LeanNative.Replace.reads_scalar sc) (V (x.k + 1) 0) _ (fun y => y < 2 ∨ y = s ∨ y = V x.k 4) (V x.k 9) _ _
      jw (LeanNative.Replace.Exp.runs_scalar sc _ jw) (fun y hy => .inl (show (y : Nat) < 256 * (x.k + 1) + 9 by
        rcases hy with hy | hy | hy
        · exact Nat.lt_of_lt_of_le hy (by omega)
        · rw [hy]; omega
        · rw [hy]; unfold V; omega)) (by
        have := jf; show 256 * (x.k + 1) + 9 + (p.join (chunkLenExp W x.k)).fresh ≤ 256 * (x.k + 1 + 1) + 0; omega)
      ⟨fun q hq => ?_, fun _ => ⟨.inr (.inr rfl), look_same _ _ _⟩, fun _ => ⟨.inr (.inl rfl), ?_⟩, fun q hq => by cases two hq⟩
      fun env' v c' hc he hv hl => ?_
    · have : q < 2 := (List.getElem?_eq_some_iff.mp hq).1
      refine ⟨.inl this, ?_⟩
      match q, this with
      | 0, _ => exact hb1.n
      | 1, _ => exact hb1.w
    · exact (look_other (Nat.ne_of_gt (show s < V x.k 4 by unfold V; omega))).trans hs
    have lt : ∀ y ∈ xs, x.k < y.k := fun y hy' => hn.1 _ (List.mem_map_of_mem hy')
    refine collect_ok hf hff hj hm hd hy xs hn.2 (fun y hy => hW y (List.mem_cons_of_mem _ hy)) ?_
      (hb1.of_same fun z hz => he z (.inl (by unfold V; omega))) hl ?_ ?_ i3 p3
    · intro y hy'
      have ne := Nat.ne_of_lt (lt y hy')
      obtain ⟨a, b, c, r⟩ := (hg y (List.mem_cons_of_mem _ hy')).bind (v := word (g x.k)) (V_ne ne (by decide) (by decide))
        (V_ne ne (by decide) (by decide)) (V_ne ne (by decide) (by decide)) (y := V x.k 4)
      have far : ∀ i, V (x.k + 1) 0 ≤ V y.k i := fun i => by have := lt y hy'; unfold V; omega
      exact ⟨(he _ (.inr (far _))).trans a, (he _ (.inr (far _))).trans b, (he _ (.inr (far _))).trans c, r⟩
    · have hv : (v < 2 ∨ v = s ∨ v = 256 * (x.k + 1) + 4) ∨ (256 * (x.k + 1) + 9 ≤ v ∧ v < c') := hv
      omega
    · intro y hy'
      have l := lt y hy'
      have hv : (v < 2 ∨ v = s ∨ v = 256 * (x.k + 1) + 4) ∨ (256 * (x.k + 1) + 9 ≤ v ∧ v < c') := hv
      have hc : c' = 256 * (x.k + 1) + 9 + (p.join (chunkLenExp W x.k)).fresh := hc
      have := jf
      show v < 256 * (y.k + 1) + 0
      omega

/-- How `alloc` reads the words of an object from the variables. -/
def readWord (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) := fun (x, s) => do
  match ← env.lookup? x with
  | .word s' bv => if s == s' then some (s, s.clamp bv) else none
  | _ => none

theorem read_words {env : VarEnv} : ∀ {l : List VarId} {ws : List UInt64}, l.mapM env.lookup? = some (ws.map word) →
    (l.map (·, ScalarTy.i64)).mapM (readWord env) = some (ws.map fun x => (.i64, x.toBitVec))
  | [], ws, h => by cases ws with | nil => rfl | cons => simp at h
  | x :: l, ws, h => by
    rw [List.mapM_cons] at h
    cases hx : env.lookup? x with
    | none => rw [hx] at h; simp at h
    | some v => cases hl : l.mapM env.lookup? with
      | none => rw [hx, hl] at h; simp at h
      | some vs =>
        rw [hx, hl] at h
        cases ws with
        | nil => simp at h
        | cons w ws =>
          simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.map_cons, Option.some.injEq, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [List.map_cons, List.mapM_cons, read_words hl]
          simp [readWord, hx, word]

/-- The words of the argument object, read from the variables. -/
theorem Base.args {p env} (hb : Base p n w ws env) (k : Nat) (hk : env.lookup? (V k 0) = some (.word .i64 (BitVec.ofNat 64 k))) :
    ([(0, ScalarTy.i64), (1, .i64), (V k 0, .i64)] ++ (extraVars p).map (·, ScalarTy.i64)).mapM (readWord env) = some (words n w ws k) := by
  refine read_words (l := 0 :: 1 :: V k 0 :: extraVars p) (ws := n :: w :: UInt64.ofNat k :: ws) ?_
  simp only [List.mapM_cons, hb.n, hb.w, hk, hb.x]; rfl

theorem Base.seed {p env v} (hb : Base p n w ws env) : Base p n w ws (env.bind 2 v) := by
  refine ⟨(look_other (by decide)).trans hb.n, (look_other (by decide)).trans hb.w, (mapM_same fun x hx => look_other ?_).trans hb.x⟩
  cases p <;> simp [extraVars] at hx; subst hx; decide

theorem start_ok {W : Nat} {p : Plan} {s0 : UInt64} (hm : Names m) (hd : d ∈ m.decls) (hy : ∀ k < W, ∀ a, Yields A d a (argsObj (words n w ws k)) (g k).toBitVec) {R : Cells} {r : Code} {Q} :
    ∀ (ks : List Nat) (xs : List St) {env jps h}, (∀ k ∈ ks, k < W) → (xs.map (·.k) ++ ks).Nodup → (∀ x ∈ xs, Good n w ws g env x) →
      Base p n w ws env → env.lookup? 2 = some (word s0) → Inv h → h.cells.Perm (xs.flatMap (·.blk) ++ R) →
      (∀ (ys : List St) env' h', ys.map (·.k) = xs.map (·.k) ++ ks → (∀ x ∈ ys, Good n w ws g env' x) → Base p n w ws env' → env'.lookup? 2 = some (word s0) →
        Inv h' → h'.cells.Perm (ys.flatMap (·.blk) ++ R) → OmniEval (progOf A m) env' jps h' r Q) →
      OmniEval (progOf A m) env jps h (startAll d (extraVars p) ks r) Q
  | [], xs, env, jps, h, _, _, hg, hb, h2, hi, hp, hk => hk xs env h (by simp) hg hb h2 hi hp
  | k :: ks, xs, env, jps, h, hW, hn, hg, hb, hz, hi, hp, hk => by
    have ne : ∀ x ∈ xs, k ≠ x.k := by
      intro x hx e
      exact (List.nodup_append.mp hn).2.2 _ (List.mem_map_of_mem hx) k List.mem_cons_self e.symm
    have hn' : ((xs.map (·.k) ++ [k]) ++ ks).Nodup := by simpa using hn
    refine .letLit ?_
    have ez : evalLit (.word .i64 (BitVec.ofNat 64 k)) = .word .i64 (BitVec.ofNat 64 k) := by simp [evalLit]
    rw [ez]
    have b1 := hb.bind (k := k) (i := 0) (v := .word .i64 (BitVec.ofNat 64 k))
    have z1 := (look_other (y := 2) (v := .word .i64 (BitVec.ofNat 64 k)) (V_big (k := k) (i := 0) (by decide))).trans hz
    obtain ⟨h1, e1, i1, p1⟩ := alloc_step hi hp [(.i64, s0.toBitVec), (.i64, s0.toBitVec)]
    refine .alloc (objVals := []) (scPairs := [(.i64, s0.toBitVec), (.i64, s0.toBitVec)]) rfl (by simp [z1, word]) e1 ?_
    have b2 := b1.bind (k := k) (i := 1) (v := .ptr h.nextAddr)
    obtain ⟨h2, e2, i2, p2⟩ := alloc_step i1 p1 (words n w ws k)
    refine .alloc (objVals := []) (scPairs := words n w ws k) rfl ?_ e2 ?_
    · exact b2.args k (by rw [look_other (V_ne' (by decide)), look_same])
    have b3 := b2.bind (k := k) (i := 2) (v := .ptr h1.nextAddr)
    have hc := mem_lookup i2 (p2.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)) (Nat.le_refl 1)
    have ha := mem_lookup i2 (p2.mem_iff.mpr List.mem_cons_self) (Nat.le_refl 1)
    have hca : h.nextAddr ≠ h1.nextAddr := by
      have := nodup_of i2 p2
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at this
      exact Ne.symm this.1.1
    have p2' := p2.trans (.swap _ _ _)
    -- the environment after the start, for either outcome
    have fin : ∀ (s : Val) (blk : Cells) (h' : Heap),
        ((s = .word .i32 0#64 ∧ ∃ p, blk = [(p, rec h.nextAddr h1.nextAddr (words n w ws k) (g k).toBitVec)]) ∨
         (∃ e t r, e ≠ 0#64 ∧ s = .word .i32 e ∧ blk = [(h.nextAddr, cellObj t r), (h1.nextAddr, argsObj (words n w ws k))])) →
        Inv h' → h'.cells.Perm (blk ++ (xs.flatMap (·.blk) ++ R)) →
        OmniEval (progOf A m) ((((env.bind (V k 0) (.word .i64 (BitVec.ofNat 64 k))).bind (V k 1) (.ptr h.nextAddr)).bind (V k 2)
          (.ptr h1.nextAddr)).bind (V k 3) s) jps h' (startAll d (extraVars p) ks r) Q := by
      intro s blk h' hb' i' p'
      refine start_ok (s0 := s0) hm hd hy (R := R) ks (xs ++ [⟨k, h.nextAddr, h1.nextAddr, s, blk⟩]) (fun j hj => hW j (List.mem_cons_of_mem _ hj)) (by simpa using hn) ?_ (b3.bind) ?_ i' ?_ ?_
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have q := ne x hx
          have f : ∀ {i j : Nat}, i < 10 → j < 10 → V k i ≠ V x.k j := fun a b => V_ne q a b
          exact ((((hg x hx).bind (f (by decide) (by decide)) (f (by decide) (by decide)) (f (by decide) (by decide))).bind
            (f (by decide) (by decide)) (f (by decide) (by decide)) (f (by decide) (by decide))).bind
            (f (by decide) (by decide)) (f (by decide) (by decide)) (f (by decide) (by decide))).bind
            (f (by decide) (by decide)) (f (by decide) (by decide)) (f (by decide) (by decide))
        · obtain rfl := List.mem_singleton.mp hx
          refine ⟨?_, ?_, look_same _ _ _, hb'⟩
          · rw [look_other (V_ne' (by decide)), look_other (V_ne' (by decide)), look_same]
          · rw [look_other (V_ne' (by decide)), look_same]
      · rw [look_other (V_big (by decide)), look_other (V_big (by decide)), look_other (V_big (by decide))]; exact z1
      · refine p'.trans ?_
        rw [List.flatMap_append, List.append_assoc, ← List.append_assoc blk]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      · intro ys env' h'' e1 e2 e3 e4 e5 e6
        exact hk ys env' h'' (by simpa using e1) e2 e3 e4 e5 e6
    refine .callExtern (argVals := [.ptr h.nextAddr, .ptr h1.nextAddr])
      (Qmid := fun v h' => (∃ e t, e ≠ 0#64 ∧ v = .word .i32 e ∧ h' = h2.writeCell h.nextAddr (cellObj t s0.toBitVec)) ∨
        (v = .word .i32 0#64 ∧ h' = started h2 h.nextAddr h1.nextAddr (words n w ws k) (g k).toBitVec)) ?_ (not_decl hm (.inr (.inr ⟨_, rfl⟩))) ?_ ?_
    · simp [look_other (V_ne' (k := k) (i := 2) (j := 1) (by decide)), look_same]
    · exact start_ext hm hd ⟨_, _, _, _, words n w ws k, (g k).toBitVec, rfl, hca, i2, hc, ha, hy k (hW k List.mem_cons_self) _,
        fun e t _ h0 => .inl ⟨e, t, h0, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
    · rintro v h' (⟨e, t, h0, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact fin _ _ _ (.inr ⟨e, t, _, h0, rfl, rfl⟩) (keeps_write i2 hc (Nat.le_refl 1)).inv (perm_write i2 p2')
      · exact fin _ _ _ (.inl ⟨rfl, _, rfl⟩) (inv_started i2 _ _ hca hc ha).1 (start_perm i2 p2')

/-- All chunks joined in order, from the seed. -/
def total (p : Plan) (n w : UInt64) (g : Nat → UInt64) (W : Nat) : UInt64 :=
  (List.range W).foldl (fun s k => joinWord p W n w k (g k) s) (UInt64.ofNat p.seed)

theorem codeOk_iff {p : Plan} {W} (h : codeOk p W = true) : p.finish.wf [] false true = true ∧
    ∀ k < W, (p.join (chunkLenExp W k)).wf [.u64, .u64] true true = true ∧ (p.join (chunkLenExp W k)).fresh ≤ 247 := by
  simp only [codeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

/-- Any number of chunks, every pattern of accepted and refused starts: the result is the chunks joined
    in order, every object the parent made is gone, the rest of the heap is as before, no thread is left. -/
theorem chunks_ok {p : Plan} {W : Nat} (hc : codeOk p W = true) (hff : p.finish.fresh < 249) (hm : Names m) (hd : d ∈ m.decls)
    (hy : ∀ k < W, ∀ a, Yields A d a (argsObj (words n w ws k)) (g k).toBitVec) {env h} (he : Entry env h) (hb : Base p n w ws env) :
    OmniEval (progOf A m) env [] h (chunks p d W)
      (fun v h' => (v = p.out (total p n w g W) ∧ h'.cells.Perm h.cells) ∧ Inv h' ∧ NoRec h') := by
  obtain ⟨hf, hj⟩ := codeOk_iff hc
  refine .letLit ?_
  have ez : evalLit (.word .i64 (BitVec.ofNat 64 p.seed)) = word (UInt64.ofNat p.seed) := by simp [evalLit, word]; rfl
  rw [ez]
  refine start_ok hm hd hy (R := h.cells) (s0 := UInt64.ofNat p.seed) (List.range W) [] (fun _ h => List.mem_range.mp h) (by simpa using List.nodup_range) (by simp)
    ?_ (look_same _ _ _) he.inv (.refl _) ?_
  · exact hb.seed
  intro ys env' h' hk hg hb' hz' hi' hp'
  simp only [List.map_nil, List.nil_append] at hk
  rw [← hk]
  have lt : ∀ y ∈ ys, y.k < W := fun y hy => by
    have := List.mem_map_of_mem (f := (·.k)) hy; rw [hk] at this; exact List.mem_range.mp this
  refine (collect_ok hf hff hj hm hd hy ys (by rw [hk]; exact List.pairwise_lt_range) lt hg hb' hz' (.inl (by decide))
    (fun _ _ => by unfold V; omega) hi' hp').mono ?_
  rintro v k ⟨rfl, i, p⟩
  refine ⟨⟨?_, p⟩, i, ?_⟩
  · rw [total, ← hk, List.foldl_map]
  · have := p.filter isRec
    have q : recs h = [] := he.quiet
    unfold recs at q; rw [q] at this
    exact this.eq_nil

end ThreadRules
