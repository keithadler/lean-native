import LeanNative.Roadmap.Par.ThreadRules
/-! One module for calls and threads, safe entry and exit, and a parent with any number of chunks.
Evidence for trust assessment draft 5. Not product code. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-! ## One module -/

/-- The names of the two operations. -/
def Reserved (s : String) : Prop := s = "thread_join" ∨ ∃ t, s = "thread_start:" ++ t

/-- What the checker of a module must show about its names. -/
structure Names (m : Module) : Prop where
  once : (m.decls.map (·.name)).Nodup
  decls : ∀ d ∈ m.decls, ¬ Reserved d.name
  sigs : ∀ s ∈ m.externSigs, ¬ Reserved s.1
  consts : ∀ c ∈ m.constReads, ¬ Reserved c.1

/-- Calls and thread starts look the worker up in the same list. -/
def progOf (m : Module) : ProgEnv := { decls := m.decls, extCall := ext m.decls }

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

/-- What a started thread runs is what a call by the same name runs: one declaration. -/
theorem start_is_call {m : Module} (hm : Names m) {fn args h Q} (hf : fn ≠ "thread_join") (hx : ext m.decls fn args h Q) :
    ∃ d, fn = startOf d ∧ m.decls.find? (·.name == d.name) = some d ∧ startRule d args h Q := by
  rcases hx with ⟨f, _⟩ | ⟨_, d, hd, fd, _, hs⟩
  · exact (hf f).elim
  · exact ⟨d, fd, find_decl hm.once hd, hs⟩

theorem not_decl {m : Module} (hm : Names m) {fn} (hr : Reserved fn) : m.decls.find? (·.name == fn) = none := by
  rw [List.find?_eq_none]; intro d hd e
  exact hm.decls d hd (by simp at e; rwa [e])

theorem start_ext {m : Module} (hm : Names m) {d} (hd : d ∈ m.decls) {args h Q} (hs : startRule d args h Q) :
    ext m.decls (startOf d) args h Q :=
  .inr ⟨startOf_ne d, d, hd, rfl, fun d' hd' e => by
    have a := find_decl hm.once hd
    rw [startOf_inj e, find_decl hm.once hd'] at a; exact Option.some.inj a, hs⟩

/-! ## Safe entry and exit -/

/-- Heap and variables at the entry of `f`: no thread is running, and every reference is live. -/
structure Entry (env : VarEnv) (h : Heap) : Prop where
  inv : Inv h
  quiet : NoRec h
  vars : ∀ x ∈ env, valWellFormed h x.2 = true

/-- The claim about a function with threads: from a proper entry to the promised result, with no
    thread left and the invariant kept. -/
def Safe (m : Module) (c : Code) (Pre : VarEnv → Heap → Prop) (Q : VarEnv → Heap → Val → Heap → Prop) : Prop :=
  Names m ∧ ∀ env h, Entry env h → Pre env h →
    OmniEval (progOf m) env [] h c (fun v h' => Q env h v h' ∧ Inv h' ∧ NoRec h')

theorem no_first_join {h : Heap} (hq : NoRec h) {args Q} : ¬ joinRule args h Q := by
  rintro ⟨c, p, a, sc, r, _, _, hp, _⟩
  have : (p, rec c a sc r) ∈ recs h := mem_recs.mpr ⟨hp, rfl⟩
  rw [hq] at this; cases this

/-- The heap found by the reviewer Astra: it has the invariant, but its record is made up. -/
def forged : Heap := { cells := [(2, rec 0 1 [] 42)], nextAddr := 3 }

theorem forged_refused : Inv forged ∧ (∀ env, ¬ Entry env forged) := by
  constructor
  · constructor <;> simp [forged, addrs, held, recs, isRec, heldBy, rec, ptrOf]
  · intro env he; have := he.quiet; simp [NoRec, recs, isRec, forged, rec] at this

/-- The first operation on threads cannot be a join: a body that joins at once has no meaning. -/
theorem join_first_none {m : Module} (hm : Names m) {env h} (he : Entry env h) {jps dst ty args k Q} :
    ¬ OmniEval (progOf m) env jps h (.call dst ty "thread_join" args k) Q := by
  intro x
  cases x with
  | callInternal _ hd _ _ _ =>
    have := not_decl hm (.inl rfl : Reserved "thread_join")
    simp only [progOf] at hd; rw [this] at hd; cases hd
  | callExtern _ _ hx _ =>
    rcases hx with ⟨_, hj⟩ | ⟨f, _⟩
    · exact no_first_join he.quiet hj
    · exact f rfl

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

/-- Variable `i` of chunk `k`. Variables 0, 1 and 2 hold n, w and zero. -/
def V (k i : Nat) : Nat := 10 * (k + 1) + i

/-- Allocate and start every chunk in `ks`, then `r`. -/
def startAll (d : Decl) : List Nat → Code → Code
  | [], r => r
  | k :: ks, r =>
    .letLit (V k 0) i64 (.word .i64 (BitVec.ofNat 64 k)) <|
    .alloc (V k 1) 0 [] [(2, .i64), (2, .i64)] <| .alloc (V k 2) 0 [] [(0, .i64), (1, .i64), (V k 0, .i64)] <|
    .call (V k 3) i32 (startOf d) [V k 1, V k 2] <| startAll d ks r

/-- In order: join the chunk, or run it here if it was refused; free both objects; add. -/
def collectAll (d : Decl) : List Nat → VarId → Code
  | [], s => .ret s
  | k :: ks, s =>
    .jp k [{ id := V k 4, ty := i64 }]
      (.rcDec (V k 1) 1 <| .rcDec (V k 2) 1 <| .letOp (V k 5) i64 (.add .i64) [s, V k 4] <| collectAll d ks (V k 5)) <|
    .cases (V k 3) [.litAlt (.word .i32 0)
        (.call (V k 6) i32 "thread_join" [V k 1] <| .letOp (V k 7) i64 (.projScalar 8 .i64) [V k 1] <| .jmp k [V k 7])]
      (some (.call (V k 8) i64 d.name [V k 2] <| .jmp k [V k 8]))

def chunks (d : Decl) (W : Nat) : Code :=
  .letLit 2 i64 (.word .i64 0) <| startAll d (List.range W) <| collectAll d (List.range W) 2

/-- The words a worker gets: n, w and its number. -/
def words (n w : BitVec 64) (k : Nat) : List (ScalarTy × BitVec 64) := [(.i64, n), (.i64, w), (.i64, BitVec.ofNat 64 k)]

/-- A chunk after its start: its number, objects, status word and the cells it occupies. -/
structure St where
  k : Nat
  c : Addr
  a : Addr
  s : Val
  blk : Cells

/-- Accepted: only the record exists. Refused: both objects are back, the thread id word is arbitrary. -/
def Good (n w : BitVec 64) (g : Nat → BitVec 64) (env : VarEnv) (x : St) : Prop :=
  env.lookup? (V x.k 1) = some (.ptr x.c) ∧ env.lookup? (V x.k 2) = some (.ptr x.a) ∧ env.lookup? (V x.k 3) = some x.s ∧
  ((x.s = .word .i32 0#64 ∧ ∃ p, x.blk = [(p, rec x.c x.a (words n w x.k) (g x.k))]) ∨
   (∃ e t, e ≠ 0#64 ∧ x.s = .word .i32 e ∧ x.blk = [(x.c, cellObj t 0), (x.a, argsObj (words n w x.k))]))

theorem Good.bind {n w g env x y v} (hg : Good n w g env x) (h1 : y ≠ V x.k 1) (h2 : y ≠ V x.k 2) (h3 : y ≠ V x.k 3) :
    Good n w g (env.bind y v) x := by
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

variable {m : Module} {d : Decl} {n w : BitVec 64} {g : Nat → BitVec 64}

/-- One chunk: whichever branch runs, the continuation gets the chunk's word and both objects. -/
theorem collect_one (hm : Names m) (hd : d ∈ m.decls)
    (hy : ∀ k a, Yields d a (argsObj (words n w k)) (g k)) {env jps h R} {x : St} {body : Code} {Q}
    (hg : Good n w g env x) (hi : Inv h) (hp : h.cells.Perm (x.blk ++ R))
    (hk : ∀ jps' h' t r0, Inv h' → h'.cells.Perm ((x.c, cellObj t r0) :: (x.a, argsObj (words n w x.k)) :: R) →
      OmniEval (progOf m) (env.bind (V x.k 4) (.word .i64 (g x.k))) jps' h' body Q) :
    OmniEval (progOf m) env jps h (.jp x.k [{ id := V x.k 4, ty := i64 }] body <|
      .cases (V x.k 3) [.litAlt (.word .i32 0)
        (.call (V x.k 6) i32 "thread_join" [V x.k 1] <| .letOp (V x.k 7) i64 (.projScalar 8 .i64) [V x.k 1] <| .jmp x.k [V x.k 7])]
      (some (.call (V x.k 8) i64 d.name [V x.k 2] <| .jmp x.k [V x.k 8]))) Q := by
  obtain ⟨h1, h2, h3, ⟨hs, p, hb⟩ | ⟨e, t, he, hs, hb⟩⟩ := hg
  · rw [hb] at hp
    have hmem : (p, rec x.c x.a (words n w x.k) (g x.k)) ∈ h.cells := hp.mem_iff.mpr List.mem_cons_self
    refine .jp (.cases h3 (by rw [hs]; rfl) ?_)
    refine .callExtern (argVals := [.ptr x.c])
      (Qmid := fun v h' => ∃ t, v = .word .i32 0#64 ∧ h' = joined h p x.c x.a (words n w x.k) t (g x.k))
      (by simp [h1]) (not_decl hm (.inl rfl)) (.inl ⟨rfl, x.c, p, x.a, _, g x.k, rfl, hi, hmem, fun t => ⟨t, rfl, rfl⟩⟩) ?_
    rintro _ _ ⟨t, rfl, rfl⟩
    have i' := (inv_joined hi t hmem).1
    have p' := join_perm (t := t) hi hp
    have hl := mem_lookup i' (p'.mem_iff.mpr List.mem_cons_self) (Nat.le_refl 1)
    refine .letOp (argVals := [.ptr x.c]) (v := .word .i64 (g x.k)) ?_ ?_ ?_
    · simp [look_other (V_ne' (k := x.k) (i := 6) (j := 1) (by decide)), h1]
    · simp [evalPrimOp, hl, cellObj, lookupScalarAtByte?, clamp64, ScalarTy.byteSize, beq64]
    · exact .jmp (argVals := [.word .i64 (g x.k)]) (by simp [look_same]) (by simp [JPEntry.id]; exact ⟨rfl, rfl, rfl⟩) rfl (hk _ _ t _ i' p')
  · rw [hb] at hp
    have hma : (x.a, argsObj (words n w x.k)) ∈ h.cells := hp.mem_iff.mpr (by simp)
    have hl := mem_lookup hi hma (Nat.le_refl 1)
    refine .jp (.cases h3 (by rw [hs]; exact branch_run he _ _ _ _) ?_)
    obtain ⟨cenv, hbind, hev⟩ := (hy x.k x.a).anyHeap (p := progOf m) (Nat.le_refl 1) hl rfl rfl rfl
    refine .callInternal (argVals := [.ptr x.a]) (by simp [h2]) (find_decl hm.once hd) hbind hev ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .jmp (argVals := [.word .i64 (g x.k)]) (by simp [look_same]) (by simp [JPEntry.id]; exact ⟨rfl, rfl, rfl⟩) rfl (hk _ _ t 0 hi hp)

theorem collect_ok (hm : Names m) (hd : d ∈ m.decls) (hy : ∀ k a, Yields d a (argsObj (words n w k)) (g k)) {R : Cells} :
    ∀ (xs : List St) {env jps h s acc}, (xs.map (·.k)).Nodup → (∀ x ∈ xs, Good n w g env x) →
      env.lookup? s = some (.word .i64 acc) → (∀ x ∈ xs, s ≠ V x.k 4) → Inv h → h.cells.Perm (xs.flatMap (·.blk) ++ R) →
      OmniEval (progOf m) env jps h (collectAll d (xs.map (·.k)) s)
        (fun v h' => v = .word .i64 (xs.foldl (fun z x => z + g x.k) acc) ∧ Inv h' ∧ h'.cells.Perm R)
  | [], env, jps, h, s, acc, _, _, hs, _, hi, hp => .ret hs rfl ⟨rfl, hi, hp⟩
  | x :: xs, env, jps, h, s, acc, hn, hg, hs, hs4, hi, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    have gx := hg x List.mem_cons_self
    refine collect_one hm hd hy gx hi (by simpa [List.flatMap_cons, List.append_assoc] using hp) ?_
    intro jps' h1 t r0 i1 p1
    obtain ⟨h2, e2, i2, p2⟩ := free_step i1 p1 rfl rfl
    obtain ⟨h3, e3, i3, p3⟩ := free_step i2 p2 rfl rfl
    refine .rcDec (by rw [look_other (V_ne' (by decide))]; exact gx.1) e2 ?_
    refine .rcDec (by rw [look_other (V_ne' (by decide))]; exact gx.2.1) e3 ?_
    refine .letOp (argVals := [.word .i64 acc, .word .i64 (g x.k)]) (v := .word .i64 (acc + g x.k)) ?_ ?_ ?_
    · simp [look_other (Ne.symm (hs4 x List.mem_cons_self)), hs, look_same]
    · simp [evalPrimOp, clamp64, beq64]
    have ne : ∀ y ∈ xs, x.k ≠ y.k := fun y hy' e => hn.1 (e ▸ List.mem_map_of_mem hy')
    refine collect_ok hm hd hy xs hn.2 ?_ (look_same _ _ _) ?_ i3 p3
    · intro y hy'
      have := ne y hy'
      exact ((hg y (List.mem_cons_of_mem _ hy')).bind (V_ne this (by decide) (by decide)) (V_ne this (by decide) (by decide))
        (V_ne this (by decide) (by decide))).bind (V_ne this (by decide) (by decide)) (V_ne this (by decide) (by decide))
        (V_ne this (by decide) (by decide))
    · exact fun y hy' => V_ne (ne y hy') (by decide) (by decide)

structure Base (n w : BitVec 64) (env : VarEnv) : Prop where
  n : env.lookup? 0 = some (.word .i64 n)
  w : env.lookup? 1 = some (.word .i64 w)
  z : env.lookup? 2 = some (.word .i64 0)

theorem Base.bind {env k i v} (hb : Base n w env) : Base n w (env.bind (V k i) v) := by
  constructor <;> rw [look_other (V_big (by decide))]
  · exact hb.n
  · exact hb.w
  · exact hb.z

theorem start_ok (hm : Names m) (hd : d ∈ m.decls) (hy : ∀ k a, Yields d a (argsObj (words n w k)) (g k)) {R : Cells} {r : Code} {Q} :
    ∀ (ks : List Nat) (xs : List St) {env jps h}, (xs.map (·.k) ++ ks).Nodup → (∀ x ∈ xs, Good n w g env x) →
      Base n w env → Inv h → h.cells.Perm (xs.flatMap (·.blk) ++ R) →
      (∀ (ys : List St) env' h', ys.map (·.k) = xs.map (·.k) ++ ks → (∀ x ∈ ys, Good n w g env' x) → Base n w env' →
        Inv h' → h'.cells.Perm (ys.flatMap (·.blk) ++ R) → OmniEval (progOf m) env' jps h' r Q) →
      OmniEval (progOf m) env jps h (startAll d ks r) Q
  | [], xs, env, jps, h, _, hg, hb, hi, hp, hk => hk xs env h (by simp) hg hb hi hp
  | k :: ks, xs, env, jps, h, hn, hg, hb, hi, hp, hk => by
    have ne : ∀ x ∈ xs, k ≠ x.k := by
      intro x hx e
      exact (List.nodup_append.mp hn).2.2 _ (List.mem_map_of_mem hx) k List.mem_cons_self e.symm
    have hn' : ((xs.map (·.k) ++ [k]) ++ ks).Nodup := by simpa using hn
    refine .letLit ?_
    have ez : evalLit (.word .i64 (BitVec.ofNat 64 k)) = .word .i64 (BitVec.ofNat 64 k) := by simp [evalLit, clamp64]
    rw [ez]
    have b1 := hb.bind (k := k) (i := 0) (v := .word .i64 (BitVec.ofNat 64 k))
    obtain ⟨h1, e1, i1, p1⟩ := alloc_step hi hp [(.i64, 0), (.i64, 0)]
    refine .alloc (objVals := []) (scPairs := [(.i64, 0), (.i64, 0)]) rfl (by simp [b1.z, clamp64, beq64]) e1 ?_
    have b2 := b1.bind (k := k) (i := 1) (v := .ptr h.nextAddr)
    obtain ⟨h2, e2, i2, p2⟩ := alloc_step i1 p1 (words n w k)
    refine .alloc (objVals := []) (scPairs := words n w k) rfl ?_ e2 ?_
    · simp [b2.n, b2.w, look_other (V_ne' (k := k) (i := 1) (j := 0) (by decide)), look_same, clamp64, beq64, words]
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
        ((s = .word .i32 0#64 ∧ ∃ p, blk = [(p, rec h.nextAddr h1.nextAddr (words n w k) (g k))]) ∨
         (∃ e t, e ≠ 0#64 ∧ s = .word .i32 e ∧ blk = [(h.nextAddr, cellObj t 0), (h1.nextAddr, argsObj (words n w k))])) →
        Inv h' → h'.cells.Perm (blk ++ (xs.flatMap (·.blk) ++ R)) →
        OmniEval (progOf m) ((((env.bind (V k 0) (.word .i64 (BitVec.ofNat 64 k))).bind (V k 1) (.ptr h.nextAddr)).bind (V k 2)
          (.ptr h1.nextAddr)).bind (V k 3) s) jps h' (startAll d ks r) Q := by
      intro s blk h' hb' i' p'
      refine start_ok hm hd hy (R := R) ks (xs ++ [⟨k, h.nextAddr, h1.nextAddr, s, blk⟩]) (by simpa using hn) ?_ (b3.bind) i' ?_ ?_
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
      · refine p'.trans ?_
        rw [List.flatMap_append, List.append_assoc, ← List.append_assoc blk]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      · intro ys env' h'' e1 e2 e3 e4 e5
        exact hk ys env' h'' (by simpa using e1) e2 e3 e4 e5
    refine .callExtern (argVals := [.ptr h.nextAddr, .ptr h1.nextAddr])
      (Qmid := fun v h' => (∃ e t, e ≠ 0#64 ∧ v = .word .i32 e ∧ h' = h2.writeCell h.nextAddr (cellObj t 0)) ∨
        (v = .word .i32 0#64 ∧ h' = started h2 h.nextAddr h1.nextAddr (words n w k) (g k))) ?_ (not_decl hm (.inr ⟨_, rfl⟩)) ?_ ?_
    · simp [look_other (V_ne' (k := k) (i := 2) (j := 1) (by decide)), look_same]
    · exact start_ext hm hd ⟨_, _, 0, 0, words n w k, g k, rfl, hca, i2, hc, ha, hy k _,
        fun e t _ h0 => .inl ⟨e, t, h0, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
    · rintro v h' (⟨e, t, h0, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact fin _ _ _ (.inr ⟨e, t, h0, rfl, rfl⟩) (keeps_write i2 hc (Nat.le_refl 1)).inv (perm_write i2 p2')
      · exact fin _ _ _ (.inl ⟨rfl, _, rfl⟩) (inv_started i2 _ _ hca hc ha).1 (start_perm i2 p2')

/-- The sum of the chunks, in order. -/
def total (g : Nat → BitVec 64) (W : Nat) : BitVec 64 := (List.range W).foldl (fun z k => z + g k) 0

/-- Any number of chunks, every pattern of accepted and refused starts: the result is the sum of the
    chunks, every object the parent made is gone, the rest of the heap is as before, no thread is left. -/
theorem chunks_ok (hm : Names m) (hd : d ∈ m.decls) (hy : ∀ k a, Yields d a (argsObj (words n w k)) (g k)) (W : Nat)
    {env h} (he : Entry env h) (h0 : env.lookup? 0 = some (.word .i64 n)) (h1 : env.lookup? 1 = some (.word .i64 w)) :
    OmniEval (progOf m) env [] h (chunks d W)
      (fun v h' => (v = .word .i64 (total g W) ∧ h'.cells.Perm h.cells) ∧ Inv h' ∧ NoRec h') := by
  refine .letLit ?_
  have ez : evalLit (.word .i64 0) = .word .i64 0 := by decide
  rw [ez]
  have hb : Base n w (env.bind 2 (.word .i64 0)) :=
    ⟨by rw [look_other (by decide), h0], by rw [look_other (by decide), h1], look_same _ _ _⟩
  refine start_ok hm hd hy (R := h.cells) (List.range W) [] (by simpa using List.nodup_range) (by simp) hb he.inv (.refl _) ?_
  intro ys env' h' hk hg hb' hi' hp'
  simp only [List.map_nil, List.nil_append] at hk
  rw [← hk]
  refine (collect_ok hm hd hy ys (by rw [hk]; exact List.nodup_range) hg hb'.z (fun _ _ => (V_big (by decide)).symm) hi' hp').mono ?_
  rintro v k ⟨rfl, i, p⟩
  refine ⟨⟨?_, p⟩, i, ?_⟩
  · rw [total, ← hk, List.foldl_map]
  · have := p.filter isRec
    have q : recs h = [] := he.quiet
    unfold recs at q; rw [q] at this
    exact this.eq_nil

/-! ## The premises can be met -/

/-- A worker that uses all three of its words: `(n + k) * w`. -/
def demoBody : Code :=
  .letOp 1 i64 (.projScalar 0 .i64) [0] <| .letOp 2 i64 (.projScalar 8 .i64) [0] <| .letOp 3 i64 (.projScalar 16 .i64) [0] <|
  .letOp 4 i64 (.add .i64) [1, 3] <| .letOp 5 i64 (.mul .i64) [4, 2] <| .ret 5
def demo : Decl := { name := "f__par_worker", params := [{ id := 0, ty := .obj, borrow := true }], retTy := i64, body := demoBody }

def demoModule : Module := { moduleName := "Demo", decls := [demo] }

theorem demo_names : Names demoModule := by
  refine ⟨by decide, ?_, by simp [demoModule], by simp [demoModule]⟩
  intro d hd
  simp only [demoModule, List.mem_singleton] at hd; subst hd
  rintro (e | ⟨t, e⟩)
  · exact absurd e (by decide)
  · have := congrArg (fun s => s.toList.take 1) e
    simp [demo, String.toList_append] at this

theorem demo_yields (n w : BitVec 64) (k : Nat) (a : Addr) :
    Yields demo a (argsObj (words n w k)) ((n + BitVec.ofNat 64 k) * w) := by
  refine ⟨(by decide : workerOk 3 demo = true), [(0, .ptr a)], rfl, ?_⟩
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 n) rfl ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, words, lookupScalarAtByte?, clamp64, beq64]
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 w) rfl ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, words, lookupScalarAtByte?, clamp64, ScalarTy.byteSize, beq64]
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 (BitVec.ofNat 64 k)) rfl ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, words, lookupScalarAtByte?, clamp64, ScalarTy.byteSize, beq64]
  refine .letOp (argVals := [.word .i64 n, .word .i64 (BitVec.ofNat 64 k)]) (v := .word .i64 (n + BitVec.ofNat 64 k)) rfl ?_ ?_
  · simp [evalPrimOp, clamp64, beq64]
  refine .letOp (argVals := [.word .i64 (n + BitVec.ofNat 64 k), .word .i64 w]) (v := .word .i64 ((n + BitVec.ofNat 64 k) * w)) rfl ?_ ?_
  · simp [evalPrimOp, clamp64, beq64]
  exact .ret rfl rfl rfl

/-- The whole claim for one module, for every number of chunks. -/
theorem demo_safe (W : Nat) (n w : BitVec 64) :
    Safe demoModule (chunks demo W) (fun env _ => env.lookup? 0 = some (.word .i64 n) ∧ env.lookup? 1 = some (.word .i64 w))
      (fun _ h v h' => v = .word .i64 (total (fun k => (n + BitVec.ofNat 64 k) * w) W) ∧ h'.cells.Perm h.cells) :=
  ⟨demo_names, fun _ _ he hp => chunks_ok demo_names (by simp [demoModule]) (demo_yields n w) W he hp.1 hp.2⟩

theorem entry_exists (n w : BitVec 64) : Entry [(0, .word .i64 n), (1, .word .i64 w)] {} := by
  constructor
  · constructor <;> simp [addrs, held, recs]
  · rfl
  · simp [valWellFormed]

#print axioms start_is_call
#print axioms forged_refused
#print axioms join_first_none
#print axioms chunks_ok
#print axioms demo_safe
#print axioms entry_exists
end ThreadRules
