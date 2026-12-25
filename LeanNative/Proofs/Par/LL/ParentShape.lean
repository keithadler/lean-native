import LeanNative.Proofs.Par.LL.ParentCode

/-!
# The parent function of an accepted module is the block list `parentBlocks`
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (Exp)

/-- Only registers, variables and external names differ. -/
structure Off (st st' : LowerState) : Prop where
  jps : st'.allJps = st.allJps
  blocks : st'.blocks = st.blocks
  blk : st'.nextBlk = st.nextBlk
  uid : st'.nextJpUid = st.nextJpUid
  arm : st'.armCountdown = st.armCountdown
  watch : st'.countdownUid = st.countdownUid
  fast : st'.fastArmUid = st.fastArmUid

theorem V_lt {j a i : Nat} (h : j < i) (ha : a < 10) : V j a < 256 * (i + 1) := by
  have : 256 * (j + 1) + a < 256 * (i + 1) := by omega
  exact this
theorem lt_V {j a x : Nat} (h : x < 256 * (j + 1)) : x ≠ V j a := by
  have : x ≠ 256 * (j + 1) + a := by omega
  exact this

theorem start_code (d : Decl) {ty : LLVMType} {lbl : BlockLabel} {phis : List PhiNode} {nO wO zO : Operand} {r : Code} {s : LowerState} :
    ∀ (n i : Nat) {acc : List LLVMInstr} {st : LowerState} {F : Nat}, st.nextTmp = 3 + 3 * i →
    st.lookupVar? 0 = some (i64, nO) → st.lookupVar? 1 = some (i64, wO) → st.lookupVar? 2 = some (i64, zO) →
    lowerCodeCFG ty F lbl phis acc st (startAll d [] (List.range' i n) r) = some s →
    ∃ F' st', lowerCodeCFG ty F' lbl phis (acc ++ startC (startOf d) nO wO zO n i) st' r = some s ∧ Off st st' ∧
      st'.nextTmp = 3 + 3 * (i + n) ∧ (∀ x, x < 256 * (i + 1) → st'.lookupVar? x = st.lookupVar? x) ∧ Chunks st' i n := by
  intro n
  induction n with
  | zero =>
    intro i acc st F ht _ _ _ h
    exact ⟨F, st, by rw [startC, List.append_nil]; exact h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ht, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i acc st F ht h0 h1 h2 h
    obtain ⟨vt, vo, act, jps, bls, ex, ls, es, nt, nb, nj, ar, cw, fa⟩ := st
    dsimp only at ht
    subst ht
    rw [List.range'_succ] at h
    unfold startAll at h
    rw [cfg_lit] at h
    flat at h
    replace h0 : lk vt vo 0 = _ := h0
    replace h1 : lk vt vo 1 = _ := h1
    replace h2 : lk vt vo 2 = _ := h2
    have lo : ∀ {x a : Nat}, x < 10 → x ≠ V i a := fun hx => lt_V (by omega)
    obtain ⟨_, e1, h⟩ := (fun hx => peel_alloc (scs := [(2, zO), (2, zO)]) (.inl rfl) hx h) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
      subst hp
      exact (lk_ne (lo (by dsimp only; decide))).trans h2)
    flat at h
    obtain ⟨_, e2, h⟩ := (fun hx => peel_alloc (scs := [(0, nO), (1, wO), (V i 0, .constInt .i64 (BitVec.ofNat 64 i))]) (.inr rfl) hx h) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans h0)
      · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans h1)
      · exact (lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq)
    flat at h
    obtain ⟨_, e3, h⟩ := (fun hx hy => peel_call (args_two (t := .obj) (t' := .obj) (o := .reg (cR i)) (o' := .reg (aR i)) hx hy) h)
      ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq) lk_eq
    flat at h
    have old : ∀ {x : Nat}, x < 256 * (i + 1) → ∀ {t0 t1 t2 t3 : LNIRType} {o0 o1 o2 o3 : Operand},
        lk ((V i 3, t3) :: (V i 2, t2) :: (V i 1, t1) :: (V i 0, t0) :: vt) ((V i 3, o3) :: (V i 2, o2) :: (V i 1, o1) :: (V i 0, o0) :: vo) x = lk vt vo x :=
      fun hx => (lk_ne (lt_V hx)).trans ((lk_ne (lt_V hx)).trans ((lk_ne (lt_V hx)).trans (lk_ne (lt_V hx))))
    obtain ⟨F', st', h, O, T, X, Cs⟩ := (fun ht a b c => ih (i + 1) ht a b c h)
      (by show 3 + 3 * i + 1 + 1 + 1 = _; omega) ((old (by omega)).trans h0) ((old (by omega)).trans h1) ((old (by omega)).trans h2)
    refine ⟨F', st', ?_, ⟨O.jps, O.blocks, O.blk, O.uid, O.arm, O.watch, O.fast⟩, by rw [T]; omega, fun x hx => ?_, fun j j1 j2 => ?_⟩
    · rw [← h]; simp only [startC, List.append_assoc]; rfl
    · exact (X x (by omega)).trans (old hx)
    · by_cases e : j = i
      · subst e
        refine ⟨?_, ?_, ?_⟩
        · exact (X _ (V_lt (Nat.lt_succ_self _) (by decide))).trans ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans
            ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq))
        · exact (X _ (V_lt (Nat.lt_succ_self _) (by decide))).trans ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq)
        · exact (X _ (V_lt (Nat.lt_succ_self _) (by decide))).trans lk_eq
      · exact Cs j (by omega) (by omega)

/-! ## The phi nodes -/

/-- `attachJPPhis` for one block. -/
def att (all : List JPInfo) (blk : LLVMBlock) : Option LLVMBlock :=
  match all.find? (fun info => jpLabel info.uid == blk.label) with
  | none => some blk
  | some info =>
    if info.incoming.isEmpty then none
    else
      let phis := info.params.zipIdx.map fun (p, idx) =>
        let inc := info.incoming.map fun (predLbl, ops) => (ops[idx]?.getD (.constInt .i8 0), predLbl)
        { dst := jpPhiReg info.uid p.id, ty := llvmTypeOfLNIR p.ty, incomings := inc : PhiNode }
      some { blk with phis := phis }

theorem att_no {all : List JPInfo} {b : LLVMBlock} (h : ∀ u, b.label ≠ jpLabel u) : att all b = some b := by
  have : all.find? (fun info => jpLabel info.uid == b.label) = none := by
    rw [List.find?_eq_none]; intro J _; simp only [beq_iff_eq]; exact fun e => h _ e.symm
  simp only [att, this]

theorem att_jp {all : List JPInfo} {J : JPInfo} {u t : Nat} {ph : List PhiNode} {body : List LLVMInstr} {term : Terminator}
    (h : all.find? (fun I => I.uid == u) = some J) (i : IsJp J u t) :
    att all { label := jpLabel u, phis := ph, body, term } = some { label := jpLabel u, phis := phiOf u t, body, term } := by
  have : (fun I : JPInfo => jpLabel I.uid == jpLabel u) = fun I => I.uid == u := by
    funext I
    by_cases e : I.uid = u
    · rw [e]; simp
    · rw [beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr fun e' => e (jpLabel_inj e')]
  simp only [att, this, h, i.uid, i.params, i.inc]
  rfl

theorem Joins.find : ∀ {n k t : Nat} {l : List JPInfo}, Joins n k t l → ∀ j, j < n →
    ∃ J, l.find? (fun I => I.uid == k + j) = some J ∧ IsJp J (k + j) (t + 5 * j) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j hj; omega
  | succ n ih =>
    rintro k t _ ⟨J, l, rfl, h1, h2⟩ j hj
    cases j with
    | zero => exact ⟨J, by simp [h1.uid], h1⟩
    | succ j =>
      obtain ⟨I, h3, h4⟩ := ih h2 j (by omega)
      refine ⟨I, ?_, ?_⟩
      · rw [List.find?_cons, beq_eq_false_iff_ne.mpr (by rw [h1.uid]; omega)]
        rw [show k + (j + 1) = k + 1 + j by omega]; exact h3
      · rw [show k + (j + 1) = k + 1 + j by omega, show t + 5 * (j + 1) = t + 5 + 5 * j by omega]; exact h4

theorem Joins.back : ∀ {n k t : Nat} {l : List JPInfo}, Joins n k t l → latchPreds l = [] := by
  have go : ∀ {n k t : Nat} {l : List JPInfo}, Joins n k t l → ∀ J ∈ l, J.backedge = [] := by
    intro n
    induction n with
    | zero => rintro _ _ _ rfl J hJ; cases hJ
    | succ n ih =>
      rintro k t _ ⟨J, l, rfl, h1, h2⟩ I hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact h1.back
      · exact ih h2 I hI
  intro n k t l h
  have := go h
  clear h
  unfold latchPreds
  induction l with
  | nil => rfl
  | cons J l ih =>
    rw [List.foldl_cons, this J (List.mem_cons_self ..), List.append_nil]
    exact ih fun I hI => this I (List.mem_cons_of_mem _ hI)

theorem att_stage {all : List JPInfo} {jn wk : String} : ∀ (n k t : Nat) {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {o : Operand},
    (∀ j, j < n → ∃ J, all.find? (fun I => I.uid == k + j) = some J ∧ IsJp J (k + j) (t + 5 * j)) →
    (∀ body term, att all { label := lbl, phis := [], body, term } = some { label := lbl, phis, body, term }) →
    (stage jn wk (fun _ _ => []) n k t lbl [] acc o).mapM (att all) = some (stage jn wk phiOf n k t lbl phis acc o) := by
  intro n
  induction n with
  | zero => intro k t lbl phis acc o _ h; simp only [stage, List.mapM_cons, List.mapM_nil, h]; rfl
  | succ n ih =>
    intro k t lbl phis acc o hJ h
    obtain ⟨J, j1, j2⟩ := hJ 0 (by omega)
    have := ih (k + 1) (t + 5) (lbl := jpLabel k) (phis := phiOf k t) (acc := nextI k t o) (o := .reg (varReg (V k 9) (t + 4))) (fun j hj => by
      have := hJ (j + 1) (by omega)
      rw [show k + (j + 1) = k + 1 + j by omega, show t + 5 * (j + 1) = t + 5 + 5 * j by omega] at this; exact this)
      (fun body term => att_jp j1 j2)
    simp only [stage, List.mapM_cons, this, testB, h, hitB, missB]
    rw [att_no (fun u => blkLabel_ne_jpLabel _ _), att_no (fun u => blkLabel_ne_jpLabel _ _)]
    rfl

/-! ## The new names -/

abbrev redir (f : String) (b : LLVMBlock) : LLVMBlock := { b with body := b.body.map (redirect f) }

theorem last_ne {s s' : String} (h : s.toList.getLast? ≠ s'.toList.getLast?) : s ≠ s' := fun e => h (by rw [e])
theorem last_app (f s : String) (h : s.toList.getLast? ≠ none) : (f ++ s).toList.getLast? = s.toList.getLast? := by
  rw [String.toList_append, List.getLast?_append]
  cases e : s.toList.getLast? with
  | none => exact absurd e h
  | some c => rfl

theorem redirect_other {f g : String} {r : Option RegName} {ty : LLVMType} {args : List (LLVMType × Operand)}
    (h1 : g ≠ "thread_start:" ++ workerName f) (h2 : g ≠ "thread_join") : redirect f (.call r ty g args) = .call r ty g args := by
  simp only [redirect, h1, h2, ite_false]

theorem rt_other (f : String) {g : String} (h : g.toList.head? = some 'l') : g ≠ "thread_start:" ++ workerName f ∧ g ≠ "thread_join" := by
  constructor
  · rintro rfl; rw [String.toList_append] at h; simp at h
  · rintro rfl; simp at h

theorem worker_start (f : String) : (("thread_start:" ++ workerName f).toList.getLast?) = some 'r' := by
  unfold workerName; rw [← String.append_assoc, last_app _ _ (by decide)]; decide

theorem worker_other (f : String) : workerName f ≠ "thread_start:" ++ workerName f ∧ workerName f ≠ "thread_join" := by
  constructor
  · intro e
    have := congrArg String.length e
    rw [String.length_append] at this
    have h : "thread_start:".length = 13 := by decide
    omega
  · apply last_ne; unfold workerName; rw [last_app _ _ (by decide)]; decide

theorem seq_other (f : String) : seqName f ≠ "thread_start:" ++ workerName f ∧ seqName f ≠ "thread_join" := by
  constructor <;> apply last_ne
  · rw [worker_start]; unfold seqName; rw [last_app _ _ (by decide)]; decide
  · unfold seqName; rw [last_app _ _ (by decide)]; decide

theorem join_start (f : String) : "thread_join" ≠ "thread_start:" ++ workerName f := by
  apply last_ne; rw [worker_start]; decide

theorem redir_next (f : String) (k t : Nat) (o : Operand) : (nextI k t o).map (redirect f) = nextI k t o := by
  obtain ⟨h1, h2⟩ := rt_other f (g := "lean_native_rt_dec") rfl
  simp only [nextI, decI, List.map_cons, List.map_nil, redirect_other h1 h2]; rfl

theorem redir_start (f : String) (nO wO zO : Operand) : ∀ n i,
    (startC ("thread_start:" ++ workerName f) nO wO zO n i).map (redirect f) = startC (spawnName f) nO wO zO n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    obtain ⟨h1, h2⟩ := rt_other f (g := "lean_native_rt_alloc_ctor") rfl
    obtain ⟨h3, h4⟩ := rt_other f (g := "lean_native_rt_ctor_set_uint64") rfl
    simp only [startC, List.map_append, ih, startI, allocI, setI, List.map_cons, List.map_nil, redirect_other h1 h2, redirect_other h3 h4]
    simp only [redirect, ite_true]

theorem redir_stage (f : String) : ∀ (n k t : Nat) {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {o : Operand},
    (stage "thread_join" (workerName f) phiOf n k t lbl phis acc o).map (redir f) =
      stage (joinName f) (workerName f) phiOf n k t lbl phis (acc.map (redirect f)) o := by
  intro n
  induction n with
  | zero => intro k t lbl phis acc o; rfl
  | succ n ih =>
    intro k t lbl phis acc o
    simp only [stage, List.map_cons, ih, redir_next]
    refine congr (congrArg _ ?_) (congr (congrArg _ ?_) (congrArg (· :: _) ?_))
    · simp only [redir, testB, List.map_append]; rfl
    · obtain ⟨h1, h2⟩ := rt_other f (g := getSym) rfl
      simp only [redir, hitB, getAt, List.map_cons, List.map_nil, redirect_other h1 h2]
      simp only [redirect, (join_start f), ite_false, ite_true]
    · obtain ⟨h1, h2⟩ := worker_other f
      simp only [redir, missB, List.map_cons, List.map_nil, redirect_other h1 h2]

/-! ## The whole function -/

abbrev nReg : Operand := .reg (varReg 0 0)

def firstB (minN : Nat) : LLVMBlock :=
  { label := "entry", phis := [], body := [.icmp (tmpReg 1) .ult (.int .i64) nReg (.constInt .i64 (BitVec.ofNat 64 minN))],
    term := .condBr (.reg (tmpReg 1)) (blkLabel 0) (blkLabel 1) }
def seqB (f : String) : LLVMBlock :=
  { label := blkLabel 0, phis := [], body := [.call (some (varReg 4 2)) (.int .i64) (seqName f) [(.int .i64, nReg)]],
    term := .ret (some (.int .i64, .reg (varReg 4 2))) }

def parentBlocks (f : String) (W minN : Nat) : List LLVMBlock :=
  firstB minN :: seqB f :: stage (joinName f) (workerName f) phiOf W 0 (3 + 3 * W) (blkLabel 1) []
    (startC (spawnName f) nReg (.constInt .i64 (BitVec.ofNat 64 W)) (.constInt .i64 0) W 0) (.constInt .i64 0)

theorem worker_plain (f : String) : workerName f ≠ sizeOp ∧ workerName f ≠ viewOp := by
  have : ∀ g : String, g.toList.count 'p' = 0 → workerName f ≠ g := fun g hg e => by
    have h := congrArg (fun s : String => s.toList.count 'p') e
    simp only [workerName, String.toList_append, List.count_append, hg] at h
    exact absurd h (by simp +decide)
  exact ⟨this _ (by decide), this _ (by decide)⟩

/-- An instruction that `readOp` leaves alone. -/
def Kept (i : LLVMInstr) : Prop := readOp i = [i]
theorem Kept.all {is : List LLVMInstr} (h : ∀ i ∈ is, Kept i) : is.flatMap readOp = is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj), show readOp i = [i] from h i List.mem_cons_self]; rfl
theorem kept_dec (r : RegName) : Kept (decI r) := by simp +decide [Kept, decI, readOp]

theorem startC_kept (sp : String) (nO wO zO : Operand) : ∀ (n i : Nat), ∀ x ∈ startC sp nO wO zO n i, Kept x := by
  intro n
  induction n with
  | zero => intro i x hx; cases hx
  | succ n ih =>
    intro i x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [startI, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ih _ x hx

theorem stage_kept (f jn : String) {ph : Nat → Nat → List PhiNode} : ∀ (n k t : Nat) {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {o : Operand},
    (∀ i ∈ acc, Kept i) → ∀ b ∈ stage jn (workerName f) ph n k t lbl phis acc o, ∀ i ∈ b.body, Kept i := by
  intro n
  induction n with
  | zero => intro k t lbl phis acc o h b hb; obtain rfl := List.mem_singleton.mp hb; exact h
  | succ n ih =>
    intro k t lbl phis acc o h b hb
    simp only [stage, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact h i hi
      · obtain rfl := List.mem_singleton.mp hi; rfl
    · intro i hi
      simp only [hitB, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · intro i hi
      simp only [missB, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp only [Kept, readOp, (worker_plain f).1, (worker_plain f).2, ite_false]
    · refine ih _ _ (fun i hi => ?_) b hb
      simp only [nextI, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact kept_dec _
      · exact kept_dec _
      · rfl

theorem parent_code {f : String} {e : Exp} {W minN : Nat} {sigs exts : Sigs} {g : LLVMFn} {xs : List String}
    (h : lowerDeclToFn sigs (parDecl f (.sum e) W minN) (externSigs := exts) = some (g, xs)) :
    onBlocks readOp g = g ∧ ({ g with blocks := g.blocks.map (redir f) } : LLVMFn) =
      { retTy := .int .i64, name := f, params := [{ ty := .int .i64, name := varReg 0 0 }], blocks := parentBlocks f W minN } := by
  obtain ⟨s1, s2, bs, h1, h2, h3, rfl⟩ := lower_one (p := { id := 0, ty := i64 }) rfl rfl h
  simp only [parDecl, parBody, chunks, extraVars, Plan.finish, Plan.seed, Exp.code, Plan.fin, Plan.ret] at h1
  rw [cfg_lit] at h1
  dsimp only [start] at h1
  flat at h1
  obtain ⟨F1, F2, s5, hA, hD⟩ := (fun hx hy => peel_guard (ox := nReg) (oy := .constInt .i64 (BitVec.ofNat 64 minN)) hx hy h1) rfl rfl
  flat at hA
  obtain ⟨_, e1, hA⟩ := (fun hx => peel_call (args_one (t := i64) (o := nReg) hx) hA) rfl
  flat at hA
  replace hA := (fun hx => peel_ret (o := .reg (varReg 4 2)) hx hA) rfl
  subst hA
  rw [cfg_lit, cfg_lit, List.range_eq_range'] at hD
  flat at hD
  obtain ⟨_, st', h4, O, T, X, Cs⟩ := (fun ht a b c => start_code _ W 0 (nO := nReg) (zO := .constInt .i64 0)
      (wO := .constInt .i64 (BitVec.ofNat 64 W)) ht a b c hD) rfl rfl rfl rfl
  obtain ⟨b, l, j, J⟩ := collect_code e W _ W 0 (3 + 3 * (0 + W)) ⟨O.uid, T, O.blk, O.arm, O.watch, O.fast, by rw [O.jps]; intro J hJ; cases hJ⟩
    Cs (o := .constInt .i64 0) ((X 2 (by decide)).trans rfl) (by decide) h4 h2
  rw [O.jps] at j
  rw [O.blocks] at b
  replace j : s2.allJps = l := j
  replace b : s2.blocks = [firstB minN, seqB f] ++ stage "thread_join" (workerName f) (fun _ _ => []) W 0 (3 + 3 * (0 + W)) (blkLabel 1) []
    (startC ("thread_start:" ++ workerName f) nReg (.constInt .i64 (BitVec.ofNat 64 W)) (.constInt .i64 0) W 0) (.constInt .i64 0) := b
  have h3 : s2.blocks.mapM (att l) = some bs := by rw [← j]; exact h3
  have a0 : [firstB minN, seqB f].mapM (att l) = some [firstB minN, seqB f] := by
    simp only [List.mapM_cons, List.mapM_nil]
    rw [att_no (fun u => entry_ne_jpLabel _), att_no (b := seqB f) (fun u => blkLabel_ne_jpLabel _ _)]; rfl
  rw [b, List.mapM_append, a0, att_stage W 0 _ (lbl := blkLabel 1) (phis := []) J.find (fun body term => att_no fun u => blkLabel_ne_jpLabel _ _)] at h3
  obtain rfl := Option.some.inj h3
  rw [j, J.back, applyLatchMarks_nil]
  refine ⟨onBlocks_id fun b hb => Kept.all ?_, ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> (intro i hi; obtain rfl := List.mem_singleton.mp hi; rfl)
    · exact stage_kept f _ _ _ _ (startC_kept _ _ _ _ _ _) b hb
  simp only [List.map_append, redir_stage, redir_start, Nat.zero_add]
  obtain ⟨h7, h8⟩ := seq_other f
  simp only [parentBlocks, List.map_cons, List.map_nil, seqB, redir, redirect_other h7 h8]
  rfl

end ThreadRules.LL
