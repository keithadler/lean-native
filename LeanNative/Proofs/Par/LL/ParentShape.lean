import LeanNative.Proofs.Par.LL.ParentCode

/-!
# The parent function of an accepted module is the block list `parentBlocks`
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (Exp)

theorem V_lt {j a i : Nat} (h : j < i) (ha : a < 10) : V j a < 256 * (i + 1) := by
  have : 256 * (j + 1) + a < 256 * (i + 1) := by omega
  exact this
theorem lt_V {j a x : Nat} (h : x < 256 * (j + 1)) : x ≠ V j a := by
  have : x ≠ 256 * (j + 1) + a := by omega
  exact this

/-- `xo` holds the extra words of a chunk: none, or the address of the array from variable 6. -/
def Extra (st : LowerState) (xs : List VarId) (xo : List Operand) : Prop :=
  (xs = [] ∧ xo = []) ∨ ∃ o, xs = [6] ∧ xo = [o] ∧ Look st i64 6 o

theorem start_code (d : Decl) (b : Nat) {xs : List VarId} {xo : List Operand} {ty : LLVMType} {lbl : BlockLabel} {phis : List PhiNode} {nO wO zO : Operand} {r : Code} {s : LowerState} :
    ∀ (n i : Nat) {acc : List LLVMInstr} {st : LowerState} {F : Nat}, st.nextTmp = b + 3 * i → Extra st xs xo →
    st.lookupVar? 0 = some (i64, nO) → st.lookupVar? 1 = some (i64, wO) → st.lookupVar? 2 = some (i64, zO) →
    lowerCodeCFG ty F lbl phis acc st (startAll d xs (List.range' i n) r) = some s →
    ∃ F' st', lowerCodeCFG ty F' lbl phis (acc ++ startC b (startOf d) nO wO zO xo n i) st' r = some s ∧ Off st st' ∧
      st'.nextTmp = b + 3 * (i + n) ∧ (∀ x, x < 256 * (i + 1) → st'.lookupVar? x = st.lookupVar? x) ∧ Chunks b st' i n := by
  intro n
  induction n with
  | zero =>
    intro i acc st F ht _ _ _ _ h
    exact ⟨F, st, by rw [startC, List.append_nil]; exact h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ht, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i acc st F ht hE h0 h1 h2 h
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
    have old : ∀ {x : Nat}, x < 256 * (i + 1) → ∀ {t0 t1 t2 t3 : LNIRType} {o0 o1 o2 o3 : Operand},
        lk ((V i 3, t3) :: (V i 2, t2) :: (V i 1, t1) :: (V i 0, t0) :: vt) ((V i 3, o3) :: (V i 2, o2) :: (V i 1, o1) :: (V i 0, o0) :: vo) x = lk vt vo x :=
      fun hx => (lk_ne (lt_V hx)).trans ((lk_ne (lt_V hx)).trans ((lk_ne (lt_V hx)).trans (lk_ne (lt_V hx))))
    -- the object with the arguments, and the start
    have two : ∃ F2 e2, lowerCodeCFG ty F2 lbl phis (acc ++ startI b (startOf d) nO wO zO xo i)
        { varTys := (V i 3, .scalar .i32) :: (V i 2, .obj) :: (V i 1, .obj) :: (V i 0, i64) :: vt,
          varOps := (V i 3, .reg (sR b i)) :: (V i 2, .reg (aR b i)) :: (V i 1, .reg (cR b i)) :: (V i 0, .constInt .i64 (BitVec.ofNat 64 i)) :: vo,
          activeJps := act, allJps := jps, blocks := bls, externs := e2, localSigs := ls, externSigs := es, nextTmp := b + 3 * i + 1 + 1 + 1, nextBlk := nb,
          nextJpUid := nj, armCountdown := ar, countdownUid := cw, fastArmUid := fa } (startAll d xs (List.range' (i + 1) n) r) = some s ∧
        ∀ ex' nt', b + 3 * i ≤ nt' → Extra
        { varTys := (V i 3, .scalar .i32) :: (V i 2, .obj) :: (V i 1, .obj) :: (V i 0, i64) :: vt,
          varOps := (V i 3, .reg (sR b i)) :: (V i 2, .reg (aR b i)) :: (V i 1, .reg (cR b i)) :: (V i 0, .constInt .i64 (BitVec.ofNat 64 i)) :: vo,
          activeJps := act, allJps := jps, blocks := bls, externs := ex', localSigs := ls, externSigs := es, nextTmp := nt', nextBlk := nb,
          nextJpUid := nj, armCountdown := ar, countdownUid := cw, fastArmUid := fa } xs xo := by
      rcases hE with ⟨rfl, rfl⟩ | ⟨vO, rfl, rfl, h6⟩
      · obtain ⟨_, e2, h⟩ := (fun hx => peel_alloc (scs := [(0, nO), (1, wO), (V i 0, .constInt .i64 (BitVec.ofNat 64 i))]) (.inr (.inl rfl)) hx h) (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans h0)
          · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans h1)
          · exact (lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq)
        flat at h
        obtain ⟨_, e3, h⟩ := (fun hx hy => peel_call (args_two (t := .obj) (t' := .obj) (o := .reg (cR b i)) (o' := .reg (aR b i)) hx hy) h)
          ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq) lk_eq
        flat at h
        exact ⟨_, _, by rw [← h]; simp only [List.append_assoc]; rfl, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩
      · have l6 : lk vt vo 6 = some (i64, vO) := h6.look
        obtain ⟨_, e2, h⟩ := (fun hx => peel_alloc (scs := [(0, nO), (1, wO), (V i 0, .constInt .i64 (BitVec.ofNat 64 i)), (6, vO)]) (.inr (.inr rfl)) hx h) (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans h0)
          · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans h1)
          · exact (lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq
          · exact (lk_ne (lo (by dsimp only; decide))).trans ((lk_ne (lo (by dsimp only; decide))).trans l6))
        flat at h
        obtain ⟨_, e3, h⟩ := (fun hx hy => peel_call (args_two (t := .obj) (t' := .obj) (o := .reg (cR b i)) (o' := .reg (aR b i)) hx hy) h)
          ((lk_ne (V_ne (by decide) (by decide) (by decide))).trans lk_eq) lk_eq
        flat at h
        exact ⟨_, _, by rw [← h]; simp only [List.append_assoc]; rfl, fun _ _ hn => .inr ⟨vO, rfl, rfl, (old (by omega)).trans l6, h6.old.mono hn (Nat.le_refl _)⟩⟩
    obtain ⟨_, e3, h, hE⟩ := two
    obtain ⟨F', st', h, O, T, X, Cs⟩ := (fun ht hE a b c => ih (i + 1) ht hE a b c h)
      (by show b + 3 * i + 1 + 1 + 1 = _; omega) (hE _ _ (by omega)) ((old (by omega)).trans h0) ((old (by omega)).trans h1) ((old (by omega)).trans h2)
    refine ⟨F', st', ?_, ⟨O.jps, O.blocks, O.blk, O.uid, O.arm, O.watch, O.fast⟩, by rw [T]; omega, fun x hx => ?_, fun j j1 j2 => ?_⟩
    · rw [← h]; simp only [startC, List.append_assoc]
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

/-- The join points of the links are found in `all`. -/
def Found (all : List JPInfo) : List Link → Nat → Nat → Prop
  | [], _, _ => True
  | L :: Ls, k, t => (∃ J, all.find? (fun I => I.uid == k) = some J ∧ IsJp J k t) ∧ Found all Ls (k + 1) L.t

theorem Joins.found : ∀ {Ls : List Link} {k t : Nat} {l : List JPInfo}, Joins Ls k t l → ∀ pre : List JPInfo, (∀ I ∈ pre, I.uid < k) →
    Found (pre ++ l) Ls k t := by
  intro Ls
  induction Ls with
  | nil => intros; trivial
  | cons L Ls ih =>
    rintro k t _ ⟨J, l, rfl, h1, h2⟩ pre hp
    refine ⟨⟨J, ?_, h1⟩, ?_⟩
    · have : pre.find? (fun I => I.uid == k) = none := by
        rw [List.find?_eq_none]; intro I hI; simp only [beq_iff_eq]; exact Nat.ne_of_lt (hp I hI)
      rw [List.find?_append, this]; simp [h1.uid]
    · rw [List.append_cons]
      refine ih h2 _ fun I hI => ?_
      rcases List.mem_append.mp hI with hI | hI
      · exact Nat.lt_succ_of_lt (hp I hI)
      · obtain rfl := List.mem_singleton.mp hI
        rw [h1.uid]; exact Nat.lt_succ_self _

theorem Joins.back : ∀ {Ls : List Link} {k t : Nat} {l : List JPInfo}, Joins Ls k t l → latchPreds l = [] := by
  have go : ∀ {Ls : List Link} {k t : Nat} {l : List JPInfo}, Joins Ls k t l → ∀ J ∈ l, J.backedge = [] := by
    intro Ls
    induction Ls with
    | nil => rintro _ _ _ rfl J hJ; cases hJ
    | cons L Ls ih =>
      rintro k t _ ⟨J, l, rfl, h1, h2⟩ I hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact h1.back
      · exact ih h2 I hI
  intro Ls k t l h
  have := go h
  clear h
  unfold latchPreds
  induction l with
  | nil => rfl
  | cons J l ih =>
    rw [List.foldl_cons, this J (List.mem_cons_self ..), List.append_nil]
    exact ih fun I hI => this I (List.mem_cons_of_mem _ hI)

theorem att_stage {all : List JPInfo} {b : Nat} {jn wk : String} {rt : LLVMType} {E : Last} : ∀ (Ls : List Link) (k t : Nat) {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {o : Operand},
    Found all Ls k t →
    (∀ body term, att all { label := lbl, phis := [], body, term } = some { label := lbl, phis, body, term }) →
    (stage b jn wk (fun _ _ => []) rt E Ls k t lbl [] acc o).mapM (att all) = some (stage b jn wk phiOf rt E Ls k t lbl phis acc o) := by
  intro Ls
  induction Ls with
  | nil => intro k t lbl phis acc o _ h; simp only [stage, List.mapM_cons, List.mapM_nil, h]; rfl
  | cons L Ls ih =>
    rintro k t lbl phis acc o ⟨⟨J, j1, j2⟩, hJ⟩ h
    have := ih (k + 1) L.t (lbl := jpLabel k) (phis := phiOf k t) (acc := freeI b k ++ L.ins) (o := L.o) hJ
      (fun body term => att_jp j1 j2)
    simp only [stage, List.mapM_cons, this, testB, h, hitB, missB]
    rw [att_no (fun u => blkLabel_ne_jpLabel _ _), att_no (fun u => blkLabel_ne_jpLabel _ _)]
    rfl

/-! ## The new names -/

/-- The last two steps of the backend on a block: loads for the reads of the array, then the new names. -/
abbrev redir (f : String) (b : LLVMBlock) : LLVMBlock := { b with body := (low b.body).map (redirect f) }

theorem redir_calls (f : String) {is : List LLVMInstr} (h : ∀ i ∈ is, isCall i = false) : is.map (redirect f) = is := by
  refine (List.map_congr_left fun i hi => ?_).trans (List.map_id _)
  have := h i hi
  cases i <;> first | rfl | cases this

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

theorem worker_plain (f : String) : workerName f ≠ sizeOp ∧ workerName f ≠ viewOp := by
  have : ∀ g : String, g.toList.count 'p' = 0 → workerName f ≠ g := fun g hg e => by
    have h := congrArg (fun s : String => s.toList.count 'p') e
    simp only [workerName, String.toList_append, List.count_append, hg] at h
    exact absurd h (by simp +decide)
  exact ⟨this _ (by decide), this _ (by decide)⟩

/-- An instruction that `readOp` leaves alone. -/
def Kept (i : LLVMInstr) : Prop := readOp i = [i]
theorem Kept.all {is : List LLVMInstr} (h : ∀ i ∈ is, Kept i) : low is = is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [low, List.flatMap_cons, show List.flatMap readOp is = is from ih fun j hj => h j (List.mem_cons_of_mem _ hj), show readOp i = [i] from h i List.mem_cons_self]; rfl
theorem kept_dec (r : RegName) : Kept (decI r) := by simp +decide [Kept, decI, readOp]

theorem startC_kept (b : Nat) (sp : String) (nO wO zO : Operand) (xo : List Operand) : ∀ (n i : Nat), ∀ x ∈ startC b sp nO wO zO xo n i, Kept x := by
  intro n
  induction n with
  | zero => intro i x hx; cases hx
  | succ n ih =>
    intro i x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [startI, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> rfl
    · exact ih _ x hx

theorem redir_start (f : String) (b : Nat) (nO wO zO : Operand) (xo : List Operand) : ∀ n i,
    (startC b ("thread_start:" ++ workerName f) nO wO zO xo n i).map (redirect f) = startC b (spawnName f) nO wO zO xo n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    obtain ⟨h1, h2⟩ := rt_other f (g := "lean_native_rt_alloc_ctor") rfl
    obtain ⟨h3, h4⟩ := rt_other f (g := "lean_native_rt_ctor_set_uint64") rfl
    have h5 : (xo.zipIdx.map (fun p => setI (aR b i) (24 + 8 * p.2) p.1)).map (redirect f) = xo.zipIdx.map (fun p => setI (aR b i) (24 + 8 * p.2) p.1) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, setI, redirect_other h3 h4]
    simp only [startC, startI, List.map_append, ih, h5, List.map_cons, List.map_nil]
    simp only [allocI, setI, redirect_other h1 h2, redirect_other h3 h4]
    simp only [redirect, ite_true]

/-- A link as it is in the module: with the reads written as loads. -/
def Link.low (L : Link) : Link := { L with ins := LL.low L.ins }

theorem redir_stage (f : String) (b : Nat) {p : Plan} {W : Nat} {nO wO : Operand} {rt : LLVMType} {E : Last} : ∀ (Ls : List Link) (k t : Nat) {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr} {o : Operand},
    Links p W nO wO E Ls k t o →
    (stage b "thread_join" (workerName f) phiOf rt E Ls k t lbl phis acc o).map (redir f) =
      stage b (joinName f) (workerName f) phiOf rt E (Ls.map Link.low) k t lbl phis ((low acc).map (redirect f)) o := by
  intro Ls
  induction Ls with
  | nil =>
    intro k t lbl phis acc o h
    have e : low E.ins = E.ins := readOp_id h.calls
    simp only [stage, List.map_cons, List.map_nil, redir, low, List.flatMap_append, List.map_append]
    rw [show List.flatMap readOp E.ins = E.ins from e, redir_calls f h.calls]
  | cons L Ls ih =>
    intro k t lbl phis acc o h
    have e0 : low (freeI b k) = freeI b k := Kept.all fun i hi => by
      simp only [freeI, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> exact kept_dec _
    have e1 : (low (freeI b k ++ L.ins)).map (redirect f) = freeI b k ++ L.low.ins := by
      obtain ⟨h1, h2⟩ := rt_other f (g := "lean_native_rt_dec") rfl
      rw [low, List.flatMap_append, List.map_append, show (List.flatMap readOp L.ins).map (redirect f) = L.low.ins from redir_calls f h.1.calls,
        show List.flatMap readOp (freeI b k) = freeI b k from e0]
      simp only [freeI, decI, List.map_cons, List.map_nil, redirect_other h1 h2]
    simp only [stage, List.map_cons, ih _ _ h.2, e1]
    refine congr (congrArg _ ?_) (congr (congrArg _ ?_) (congrArg (· :: _) ?_))
    · simp only [redir, testB, low, List.flatMap_append, List.map_append]; rfl
    · obtain ⟨h1, h2⟩ := rt_other f (g := getSym) rfl
      simp only [redir, hitB]
      rw [show low [_, _] = [_, _] from rfl]
      simp only [getAt, List.map_cons, List.map_nil, redirect_other h1 h2]
      simp only [redirect, (join_start f), ite_false, ite_true]
    · obtain ⟨h1, h2⟩ := worker_other f
      have : low [.call (some (varReg (V k 8) (t + 3))) (.int .i64) (workerName f) [(.ptr 0, .reg (aR b k))]] =
          [.call (some (varReg (V k 8) (t + 3))) (.int .i64) (workerName f) [(.ptr 0, .reg (aR b k))]] := Kept.all fun i hi => by
        obtain rfl := List.mem_singleton.mp hi
        simp only [Kept, readOp, (worker_plain f).1, (worker_plain f).2, ite_false]
      simp only [redir, missB, this, List.map_cons, List.map_nil, redirect_other h1 h2]

/-! ## The whole function -/

/-- The code before the guard: a fold reads the size of the array and the address of its first byte. -/
def headI : Plan → List LLVMInstr
  | .sum _ => []
  | .fold _ => [.call (some (varReg 0 1)) (.int .i64) sizeOp [(.ptr 0, .reg (varReg 5 0))],
                .call (some (varReg 6 2)) (.int .i64) viewOp [(.ptr 0, .reg (varReg 5 0))]]
/-- The number of turns, the extra words, and the next free register behind `headI`. -/
def nR : Plan → Operand
  | .sum _ => .reg (varReg 0 0)
  | .fold _ => .reg (varReg 0 1)
def xR : Plan → List Operand
  | .sum _ => []
  | .fold _ => [.reg (varReg 6 2)]
def tR : Plan → Nat
  | .sum _ => 1
  | .fold _ => 3
def argR : Plan → LLVMParam
  | .sum _ => { ty := .int .i64, name := varReg 0 0 }
  | .fold _ => { ty := .ptr 0, name := varReg 5 0 }
abbrev retT (p : Plan) : LLVMType := .int (intWidthOfScalar (scal p))
abbrev wC (W : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 W)

def firstB (p : Plan) (hd : List LLVMInstr) (minN : Nat) : LLVMBlock :=
  { label := "entry", phis := [], body := hd ++ [.icmp (tmpReg (tR p)) .ult (.int .i64) (nR p) (wC minN)],
    term := .condBr (.reg (tmpReg (tR p))) (blkLabel 0) (blkLabel 1) }
def seqB (p : Plan) (f : String) (E : Last) : LLVMBlock :=
  { label := blkLabel 0, phis := [],
    body := .call (some (varReg 4 (tR p + 1))) (.int .i64) (seqName f) ((.int .i64, nR p) :: (xR p).map (.int .i64, ·)) :: E.ins,
    term := .ret (some (retT p, E.o)) }

def parentBlocks (f : String) (p : Plan) (W minN b : Nat) (E0 E : Last) (Ls : List Link) : List LLVMBlock :=
  firstB p (low (headI p)) minN :: seqB p f E0 :: stage b (joinName f) (workerName f) phiOf (retT p) E Ls 0 (b + 3 * W) (blkLabel 1) []
    (startC b (spawnName f) (nR p) (wC W) (wC p.seed) (xR p) W 0) (wC p.seed)

/-- What `parBody` becomes behind the code `acc`. -/
theorem body_code {f : String} {p : Plan} {W minN : Nat} (hc : codeOk p W = true) (hf : p.finish.fresh < 249) {acc : List LLVMInstr}
    {st s1 s2 : LowerState} {F B C : Nat} (ht : st.nextTmp = tR p) (hO : Off {} st) (h0 : Look st i64 0 (nR p)) (hx : Extra st (extraVars p) (xR p))
    (h1 : lowerCodeCFG (retT p) F "entry" [] acc st (parBody f p W minN) = some s1) (h2 : drainDeferredJPs (retT p) B C s1 = some s2) :
    ∃ b E0 Ls E, tR p + 2 ≤ b ∧ LastOk p (.reg (varReg 4 (tR p + 1))) E0 ∧ Ls.length = W ∧ Links p W (nR p) (wC W) E Ls 0 (b + 3 * W) (wC p.seed) ∧
      s2.blocks = [firstB p acc minN, seqB p f E0] ++ stage b "thread_join" (workerName f) (fun _ _ => []) (retT p) E Ls 0 (b + 3 * W) (blkLabel 1) []
        (startC b ("thread_start:" ++ workerName f) (nR p) (wC W) (wC p.seed) (xR p) W 0) (wC p.seed) ∧ Joins Ls 0 (b + 3 * W) s2.allJps := by
  obtain ⟨hw, hj⟩ := codeOk_iff hc
  obtain ⟨vt, vo, act, jps, bls, ex, ls, es, nt, nb, nj, ar, cw, fa⟩ := st
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hO
  dsimp only at ht e1 e2 e3 e4 e5 e6 e7
  subst ht e1 e2 e3 e4 e5 e6 e7
  replace hx : ((extraVars p = [] ∧ xR p = []) ∨ ∃ o, extraVars p = [6] ∧ xR p = [o] ∧ lk vt vo 6 = some (i64, o) ∧ OpOldJ (tR p) 0 o) := by
    rcases hx with h | ⟨o, a, b, l⟩
    · exact .inl h
    · exact .inr ⟨o, a, b, l.look, l.old⟩
  have l0 : lk vt vo 0 = _ := h0.look
  unfold parBody at h1
  rw [cfg_lit] at h1
  flat at h1
  obtain ⟨F1, F2, s5, hA, hD⟩ := (fun hx hy => peel_guard (ox := nR p) (oy := wC minN) hx hy h1) ((lk_ne (by decide)).trans l0) (show lk ((3, i64) :: vt) ((3, wC minN) :: vo) 3 = _ from lk_eq)
  flat at hA
  have args : ((0 :: extraVars p : List VarId).mapM fun v => (lk ((3, i64) :: vt) ((3, wC minN) :: vo) v).map fun q => (llvmTypeOfLNIR q.1, q.2)) =
      some ((.int .i64, nR p) :: (xR p).map (.int .i64, ·)) := by
    have l0' : lk ((3, i64) :: vt) ((3, wC minN) :: vo) 0 = some (i64, nR p) := (lk_ne (by decide)).trans l0
    rcases hx with ⟨a, b⟩ | ⟨o, a, b, l, _⟩
    · rw [a, b]; simp [List.mapM_cons, l0', llvmTypeOfLNIR, intWidthOfScalar]
    · have l6 : lk ((3, i64) :: vt) ((3, wC minN) :: vo) 6 = some (i64, o) := (lk_ne (by decide)).trans l
      rw [a, b]; simp [List.mapM_cons, l0', l6, llvmTypeOfLNIR, intWidthOfScalar]
  obtain ⟨_, e1, hA⟩ := (fun hx => peel_call hx hA) args
  flat at hA
  obtain ⟨E0, st1, rfl, O1, le1, ok0⟩ := (fun hx => peel_last (x := 4) (o := .reg (varReg 4 (tR p + 1))) hw hx (.inl (by decide)) hA)
    ⟨show lk ((4, i64) :: (3, i64) :: vt) ((4, .reg (varReg 4 (tR p + 1))) :: (3, wC minN) :: vo) 4 = _ from lk_eq, .inl ⟨_, rfl, .inl (.inl ⟨4, _, Nat.lt_succ_self _, rfl⟩)⟩⟩
  unfold chunks at hD
  rw [cfg_lit, cfg_lit, List.range_eq_range'] at hD
  obtain ⟨vt1, vo1, act1, jps1, bls1, ex1, ls1, es1, nt1, nb1, nj1, ar1, cw1, fa1⟩ := st1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := O1
  dsimp only at a1 a2 a3 a4 a5 a6 a7 le1
  subst a1 a2 a3 a4 a5 a6 a7
  flat at hD
  have up : ∀ {z : Nat} {o : Operand}, z ≠ 1 → z ≠ 2 → z ≠ 3 → lk vt vo z = some (i64, o) →
      lk ((2, i64) :: (1, i64) :: (3, i64) :: vt) ((2, wC p.seed) :: (1, wC W) :: (3, wC minN) :: vo) z = some (i64, o) :=
    fun h1 h2 h3 h => (lk_ne h2).trans ((lk_ne h1).trans ((lk_ne h3).trans h))
  have l2 : lk ((2, i64) :: (1, i64) :: (3, i64) :: vt) ((2, wC p.seed) :: (1, wC W) :: (3, wC minN) :: vo) 2 = some (i64, wC p.seed) := lk_eq
  have l1 : lk ((2, i64) :: (1, i64) :: (3, i64) :: vt) ((2, wC p.seed) :: (1, wC W) :: (3, wC minN) :: vo) 1 = some (i64, wC W) := (lk_ne (by decide)).trans lk_eq
  obtain ⟨_, st', h4, O, T, X, Cs⟩ := (fun ht e a b c => start_code (loopWorker (workerName f) (chunkK p)) nt1 (xs := extraVars p) (xo := xR p) W 0 (nO := nR p) (zO := wC p.seed)
      (wO := wC W) ht e a b c hD) rfl (by
        rcases hx with h | ⟨o, a, b, l, old⟩
        · exact .inl h
        · exact .inr ⟨o, a, b, up (by decide) (by decide) (by decide) l, old.mono (by dsimp only; omega) (Nat.le_refl _)⟩)
      (up (by decide) (by decide) (by decide) l0) l1 l2
  have at' : ∀ {z : Nat} {o : Operand}, z < 256 → lk ((2, i64) :: (1, i64) :: (3, i64) :: vt) ((2, wC p.seed) :: (1, wC W) :: (3, wC minN) :: vo) z = some (i64, o) →
      OpOldJ (nt1 + 3 * W) 0 o → Look st' i64 z o := fun hz l old =>
    ⟨(X _ (by omega)).trans l, old.mono (by rw [T]; omega) (by rw [O.uid]; exact Nat.zero_le _)⟩
  obtain ⟨Ls, E, len, K, bk, l, j, J⟩ := collect_code p W _ nt1 hw hf W 0 (nt1 + 3 * (0 + W)) (fun j _ h => hj j (by omega))
    ⟨O.uid, T, O.blk, O.arm, O.watch, O.fast, by rw [O.jps]; intro J hJ; cases hJ⟩
    Cs (at' (by decide) (up (by decide) (by decide) (by decide) l0) (h0.old.mono (by dsimp only; omega) (Nat.le_refl _)))
    (at' (by decide) l1 (.inr ⟨_, _, rfl⟩)) (at' (o := wC p.seed) (by decide) l2 (.inr ⟨_, _, rfl⟩)) (by decide) (by decide) h4 h2
  rw [Nat.zero_add] at K bk J
  refine ⟨nt1, E0, Ls, E, by omega, ok0, len, K, ?_, ?_⟩
  · rw [bk, O.blocks]; rfl
  · rw [j, O.jps]; exact J

theorem readOp_call {r : RegName} {g : GlobalSym} {a : List (LLVMType × Operand)} (h1 : g ≠ sizeOp) (h2 : g ≠ viewOp) (h3 : g ≠ LeanNative.Replace.readByte) :
    readOp (.call (some r) (.int .i64) g a) = [.call (some r) (.int .i64) g a] := by
  unfold readOp
  dsimp only
  split <;> first | rfl | simp only [h1, h2, h3, ite_false]

theorem parent_code {f : String} {p : Plan} {W minN : Nat} {sigs exts : Sigs} {g : LLVMFn} {xs : List String} (hc : codeOk p W = true) (hf : p.finish.fresh < 249)
    (h : lowerDeclToFn sigs (parDecl f p W minN) (externSigs := exts) = some (g, xs)) :
    ∃ b E0 Ls E, tR p + 2 ≤ b ∧ LastOk p (.reg (varReg 4 (tR p + 1))) E0 ∧ Ls.length = W ∧ Links p W (nR p) (wC W) E Ls 0 (b + 3 * W) (wC p.seed) ∧
      ({ onBlocks readOp g with blocks := (onBlocks readOp g).blocks.map fun b => { b with body := b.body.map (redirect f) } } : LLVMFn) =
      { retTy := retT p, name := f, params := [argR p], blocks := parentBlocks f p W minN b E0 E (Ls.map Link.low) } := by
  have key : ∃ s1 s2 bs, (∃ st F B, st.nextTmp = tR p ∧ Off {} st ∧ Look st i64 0 (nR p) ∧ Extra st (extraVars p) (xR p) ∧
      lowerCodeCFG (retT p) F "entry" [] (headI p) st (parBody f p W minN) = some s1 ∧
      drainDeferredJPs (retT p) B B s1 = some s2) ∧ attachJPPhis s2 = some bs ∧
      g = { retTy := retT p, name := f, params := [argR p], blocks := applyLatchMarks (latchPreds s2.allJps) bs } := by
    cases p with
    | sum e =>
      obtain ⟨s1, s2, bs, h1, h2, h3, h4⟩ := lower_one (p := { id := 0, ty := i64 }) rfl rfl h
      exact ⟨s1, s2, bs, ⟨start sigs exts { id := 0, ty := i64 }, _, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, look_start _ _ _, .inl ⟨rfl, rfl⟩, h1, h2⟩, h3, h4⟩
    | fold Fo =>
      obtain ⟨s1, s2, bs, h1, h2, h3, h4⟩ := lower_one (p := { id := 5, ty := .obj, borrow := true }) rfl (by simp [parDecl, guardedCountdown, i64]) h
      have hr : llvmTypeOfLNIR (parDecl f (.fold Fo) W minN).retTy = retT (.fold Fo) := by
        show llvmTypeOfLNIR (Plan.ret (.fold Fo)) = _
        rw [scal_ret]; rfl
      rw [hr] at h1 h2 h4
      dsimp only [parDecl, start] at h1
      flat at h1
      obtain ⟨_, e1, h1⟩ := (fun hx => peel_call (args_one (t := .obj) (o := .reg (varReg 5 0)) hx) h1) rfl
      flat at h1
      obtain ⟨_, e2, h1⟩ := (fun hx => peel_call (args_one (t := .obj) (o := .reg (varReg 5 0)) hx) h1) rfl
      flat at h1
      refine ⟨s1, s2, bs, ⟨_, _, _, ?_, ?_, ?_, ?_, h1, h2⟩, h3, h4⟩
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, .inl ⟨_, rfl, .inl (.inl ⟨0, 1, by dsimp only; decide, rfl⟩)⟩⟩
      · exact .inr ⟨_, rfl, rfl, rfl, .inl ⟨_, rfl, .inl (.inl ⟨6, 2, by dsimp only; decide, rfl⟩)⟩⟩
  obtain ⟨s1, s2, bs, ⟨st, F, B, k1, k2, k3, k4, h1, h2⟩, h3, rfl⟩ := key
  obtain ⟨b, E0, Ls, E, hb, ok0, len, K, bk, J⟩ := body_code hc hf k1 k2 k3 k4 h1 h2
  refine ⟨b, E0, Ls, E, hb, ok0, len, K, ?_⟩
  replace h3 : s2.blocks.mapM (att s2.allJps) = some bs := h3
  have a0 : [firstB p (headI p) minN, seqB p f E0].mapM (att s2.allJps) = some [firstB p (headI p) minN, seqB p f E0] := by
    simp only [List.mapM_cons, List.mapM_nil]
    rw [att_no (fun u => entry_ne_jpLabel _), att_no (b := seqB p f E0) (fun u => blkLabel_ne_jpLabel _ _)]; rfl
  have Fd := J.found [] (by simp)
  rw [List.nil_append] at Fd
  rw [bk, List.mapM_append, a0, att_stage Ls 0 _ (lbl := blkLabel 1) (phis := []) Fd (fun body term => att_no fun u => blkLabel_ne_jpLabel _ _)] at h3
  obtain rfl := Option.some.inj h3
  rw [J.back, applyLatchMarks_nil]
  simp only [onBlocks, List.map_map]
  rw [show ((fun b : LLVMBlock => { b with body := b.body.map (redirect f) }) ∘ fun b => { b with body := b.body.flatMap readOp }) = redir f from rfl]
  rw [List.map_append, redir_stage f b Ls 0 _ K, show low (startC ..) = _ from Kept.all (startC_kept _ _ _ _ _ _ _ _), redir_start]
  have c0 : redir f (firstB p (headI p) minN) = firstB p (low (headI p)) minN := by
    have : (low (headI p)).map (redirect f) = low (headI p) := by
      refine redir_calls f fun i hi => ?_
      cases p with
      | sum => cases hi
      | fold =>
        simp +decide [headI, low, readOp] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> rfl
    simp only [redir, firstB, low, List.flatMap_append, List.map_append]
    rw [show (List.flatMap readOp (headI p)).map (redirect f) = _ from this]
    rfl
  have c1 : redir f (seqB p f E0) = seqB p f E0 := by
    obtain ⟨h7, h8⟩ := seq_other f
    have k : ∀ a, readOp (.call (some (varReg 4 (tR p + 1))) (.int .i64) (seqName f) a) = [.call (some (varReg 4 (tR p + 1))) (.int .i64) (seqName f) a] := by
      have hb : seqName f ≠ LeanNative.Replace.readByte := fun e => by
        have h := congrArg (fun s : String => s.toList.count 'q') e
        simp only [seqName, String.toList_append, List.count_append] at h
        exact absurd h (by simp +decide [LeanNative.Replace.readByte])
      have hs : seqName f ≠ sizeOp ∧ seqName f ≠ viewOp := by
        constructor <;>
        · intro e
          have h := congrArg (fun s : String => s.toList.count 'q') e
          simp only [seqName, String.toList_append, List.count_append] at h
          exact absurd h (by simp +decide [sizeOp, viewOp])
      exact fun a => readOp_call hs.1 hs.2 hb
    simp only [redir, seqB, low, List.flatMap_cons, k, List.map_append, List.map_cons, List.map_nil, redirect_other h7 h8]
    rw [readOp_id ok0.calls, redir_calls f ok0.calls]; rfl
  simp only [List.map_cons, List.map_nil, c0, c1]
  rfl

end ThreadRules.LL
