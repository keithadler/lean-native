import LeanNative.Roadmap.Replace.LowerSpec
import LeanNative.Roadmap.Replace.Lower

/-! # Step 2a: `lower` meets `LowerSpec` -/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-! ## Environments -/

theorem lookup_bind (env : VarEnv) (x y : Nat) (v : Semantics.Val) :
    (env.bind x v).lookup? y = if y = x then some v else env.lookup? y := by
  unfold VarEnv.bind VarEnv.lookup?
  by_cases h : y = x
  · simp [h]
  · have h' : ¬ x = y := fun e => h e.symm
    simp only [List.find?_cons, h, ite_false, beq_eq_false_iff_ne.mpr h']
    congr 1
    rw [List.find?_filter]
    congr 1
    funext p
    by_cases hp : p.1 = y <;> simp [hp, h]

/-- `env'` has the bindings of `env` below `c`. -/
def Agree (c : Nat) (env env' : VarEnv) : Prop := ∀ x, x < c → env'.lookup? x = env.lookup? x

theorem Agree.refl (c env) : Agree c env env := fun _ _ => rfl

theorem Agree.trans {c c' e1 e2 e3} (h : c ≤ c') (h1 : Agree c e1 e2) (h2 : Agree c' e2 e3) :
    Agree c e1 e3 := fun x hx => (h2 x (Nat.lt_of_lt_of_le hx h)).trans (h1 x hx)

theorem Agree.bind {c d env v} (h : c ≤ d) : Agree c env (env.bind d v) := fun x hx => by
  rw [lookup_bind, ite_eq_right (by omega)]

/-! ## Primitive operations on words -/

@[simp] theorem i64_beq : (ScalarTy.i64 == ScalarTy.i64) = true := rfl

@[simp] theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  show x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem prim_op (op : Op) (x y : UInt64) (h : Heap) :
    evalPrimOp op.prim [word x, word y] h = some (word (op.eval x y)) := by
  cases op <;> simp [Op.prim, Op.eval, evalPrimOp, word]
  · intro hy; simp [hy]
  · intro hy; simp [hy]

/-- The word that a comparison leaves. -/
def bit (b : Bool) : Semantics.Val := .word .i1 (if b then 1#64 else 0#64)

theorem prim_cmp (c : Cmp) (x y : UInt64) (h : Heap) :
    evalPrimOp c.prim [word x, word y] h = some (bit (c.eval x y)) := by
  cases c <;> simp [Cmp.prim, Cmp.eval, evalPrimOp, word, bit, UInt64.lt_iff_toBitVec_lt,
    UInt64.le_iff_toBitVec_le, BitVec.ult_eq_decide, BitVec.ule_eq_decide, BitVec.lt_def,
    BitVec.le_def, ← UInt64.toBitVec_inj]

theorem prim_select (b : Bool) (x y : UInt64) (h : Heap) :
    evalPrimOp (.select .i64) [bit b, word x, word y] h = some (word (if b then x else y)) := by
  have h0 : ScalarTy.i1.clamp 0#64 = 0#64 := rfl
  have h1 : ScalarTy.i1.clamp 1#64 = 1#64 := rfl
  cases b <;> simp [evalPrimOp, word, bit, h0, h1]

/-! ## Expressions -/

/-- What an environment must hold for the code of an expression; everything lies below `c`. -/
structure Holds (ps : List Ty) (vs : List Val) (ai aa : Bool) (iv av : Nat) (i a : UInt64)
    (c : Nat) (env : VarEnv) : Prop where
  param : ∀ p, ps[p]? = some .u64 → p < c ∧ env.lookup? p = some (word (arg vs p).word)
  idx : ai = true → iv < c ∧ env.lookup? iv = some (word i)
  acc : aa = true → av < c ∧ env.lookup? av = some (word a)

theorem Holds.mono {ps vs ai aa iv av i a c c' env env'}
    (H : Holds ps vs ai aa iv av i a c env) (hc : c ≤ c') (ha : Agree c env env') :
    Holds ps vs ai aa iv av i a c' env' where
  param p hp := have h := H.param p hp; ⟨by omega, (ha _ h.1).trans h.2⟩
  idx hi := have h := H.idx hi; ⟨by omega, (ha _ h.1).trans h.2⟩
  acc hi := have h := H.acc hi; ⟨by omega, (ha _ h.1).trans h.2⟩

theorem code_ok {P : ProgEnv} {jps : JPEnv} {h : Heap} {Q : Semantics.Val → Heap → Prop}
    {ps vs ai aa iv av i a} (hs : ∀ p : Nat, ps[p]? ≠ some Ty.arr64) (e : Exp) :
    ∀ (c : Nat) (k : Nat → Nat → Code) (env : VarEnv),
      e.wf ps ai aa = true → Holds ps vs ai aa iv av i a c env →
      (∀ env' v c', c ≤ c' → Agree c env env' → v < c' →
        env'.lookup? v = some (word (e.eval vs i a)) → OmniEval P env' jps h (k v c') Q) →
      OmniEval P env jps h (e.code iv av c k) Q := by
  induction e with
  | lit n =>
    intro c k env _ _ hk
    refine .letLit (hk _ _ _ (by omega) (Agree.bind (Nat.le_refl _)) (by omega) ?_)
    simp [lookup_bind, evalLit, word, Exp.eval]; rfl
  | param p =>
    intro c k env hw H hk
    have := H.param p (by simpa [Exp.wf] using hw)
    exact hk _ _ _ (Nat.le_refl _) (Agree.refl _ _) this.1 this.2
  | idx =>
    intro c k env hw H hk
    exact hk _ _ _ (Nat.le_refl _) (Agree.refl _ _) (H.idx hw).1 (H.idx hw).2
  | acc =>
    intro c k env hw H hk
    exact hk _ _ _ (Nat.le_refl _) (Agree.refl _ _) (H.acc hw).1 (H.acc hw).2
  | bin op a b iha ihb =>
    intro c k env hw H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    refine iha _ _ _ hw.1 H fun e1 x c1 l1 g1 lx hx => ?_
    refine ihb _ _ _ hw.2 (H.mono l1 g1) fun e2 y c2 l2 g2 ly hy => ?_
    refine .letOp (argVals := [word _, word _]) (by simp [g2 x lx, hx, hy]; exact ⟨rfl, rfl⟩)
      (prim_op ..) ?_
    refine hk _ _ _ (by omega) ((g1.trans l1 g2).trans (by omega) (Agree.bind (Nat.le_refl _)))
      (by omega) ?_
    simp [lookup_bind, Exp.eval]
  | ite cmp a b t e iha ihb iht ihe =>
    intro c k env hw H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨wa, wb⟩, wt⟩, we⟩ := hw
    refine iha _ _ _ wa H fun e1 x c1 l1 g1 lx hx => ?_
    have H1 := H.mono l1 g1
    refine ihb _ _ _ wb H1 fun e2 y c2 l2 g2 ly hy => ?_
    have H2 := H1.mono l2 g2
    refine iht _ _ _ wt H2 fun e3 u c3 l3 g3 lu hu => ?_
    have H3 := H2.mono l3 g3
    refine ihe _ _ _ we H3 fun e4 w c4 l4 g4 lw hw => ?_
    have hx4 : e4.lookup? x = _ :=
      (g4 x (by omega)).trans ((g3 x (by omega)).trans ((g2 x lx).trans hx))
    have hy4 : e4.lookup? y = _ := (g4 y (by omega)).trans ((g3 y ly).trans hy)
    have hu4 : e4.lookup? u = _ := (g4 u lu).trans hu
    refine .letOp (argVals := [word _, word _]) (by simp [hx4, hy4]; exact ⟨rfl, rfl⟩)
      (prim_cmp ..) ?_
    refine .letOp (argVals := [bit _, word _, word _])
      (by simp [lookup_bind, Nat.ne_of_lt lw, Nat.ne_of_lt (Nat.lt_of_lt_of_le lu l4), hu4, hw]
          exact ⟨rfl, rfl, rfl⟩)
      (prim_select ..) ?_
    have g : Agree c env e4 :=
      ((g1.trans l1 g2).trans (by omega) g3).trans (by omega) g4
    refine hk _ _ _ (by omega) ((g.trans (by omega) (Agree.bind (Nat.le_refl _))).trans
      (by omega) (Agree.bind (Nat.le_succ _))) (by omega) ?_
    simp [lookup_bind, Exp.eval]
  | size p =>
    intro c k env hw
    exact absurd (by simpa [Exp.wf] using hw) (hs p)
  | read p j =>
    intro c k env hw
    simp only [Exp.wf, Bool.and_eq_true] at hw
    exact absurd (by simpa using hw.1) (hs p)

/-! ## The loop -/

/-- The accumulator after `j` turns. -/
def K.after (k : K) (vs : List Val) (z : UInt64) (j : Nat) : UInt64 :=
  j.fold (fun i _ a => k.step.eval vs (UInt64.ofNat i) a) z

theorem K.after_succ (k : K) (vs z j) :
    k.after vs z (j + 1) = k.step.eval vs (UInt64.ofNat j) (k.after vs z j) := by
  simp [K.after, Nat.fold_succ]

theorem guard_ult {env : VarEnv} {h : Heap} {a b : Nat} {x y : UInt64}
    (ha : env.lookup? a = some (word x)) (hb : env.lookup? b = some (word y)) :
    evalGuard (.wordUlt .i64 a b) env h = some (Cmp.lt.eval x y) := by
  simp [evalGuard, ha, hb, word, Cmp.eval, UInt64.lt_iff_toBitVec_lt, BitVec.ult_eq_decide,
    BitVec.lt_def]

/-- One jump to the loop, with `m` turns left. -/
theorem loop_ok {P : ProgEnv} {k : K} {vs : List Val} {h : Heap} {cap : VarEnv} {capJps : JPEnv}
    {nv c : Nat} {n z : UInt64} (hs : ∀ p : Nat, k.params[p]? ≠ some Ty.arr64)
    (hw : k.wf = true) (H : Holds k.params vs false false 0 0 0 0 c cap)
    (hn : nv < c) (hnv : cap.lookup? nv = some (word n)) (m : Nat) :
    ∀ (j : Nat) (env : VarEnv) (jps : JPEnv) (x y : Nat), j + m = n.toNat →
      env.lookup? x = some (word (UInt64.ofNat j)) →
      env.lookup? y = some (word (k.after vs z j)) →
      jps.find? (fun e => e.id == 0) =
        some (.mk 0 (loopParams c) cap capJps (k.turn nv c (c + 1) (c + 2))) →
      OmniEval P env jps h (.jmp 0 [x, y])
        (fun v t => v = word (k.result.eval vs 0 (k.after vs z n.toNat)) ∧ t = h) := by
  simp only [K.wf, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨_, _⟩, wstep⟩, wres⟩ := hw
  have hn64 := n.toNat_lt
  induction m with
  | zero =>
    intro j env jps x y hj hx hy hf
    refine .jmp (argVals := [word _, word _]) (by simp [hx, hy]; exact ⟨rfl, rfl⟩) hf rfl ?_
    have hlt : Cmp.lt.eval (UInt64.ofNat j) n = false := by
      simp [Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
    refine .guardFalse (hlt ▸ guard_ult (by simp [lookup_bind])
      (by simp [lookup_bind, Nat.ne_of_lt hn, Nat.ne_of_lt (Nat.lt_succ_of_lt hn), hnv])) ?_
    have hj' : j = n.toNat := by omega
    subst hj'
    refine code_ok (vs := vs) (ai := false) (aa := true) (i := 0) (a := k.after vs z n.toNat)
      hs _ _ _ _ wres ⟨fun p hp => ?_, nofun, fun _ => ?_⟩ fun e' v c' _ _ _ hv => ?_
    · have := H.param p hp
      refine ⟨by omega, ?_⟩
      simp only [lookup_bind]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact this.2
    · exact ⟨by omega, by simp [lookup_bind]⟩
    · exact .ret hv rfl ⟨rfl, rfl⟩
  | succ m ih =>
    intro j env jps x y hj hx hy hf
    refine .jmp (argVals := [word _, word _]) (by simp [hx, hy]; exact ⟨rfl, rfl⟩) hf rfl ?_
    have hlt : Cmp.lt.eval (UInt64.ofNat j) n = true := by
      simp [Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
    refine .guardTrue (hlt ▸ guard_ult (by simp [lookup_bind])
      (by simp [lookup_bind, Nat.ne_of_lt hn, Nat.ne_of_lt (Nat.lt_succ_of_lt hn), hnv])) ?_
    refine code_ok (vs := vs) (ai := true) (aa := true) (i := UInt64.ofNat j)
      (a := k.after vs z j) hs _ _ _ _ wstep ⟨fun p hp => ?_, fun _ => ?_, fun _ => ?_⟩
      fun e' v c' l g lv hv => ?_
    · have := H.param p hp
      refine ⟨by omega, ?_⟩
      simp only [lookup_bind]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact this.2
    · simp [lookup_bind] <;> omega
    · simp [lookup_bind]
    · have hi : e'.lookup? c = some (word (UInt64.ofNat j)) := by
        rw [g c (by omega)]; simp [lookup_bind] <;> omega
      refine .letLit (.letOp (argVals := [word (UInt64.ofNat j), word 1]) ?_ (prim_op .add ..) ?_)
      · simp [lookup_bind, Nat.ne_of_lt (show c < c' by omega), hi, evalLit, word]
      · refine ih (j + 1) _ _ _ _ (by omega) ?_ ?_ (by simp [JPEntry.id])
        · simp [lookup_bind, Op.eval]
        · simp only [lookup_bind]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), hv, K.after_succ]

/-! ## Parameters -/

theorem paramsFrom_bind (ts : List Ty) : ∀ (s : Nat) (xs : List UInt64) (env : VarEnv),
    xs.length = ts.length → ∃ env', bindParamList (paramsFrom s ts) (xs.map word) env = some env' ∧
      Agree s env env' ∧
      ∀ p, p < ts.length → env'.lookup? (s + p) = some (word (arg (xs.map Val.u64) p).word) := by
  induction ts with
  | nil =>
    intro s xs env hl
    cases xs with
    | nil => exact ⟨env, rfl, Agree.refl _ _, nofun⟩
    | cons => simp at hl
  | cons t ts ih =>
    intro s xs env hl
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hid : (t.param s).id = s := by cases t <;> rfl
      obtain ⟨env', hb, ha, hp⟩ := ih (s + 1) xs (env.bind s (word x)) (by simpa using hl)
      refine ⟨env', by simpa [paramsFrom, bindParamList, hid] using hb,
        (Agree.bind (Nat.le_refl _)).trans (Nat.le_succ _) ha, fun p hlt => ?_⟩
      cases p with
      | zero => rw [Nat.add_zero, ha s (by omega), lookup_bind, ite_eq_left rfl]; rfl
      | succ p =>
        have := hp p (by simpa using hlt)
        rwa [show s + 1 + p = s + (p + 1) by omega] at this

theorem paramsFrom_ids (ts : List Ty) : ∀ s,
    (paramsFrom s ts).map (·.id) = List.range' s ts.length := by
  induction ts with
  | nil => intro s; rfl
  | cons t ts ih => intro s; cases t <;> simp [paramsFrom, Ty.param, ih, List.range'_succ]

theorem paramsFrom_sig (ts : List Ty) : ∀ s, ts.all (· == .u64) = true →
    (paramsFrom s ts).map (fun p => (p.ty, p.borrow)) = ts.map fun _ => (i64, false) := by
  induction ts with
  | nil => intro s _; rfl
  | cons t ts ih =>
    intro s h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [paramsFrom, h.1, Ty.param, ih _ h.2]

theorem scalar_no_arr {k : K} (h : k.scalar = true) (p : Nat) : k.params[p]? ≠ some Ty.arr64 := by
  intro hp
  have := List.all_eq_true.mp h _ (List.mem_of_getElem? hp)
  simp at this

/-! ## The code is word-only -/

theorem scalar_refl (t : ScalarTy) : (t == t) = true := by cases t <;> rfl

instance : ReflBEq ScalarTy := ⟨scalar_refl _⟩

theorem lookup_cons (vars : List (VarId × ScalarTy)) (x y : Nat) (t : ScalarTy) :
    List.lookup y ((x, t) :: vars) = if y = x then some t else vars.lookup y := by
  by_cases h : y = x
  · simp [h]
  · simp only [List.lookup, beq_eq_false_iff_ne.mpr h, ite_eq_right h]

/-- `vars'` has the types of `vars` below `c`. -/
def Below (c : Nat) (vars vars' : List (VarId × ScalarTy)) : Prop :=
  ∀ x : Nat, x < c → vars'.lookup x = vars.lookup x

theorem Below.trans {c c' v1 v2 v3} (h : c ≤ c') (h1 : Below c v1 v2) (h2 : Below c' v2 v3) :
    Below c v1 v3 := fun x hx => (h2 x (Nat.lt_of_lt_of_le hx h)).trans (h1 x hx)

theorem Below.cons {c d : Nat} {vars t} (h : c ≤ d) : Below c vars ((d, t) :: vars) := fun x hx => by
  rw [lookup_cons, ite_eq_right (by omega)]

theorem wordCode_lit {vars jps k} {x : Nat} {n : BitVec 64}
    (h : wordCode ((x, .i64) :: vars) jps k = true) :
    wordCode vars jps (.letLit x i64 (.word .i64 n) k) = true := by
  simp only [wordCode, Bool.and_eq_true]
  exact ⟨rfl, h⟩

theorem wordCode_op {vars jps k op as r} {x : Nat} {args : List VarId}
    (ho : wordOp op = some (as, r)) (ha : args.map (vars.lookup ·) = as.map some)
    (h : wordCode ((x, r) :: vars) jps k = true) :
    wordCode vars jps (.letOp x (.scalar r) op args k) = true := by
  simp only [wordCode, ho, Bool.and_eq_true]
  exact ⟨⟨by cases r <;> rfl, by rw [ha]; exact BEq.rfl⟩, h⟩

theorem wordOp_prim (op : Op) : wordOp op.prim = some ([.i64, .i64], .i64) := by cases op <;> rfl

theorem wordOp_cmp (c : Cmp) : wordOp c.prim = some ([.i64, .i64], .i1) := by cases c <;> rfl

/-- The types that the code of an expression needs; everything lies below `c`. -/
structure Typed (ps : List Ty) (ai aa : Bool) (iv av c : Nat) (vars : List (VarId × ScalarTy)) :
    Prop where
  param : ∀ p : Nat, ps[p]? = some .u64 → p < c ∧ vars.lookup p = some .i64
  idx : ai = true → iv < c ∧ vars.lookup iv = some .i64
  acc : aa = true → av < c ∧ vars.lookup av = some .i64

theorem Typed.mono {ps ai aa iv av} {c c' : Nat} {vars vars'} (H : Typed ps ai aa iv av c vars)
    (hc : c ≤ c') (ha : Below c vars vars') : Typed ps ai aa iv av c' vars' where
  param p hp := have h := H.param p hp; ⟨by omega, (ha _ h.1).trans h.2⟩
  idx hi := have h := H.idx hi; ⟨by omega, (ha _ h.1).trans h.2⟩
  acc hi := have h := H.acc hi; ⟨by omega, (ha _ h.1).trans h.2⟩

theorem code_typed {jps ps ai aa iv av} (hs : ∀ p : Nat, ps[p]? ≠ some Ty.arr64) (e : Exp) :
    ∀ (c : Nat) (k : Nat → Nat → Code) (vars : List (VarId × ScalarTy)),
      e.wf ps ai aa = true → Typed ps ai aa iv av c vars →
      (∀ (vars' : List (VarId × ScalarTy)) (v c' : Nat), c ≤ c' → Below c vars vars' → v < c' →
        vars'.lookup v = some .i64 → wordCode vars' jps (k v c') = true) →
      wordCode vars jps (e.code iv av c k) = true := by
  induction e with
  | lit n =>
    intro c k vars _ _ hk
    exact wordCode_lit (hk _ _ _ (by omega) (Below.cons (Nat.le_refl _)) (by omega)
      (by simp))
  | param p =>
    intro c k vars hw H hk
    have := H.param p (by simpa [Exp.wf] using hw)
    exact hk _ _ _ (Nat.le_refl _) (fun _ _ => rfl) this.1 this.2
  | idx =>
    intro c k vars hw H hk
    exact hk _ _ _ (Nat.le_refl _) (fun _ _ => rfl) (H.idx hw).1 (H.idx hw).2
  | acc =>
    intro c k vars hw H hk
    exact hk _ _ _ (Nat.le_refl _) (fun _ _ => rfl) (H.acc hw).1 (H.acc hw).2
  | bin op a b iha ihb =>
    intro c k vars hw H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    refine iha _ _ _ hw.1 H fun e1 x c1 l1 g1 lx hx => ?_
    refine ihb _ _ _ hw.2 (H.mono l1 g1) fun e2 y c2 l2 g2 ly hy => ?_
    refine wordCode_op (wordOp_prim op) (by simp [g2 x lx, hx, hy]) ?_
    exact hk _ _ _ (by omega) ((g1.trans l1 g2).trans (by omega) (Below.cons (Nat.le_refl _)))
      (by omega) (by simp)
  | ite cmp a b t e iha ihb iht ihe =>
    intro c k vars hw H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨wa, wb⟩, wt⟩, we⟩ := hw
    refine iha _ _ _ wa H fun e1 x c1 l1 g1 lx hx => ?_
    have H1 := H.mono l1 g1
    refine ihb _ _ _ wb H1 fun e2 y c2 l2 g2 ly hy => ?_
    have H2 := H1.mono l2 g2
    refine iht _ _ _ wt H2 fun e3 u c3 l3 g3 lu hu => ?_
    refine ihe _ _ _ we (H2.mono l3 g3) fun e4 w c4 l4 g4 lw hw => ?_
    have hx4 : e4.lookup x = _ :=
      (g4 x (by omega)).trans ((g3 x (by omega)).trans ((g2 x lx).trans hx))
    have hy4 : e4.lookup y = _ := (g4 y (by omega)).trans ((g3 y ly).trans hy)
    have hu4 : e4.lookup u = _ := (g4 u lu).trans hu
    refine wordCode_op (wordOp_cmp cmp) (by simp [hx4, hy4]) ?_
    refine wordCode_op (as := [.i1, .i64, .i64]) rfl
      (by simp [lookup_cons, Nat.ne_of_lt lw, Nat.ne_of_lt (Nat.lt_of_lt_of_le lu l4), hu4, hw]) ?_
    have g : Below c vars e4 := ((g1.trans l1 g2).trans (by omega) g3).trans (by omega) g4
    exact hk _ _ _ (by omega) ((g.trans (by omega) (Below.cons (Nat.le_refl _))).trans
      (by omega) (Below.cons (Nat.le_succ _))) (by omega) (by simp)
  | size p =>
    intro c k vars hw
    exact absurd (by simpa [Exp.wf] using hw) (hs p)
  | read p j =>
    intro c k vars hw
    simp only [Exp.wf, Bool.and_eq_true] at hw
    exact absurd (by simpa using hw.1) (hs p)

theorem turn_typed {k : K} {vars} {nv c : Nat} (hs : ∀ p : Nat, k.params[p]? ≠ some Ty.arr64)
    (hw : k.wf = true) (H : Typed k.params false false 0 0 c vars) (hn : nv < c)
    (hnv : vars.lookup nv = some .i64) :
    wordCode ((c, .i64) :: (c + 1, .i64) :: vars) [(0, 2)] (k.turn nv c (c + 1) (c + 2)) = true := by
  simp only [K.wf, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨_, _⟩, wstep⟩, wres⟩ := hw
  have g : Below c vars ((c, .i64) :: (c + 1, .i64) :: vars) :=
    (Below.cons (Nat.le_succ _)).trans (Nat.le_refl _) (Below.cons (Nat.le_refl _))
  have hc : List.lookup c ((c, ScalarTy.i64) :: (c + 1, .i64) :: vars) = some .i64 := by
    simp
  have ha : List.lookup (c + 1) ((c, ScalarTy.i64) :: (c + 1, .i64) :: vars) = some .i64 := by
    simp [lookup_cons]
  have HT : ∀ ai d, c + 2 ≤ d →
      Typed k.params ai true c (c + 1) d ((c, .i64) :: (c + 1, .i64) :: vars) := fun ai d hd =>
    ⟨fun p hp => have h := H.param p hp; ⟨by omega, (g p h.1).trans h.2⟩,
      fun _ => ⟨by omega, hc⟩, fun _ => ⟨by omega, ha⟩⟩
  simp only [K.turn, wordCode, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [wordCond, hc, (g nv hn).trans hnv]; rfl
  · refine code_typed hs _ _ _ _ wstep (HT true _ (Nat.le_refl _)) fun e v d l b lv hv => ?_
    refine wordCode_lit (wordCode_op (as := [.i64, .i64]) rfl ?_ ?_)
    · simp [lookup_cons, Nat.ne_of_lt (show c < d by omega), (b c (by omega)).trans hc]
    · simp [wordCode, lookup_cons, Nat.ne_of_lt lv, Nat.ne_of_lt (Nat.lt_succ_of_lt lv), hv]
  · refine code_typed hs _ _ _ _ wres (HT false _ (by omega)) fun e v d l b lv hv => ?_
    simp [wordCode, hv]

theorem body_typed {k : K} {vars} (hw : k.wf = true) (hs : k.scalar = true)
    (H : Typed k.params false false 0 0 k.params.length vars) : wordCode vars [] k.body = true := by
  have hs' := scalar_no_arr hs
  have hw' := hw
  simp only [K.wf, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨wc, wi⟩, _⟩, _⟩ := hw'
  refine code_typed hs' _ _ _ _ wc H fun e1 nv c1 l1 g1 ln hn => ?_
  have H1 := H.mono l1 g1
  refine code_typed hs' _ _ _ _ wi H1 fun e2 zv c2 l2 g2 lz hz => ?_
  have H2 := H1.mono l2 g2
  have g : Below c2 e2 ((c2, .i64) :: e2) := Below.cons (Nat.le_refl _)
  have ht := turn_typed (c := c2 + 1) hs' hw (H2.mono (Nat.le_succ _) g) (by omega)
    ((g nv (by omega)).trans ((g2 nv ln).trans hn))
  refine wordCode_lit ?_
  simp only [wordCode, Bool.and_eq_true]
  refine ⟨⟨rfl, ht⟩, rfl, ?_⟩
  simp [lookup_cons, Nat.ne_of_lt lz, hz]

theorem paramsFrom_typed (ts : List Ty) : ∀ s p : Nat, p < ts.length →
    ((paramsFrom s ts).map fun q => (q.id, ScalarTy.i64)).lookup (s + p) = some .i64 := by
  induction ts with
  | nil => intro s p h; simp at h
  | cons t ts ih =>
    intro s p h
    have hid : (t.param s).id = s := by cases t <;> rfl
    simp only [paramsFrom, List.map_cons, hid, lookup_cons]
    cases p with
    | zero => simp
    | succ p =>
      rw [ite_eq_right (by omega), show s + (p + 1) = s + 1 + p by omega]
      exact ih _ _ (by simpa using h)

/-! ## The binders are distinct: they are `0, 1, 2, ...` in order -/

theorem glue (c a b : Nat) (l : List Nat) :
    List.range' c a ++ (List.range' (c + a) b ++ l) = List.range' c (a + b) ++ l := by
  rw [← List.append_assoc, List.range'_append_1]

theorem code_binders (e : Exp) : ∀ (iv av c : Nat) (k : Nat → Nat → Code) (l js : List Nat),
    (∀ v, binders (k v (c + e.fresh)) = (l, js)) →
    binders (e.code iv av c k) = (List.range' c e.fresh ++ l, js) := by
  induction e with
  | bin op a b iha ihb =>
    intro iv av c k l js hk
    have he : c + (Exp.bin op a b).fresh = c + a.fresh + b.fresh + 1 := by
      simp only [Exp.fresh]; omega
    rw [he] at hk
    refine (iha _ _ _ _ (List.range' (c + a.fresh) (b.fresh + 1) ++ l) js fun x => ?_).trans
      (by rw [glue]; rfl)
    refine (ihb _ _ _ _ (List.range' (c + a.fresh + b.fresh) 1 ++ l) js fun y => ?_).trans
      (by rw [glue])
    simp [binders, hk]
  | ite cmp a b t e iha ihb iht ihe =>
    intro iv av c k l js hk
    have he : c + (Exp.ite cmp a b t e).fresh =
        c + a.fresh + b.fresh + t.fresh + e.fresh + 2 := by
      simp only [Exp.fresh]; omega
    rw [he] at hk
    refine (iha _ _ _ _ (List.range' (c + a.fresh) (b.fresh + (t.fresh + (e.fresh + 2))) ++ l) js
      fun x => ?_).trans (by rw [glue]; simp only [Exp.fresh, Nat.add_assoc])
    refine (ihb _ _ _ _ (List.range' (c + a.fresh + b.fresh) (t.fresh + (e.fresh + 2)) ++ l) js
      fun y => ?_).trans (by rw [glue])
    refine (iht _ _ _ _ (List.range' (c + a.fresh + b.fresh + t.fresh) (e.fresh + 2) ++ l) js
      fun u => ?_).trans (by rw [glue])
    refine (ihe _ _ _ _ (List.range' (c + a.fresh + b.fresh + t.fresh + e.fresh) 2 ++ l) js
      fun w => ?_).trans (by rw [glue])
    simp [binders, hk, List.range'_succ]
  | _ =>
    intro iv av c k l js hk
    first
    | exact hk _
    | have := hk c; simp only [Exp.fresh] at this; simp [Exp.code, Exp.fresh, binders, this]

theorem turn_binders (k : K) (n i a c : Nat) : binders (k.turn n i a c) =
    (List.range' c (k.step.fresh + (2 + k.result.fresh)), []) := by
  have h1 := code_binders k.step i a c (fun s c => .letLit c i64 (.word .i64 1#64) <|
      .letOp (c + 1) i64 (.add .i64) [i, c] <| .jmp 0 [c + 1, s])
    (List.range' (c + k.step.fresh) 2) [] fun _ => rfl
  have h2 := code_binders k.result i a (c + k.step.fresh + 2) (fun r _ => .ret r) [] [] fun _ => rfl
  simp only [K.turn, binders, h1, h2, List.append_nil, List.range'_append_1]
  rw [Nat.add_assoc c, List.range'_append_1, Nat.add_assoc]

theorem body_binders (k : K) : ∃ m, binders k.body = (List.range' k.params.length m, [0]) := by
  let t := k.step.fresh + (2 + k.result.fresh)
  refine ⟨k.count.fresh + (k.init.fresh + (3 + t)), ?_⟩
  refine (code_binders k.count _ _ _ _ (List.range' (k.params.length + k.count.fresh)
    (k.init.fresh + (3 + t))) [0] fun n => ?_).trans (by rw [List.range'_append_1])
  refine (code_binders k.init _ _ _ _ (List.range' (k.params.length + k.count.fresh + k.init.fresh)
    (3 + t)) [0] fun z => ?_).trans (by rw [List.range'_append_1])
  simp only [binders, turn_binders, ← List.range'_append_1 (m := 3), List.append_nil]
  rfl

/-! ## The declaration -/

theorem lower_shape (name : String) (k : K) (hw : k.wf = true) (hs : k.scalar = true) :
    Shape name k (lower name k) where
  name_eq := rfl
  sig_eq := paramsFrom_sig _ _ hs
  ret_eq := rfl
  code_ok := body_typed hw hs ⟨fun p hp => by
    have hlt : p < k.params.length := (List.getElem?_eq_some_iff.mp hp).1
    exact ⟨hlt, Nat.zero_add p ▸ paramsFrom_typed k.params 0 p hlt⟩, nofun, nofun⟩
  vars_nodup := by
    obtain ⟨m, hm⟩ := body_binders k
    show ((paramsFrom 0 k.params).map (·.id) ++ (binders k.body).1).Nodup
    have h := List.range'_append_1 (s := 0) (m := k.params.length) (n := m)
    rw [Nat.zero_add] at h
    rw [paramsFrom_ids, hm, h]; exact List.nodup_range'
  jps_nodup := by
    obtain ⟨m, hm⟩ := body_binders k
    show (binders k.body).2.Nodup
    rw [hm]; simp
  not_recursive := rfl

theorem body_ok {P : ProgEnv} {k : K} {vs : List Val} {h : Heap} {env : VarEnv}
    (hw : k.wf = true) (hs : k.scalar = true)
    (H : Holds k.params vs false false 0 0 0 0 k.params.length env) :
    OmniEval P env [] h k.body (fun v t => v = word (k.run vs) ∧ t = h) := by
  have hs' := scalar_no_arr hs
  have hw' := hw
  simp only [K.wf, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨wc, wi⟩, _⟩, _⟩ := hw'
  refine code_ok hs' _ _ _ _ wc H fun e1 nv c1 l1 g1 ln hn => ?_
  have H1 := H.mono l1 g1
  refine code_ok hs' _ _ _ _ wi H1 fun e2 zv c2 l2 g2 lz hz => ?_
  have H2 := H1.mono l2 g2
  refine .letLit (.jp ?_)
  have g : ∀ v, Agree c2 e2 (e2.bind c2 v) := fun v => Agree.bind (Nat.le_refl _)
  refine loop_ok (n := k.count.eval vs 0 0) (z := k.init.eval vs 0 0) hs' hw
    (H2.mono (Nat.le_succ _) (g _)) (nv := nv) (by omega) ?_ _ 0 _ _ _ _ (Nat.zero_add _) ?_ ?_ rfl
  · rw [g _ nv (by omega), g2 nv ln, hn]
  · simp [lookup_bind, evalLit, word]
  · rw [g _ zv lz, hz]; rfl

theorem lower_ok : LowerSpec lower := by
  intro name k hw hs
  refine ⟨lower_shape name k hw hs, fun P hP env jps h vars xs dst rest Q hl hv hrest => ?_⟩
  obtain ⟨env', hb, _, hp⟩ := paramsFrom_bind k.params 0 xs [] hl
  refine .callInternal hv hP hb (body_ok (vs := xs.map Val.u64) hw hs ⟨fun p hp' => ?_, nofun, nofun⟩)
    fun v t ⟨ev, et⟩ => ?_
  · have hlt : p < k.params.length := (List.getElem?_eq_some_iff.mp hp').1
    exact ⟨hlt, by simpa using hp p hlt⟩
  · subst ev et; exact hrest

/-! ## Example -/

#eval lower "f" kDivisorSum

/-- One turn for `kDivisorSum`: one guard for the loop, the step, the next index, one jump. -/
example : (lower "f" kDivisorSum).body =
    .letLit 1 i64 (.word .i64 0) (.letLit 2 i64 (.word .i64 0)
      (.jp 0 [{ id := 3, name := "i", ty := i64 }, { id := 4, name := "acc", ty := i64 }]
        (.guard (.wordUlt .i64 3 0)
          (.letLit 5 i64 (.word .i64 1) (.letOp 6 i64 (.add .i64) [3, 5]
          (.letOp 7 i64 (.urem .i64) [0, 6] (.letLit 8 i64 (.word .i64 0)
          (.letLit 9 i64 (.word .i64 1) (.letOp 10 i64 (.add .i64) [3, 9]
          (.letOp 11 i64 (.add .i64) [4, 10]
          (.letOp 12 (.scalar .i1) (.eq .i64) [7, 8]
          (.letOp 13 i64 (.select .i64) [12, 11, 4]
          (.letLit 14 i64 (.word .i64 1) (.letOp 15 i64 (.add .i64) [3, 14]
          (.jmp 0 [15, 13]))))))))))))
          (.ret 4))
        (.jmp 0 [2, 1]))) := rfl

#print axioms lower_ok

end LeanNative.Replace
