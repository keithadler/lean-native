import LeanNative.Proofs.Replace.LowerSpec
import LeanNative.Transform.Replace.Lower

/-! # `lower` meets `LowerSpec` -/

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

/-- What an environment must hold for the code of an expression. `U` holds of the variables that may be used;
`base p` is the address word of the byte array `p`. -/
structure HoldsU (ps : List Ty) (vs : List Val) (base : Nat → UInt64) (ai aa : Bool) (iv av : Nat) (i a : UInt64)
    (U : Nat → Prop) (env : VarEnv) : Prop where
  param : ∀ p, ps[p]? = some .u64 → U p ∧ env.lookup? p = some (word (arg vs p).word)
  idx : ai = true → U iv ∧ env.lookup? iv = some (word i)
  acc : aa = true → U av ∧ env.lookup? av = some (word a)
  bytes : ∀ p, ps[p]? = some .bytes → U p ∧ env.lookup? p = some (word (base p))

/-- Everything lies below `c`. -/
abbrev Holds (ps : List Ty) (vs : List Val) (base : Nat → UInt64) (ai aa : Bool) (iv av : Nat) (i a : UInt64)
    (c : Nat) (env : VarEnv) : Prop := HoldsU ps vs base ai aa iv av i a (· < c) env

theorem HoldsU.mono {ps vs base ai aa iv av i a U env} {U' : Nat → Prop} {env' : VarEnv}
    (H : HoldsU ps vs base ai aa iv av i a U env) (hu : ∀ x, U x → U' x)
    (ha : ∀ x, U x → env'.lookup? x = env.lookup? x) : HoldsU ps vs base ai aa iv av i a U' env' where
  param p hp := have h := H.param p hp; ⟨hu _ h.1, (ha _ h.1).trans h.2⟩
  idx hi := have h := H.idx hi; ⟨hu _ h.1, (ha _ h.1).trans h.2⟩
  acc hi := have h := H.acc hi; ⟨hu _ h.1, (ha _ h.1).trans h.2⟩
  bytes p hp := have h := H.bytes p hp; ⟨hu _ h.1, (ha _ h.1).trans h.2⟩

theorem HoldsU.below {ps vs base ai aa iv av i a c c'} {env env' : VarEnv}
    (H : Holds ps vs base ai aa iv av i a c env) (hc : c ≤ c') (ha : Agree c env env') :
    Holds ps vs base ai aa iv av i a c' env' :=
  HoldsU.mono H (fun _ h => Nat.lt_of_lt_of_le h hc) fun x h => ha x h

/-- `readByte` at the address of an array gives its bytes, at every index inside and nowhere else. -/
def Reads (P : ProgEnv) (ps : List Ty) (vs : List Val) (base : Nat → UInt64) : Prop :=
  ∀ p, ps[p]? = some .bytes → P.decls.find? (·.name == readByte) = none ∧
    ∀ (i : UInt64), i.toNat < (arg vs p).size → ∀ (h : Heap) (Q : Semantics.Val → Heap → Prop),
      Q (word ((arg vs p).get i.toNat)) h → P.extCall readByte [word (base p), word i] h Q

/-- The code of `e` can be evaluated: only byte arrays are read, and only inside. Both branches of a
conditional are evaluated. -/
def Exp.Runs (ps : List Ty) (vs : List Val) (i a : UInt64) : Exp → Prop
  | .size _ => False
  | .read p j => ps[p]? = some .bytes ∧ j.Runs ps vs i a ∧ (j.eval vs i a).toNat < (arg vs p).size
  | .bin _ a' b => a'.Runs ps vs i a ∧ b.Runs ps vs i a
  | .ite _ a' b t e => a'.Runs ps vs i a ∧ b.Runs ps vs i a ∧ t.Runs ps vs i a ∧ e.Runs ps vs i a
  | _ => True

theorem Exp.runs_scalar {ps vs i a ai aa} (hs : ∀ t ∈ ps, t = Ty.u64) :
    ∀ e : Exp, e.wf ps ai aa = true → e.Runs ps vs i a := by
  have no : ∀ {p : Nat} {t : Ty}, ps[p]? = some t → t = .u64 := fun h => hs _ (List.mem_of_getElem? h)
  intro e
  induction e with
  | size p =>
    intro h; simp only [Exp.wf, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> cases no h
  | read p j =>
    intro h; simp only [Exp.wf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.1 with h | h <;> cases no h
  | bin op a b iha ihb => intro h; simp only [Exp.wf, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b t e iha ihb iht ihe =>
    intro h; simp only [Exp.wf, Bool.and_eq_true] at h
    exact ⟨iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2⟩
  | _ => intro _; trivial

theorem reads_scalar {P ps vs base} (hs : ∀ t ∈ ps, t = Ty.u64) : Reads P ps vs base := fun p hp => by
  cases hs _ (List.mem_of_getElem? hp)

/-- The code of `e` binds only `c, .., c + e.fresh - 1`. Variables below `c` and from `D` on keep their values. -/
theorem code_run {P : ProgEnv} {jps : JPEnv} {h : Heap} {Q : Semantics.Val → Heap → Prop}
    {ps vs base ai aa iv av i a} (hr : Reads P ps vs base) (D : Nat) (e : Exp) :
    ∀ (U : Nat → Prop) (c : Nat) (k : Nat → Nat → Code) (env : VarEnv),
      e.wf ps ai aa = true → e.Runs ps vs i a → (∀ x, U x → x < c ∨ D ≤ x) → c + e.fresh ≤ D →
      HoldsU ps vs base ai aa iv av i a U env →
      (∀ env' v c', c' = c + e.fresh → (∀ x, x < c ∨ D ≤ x → env'.lookup? x = env.lookup? x) →
        (U v ∨ (c ≤ v ∧ v < c')) →
        env'.lookup? v = some (word (e.eval vs i a)) → OmniEval P env' jps h (k v c') Q) →
      OmniEval P env jps h (e.code iv av c k) Q := by
  have new : ∀ (env : VarEnv) (c : Nat) (v : Semantics.Val), c < D → ∀ x, x < c ∨ D ≤ x →
      (env.bind c v).lookup? x = env.lookup? x := fun env c v hd x hx => by
    rw [lookup_bind, ite_eq_right (by omega)]
  induction e with
  | lit n =>
    intro U c k env _ _ _ hD _ hk
    simp only [Exp.fresh] at hD
    refine .letLit (hk _ _ _ rfl (new _ _ _ (by omega)) (.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩) ?_)
    simp [lookup_bind, evalLit, word, Exp.eval]; rfl
  | param p =>
    intro U c k env hw _ _ _ H hk
    have := H.param p (by simpa [Exp.wf] using hw)
    exact hk _ _ _ rfl (fun _ _ => rfl) (.inl this.1) this.2
  | idx =>
    intro U c k env hw _ _ _ H hk
    exact hk _ _ _ rfl (fun _ _ => rfl) (.inl (H.idx hw).1) (H.idx hw).2
  | acc =>
    intro U c k env hw _ _ _ H hk
    exact hk _ _ _ rfl (fun _ _ => rfl) (.inl (H.acc hw).1) (H.acc hw).2
  | bin op a b iha ihb =>
    intro U c k env hw hn hu hD H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    simp only [Exp.fresh] at hD hk
    refine iha U _ _ _ hw.1 hn.1 hu (by omega) H fun e1 x c1 l1 g1 lx hx => ?_
    refine ihb (fun z => U z ∨ (c ≤ z ∧ z < c1)) _ _ _ hw.2 hn.2
      (fun z hz => by rcases hz with hz | hz
                      · have := hu z hz; omega
                      · omega) (by omega)
      (H.mono (fun _ => .inl) fun z hz => g1 z (hu z hz)) fun e2 y c2 l2 g2 ly hy => ?_
    have hx2 : e2.lookup? x = _ := (g2 x (by rcases lx with lx | lx
                                             · have := hu x lx; omega
                                             · omega)).trans hx
    refine .letOp (argVals := [word _, word _]) (by simp [hx2, hy]; exact ⟨rfl, rfl⟩)
      (prim_op ..) ?_
    refine hk _ _ _ (by omega) (fun z hz => ?_) (.inr ⟨by omega, Nat.lt_succ_self _⟩) ?_
    · rw [new _ _ _ (by omega) _ (by omega), g2 z (by omega), g1 z hz]
    · simp [lookup_bind, Exp.eval]
  | ite cmp a b t e iha ihb iht ihe =>
    intro U c k env hw hn hu hD H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    simp only [Exp.fresh] at hD hk
    obtain ⟨⟨⟨wa, wb⟩, wt⟩, we⟩ := hw
    obtain ⟨na, nb, nt, ne⟩ := hn
    refine iha U _ _ _ wa na hu (by omega) H fun e1 x c1 l1 g1 lx hx => ?_
    have H1 := H.mono (U' := fun z => U z ∨ (c ≤ z ∧ z < c1)) (fun _ => .inl) fun z hz => g1 z (hu z hz)
    have hu1 : ∀ z, (U z ∨ (c ≤ z ∧ z < c1)) → z < c1 ∨ D ≤ z := fun z hz => by
      rcases hz with hz | hz
      · have := hu z hz; omega
      · omega
    refine ihb _ _ _ _ wb nb hu1 (by omega) H1 fun e2 y c2 l2 g2 ly hy => ?_
    have H2 := H1.mono (U' := fun z => (U z ∨ (c ≤ z ∧ z < c1)) ∨ (c1 ≤ z ∧ z < c2)) (fun _ => .inl)
      fun z hz => g2 z (hu1 z hz)
    have hu2 : ∀ z, ((U z ∨ (c ≤ z ∧ z < c1)) ∨ (c1 ≤ z ∧ z < c2)) → z < c2 ∨ D ≤ z := fun z hz => by
      rcases hz with hz | hz
      · have := hu1 z hz; omega
      · omega
    refine iht _ _ _ _ wt nt hu2 (by omega) H2 fun e3 u c3 l3 g3 lu hu' => ?_
    have H3 := H2.mono (U' := fun z => ((U z ∨ (c ≤ z ∧ z < c1)) ∨ (c1 ≤ z ∧ z < c2)) ∨ (c2 ≤ z ∧ z < c3)) (fun _ => .inl)
      fun z hz => g3 z (hu2 z hz)
    have hu3 : ∀ z, (((U z ∨ (c ≤ z ∧ z < c1)) ∨ (c1 ≤ z ∧ z < c2)) ∨ (c2 ≤ z ∧ z < c3)) → z < c3 ∨ D ≤ z := fun z hz => by
      rcases hz with hz | hz
      · have := hu2 z hz; omega
      · omega
    refine ihe _ _ _ _ we ne hu3 (by omega) H3 fun e4 w c4 l4 g4 lw hw => ?_
    have px := hu1 x lx
    have py := hu2 y ly
    have pu := hu3 u lu
    have pw : w < c4 ∨ D ≤ w := by
      rcases lw with lw | lw
      · have := hu3 w lw; omega
      · omega
    have hx4 : e4.lookup? x = _ :=
      (g4 x (by omega)).trans ((g3 x (by omega)).trans ((g2 x px).trans hx))
    have hy4 : e4.lookup? y = _ := (g4 y (by omega)).trans ((g3 y py).trans hy)
    have hu4 : e4.lookup? u = _ := (g4 u pu).trans hu'
    refine .letOp (argVals := [word _, word _]) (by simp [hx4, hy4]; exact ⟨rfl, rfl⟩)
      (prim_cmp ..) ?_
    refine .letOp (argVals := [bit _, word _, word _])
      (by simp [lookup_bind, show ¬ w = c4 by omega, show ¬ u = c4 by omega, hu4, hw]
          exact ⟨rfl, rfl, rfl⟩)
      (prim_select ..) ?_
    refine hk _ _ _ (by omega) (fun z hz => ?_) (.inr ⟨by omega, by omega⟩) ?_
    · rw [new _ _ _ (by omega) _ (by omega), new _ _ _ (by omega) _ (by omega), g4 z (by omega), g3 z (by omega),
        g2 z (by omega), g1 z hz]
    · simp [lookup_bind, Exp.eval]
  | size p => intro U c k env _ hn; exact hn.elim
  | read p j ih =>
    intro U c k env hw hn hu hD H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    simp only [Exp.fresh] at hD hk
    obtain ⟨hp, hn, hin⟩ := hn
    refine ih U _ _ _ hw.2 hn hu (by omega) H fun e1 x c1 l1 g1 lx hx => ?_
    have hb := H.bytes p hp
    refine .callExtern (argVals := [word (base p), word (j.eval vs i a)])
      (Qmid := fun v t => v = word ((arg vs p).get (j.eval vs i a).toNat) ∧ t = h)
      (by simp [g1 p (hu p hb.1), hb.2, hx]) (hr p hp).1 ((hr p hp).2 _ hin _ _ ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine hk _ _ _ (by omega) (fun z hz => ?_) (.inr ⟨by omega, Nat.lt_succ_self _⟩) ?_
    · rw [new _ _ _ (by omega) _ (by omega), g1 z hz]
    · simp [lookup_bind, Exp.eval]

theorem code_ok {P : ProgEnv} {jps : JPEnv} {h : Heap} {Q : Semantics.Val → Heap → Prop}
    {ps vs base ai aa iv av i a} (hr : Reads P ps vs base) (e : Exp)
    (c : Nat) (k : Nat → Nat → Code) (env : VarEnv)
    (hw : e.wf ps ai aa = true) (hn : e.Runs ps vs i a) (H : Holds ps vs base ai aa iv av i a c env)
    (hk : ∀ env' v c', c ≤ c' → Agree c env env' → v < c' →
        env'.lookup? v = some (word (e.eval vs i a)) → OmniEval P env' jps h (k v c') Q) :
      OmniEval P env jps h (e.code iv av c k) Q :=
  code_run hr (c + e.fresh) e (· < c) c k env hw hn (fun _ => .inl) (Nat.le_refl _) H
    fun env' v c' hc g hv hl => hk env' v c' (by omega) (fun x hx => g x (.inl hx)) (by omega) hl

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

/-- The code of every part of the loop can be evaluated. -/
structure K.Runs (k : K) (vs : List Val) : Prop where
  count : k.count.Runs k.params vs 0 0
  init : k.init.Runs k.params vs 0 0
  step : ∀ j a, j < (k.count.eval vs 0 0).toNat → k.step.Runs k.params vs (UInt64.ofNat j) a
  result : ∀ a, k.result.Runs k.params vs 0 a

/-- One jump to the loop, with `m` turns left. -/
theorem loop_ok {P : ProgEnv} {k : K} {vs : List Val} {base} {h : Heap} {cap : VarEnv} {capJps : JPEnv}
    {nv c : Nat} {n z : UInt64} {fin : VarId → VarId → Code} {Q : Semantics.Val → Heap → Prop}
    (hr : Reads P k.params vs base)
    (hstep : ∀ j a, j < n.toNat → k.step.Runs k.params vs (UInt64.ofNat j) a)
    (hres : ∀ a, k.result.Runs k.params vs 0 a)
    (hfin : ∀ (env : VarEnv) (jps : JPEnv) r c, r < c →
      env.lookup? r = some (word (k.result.eval vs 0 (k.after vs z n.toNat))) → OmniEval P env jps h (fin r c) Q)
    (hw : k.wf = true) (H : Holds k.params vs base false false 0 0 0 0 c cap)
    (hn : nv < c) (hnv : cap.lookup? nv = some (word n)) (m : Nat) :
    ∀ (j : Nat) (env : VarEnv) (jps : JPEnv) (x y : Nat), j + m = n.toNat →
      env.lookup? x = some (word (UInt64.ofNat j)) →
      env.lookup? y = some (word (k.after vs z j)) →
      jps.find? (fun e => e.id == 0) =
        some (.mk 0 (loopParams c) cap capJps (k.turn nv c (c + 1) (c + 2) fin)) →
      OmniEval P env jps h (.jmp 0 [x, y]) Q := by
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
      hr _ _ _ _ wres (hres _) ⟨fun p hp => ?_, nofun, fun _ => ?_, fun p hp => ?_⟩ fun e' v c' _ _ lv hv => ?_
    · have := H.param p hp
      refine ⟨by have := this.1; omega, ?_⟩
      simp only [lookup_bind]
      rw [ite_eq_right (by have := this.1; omega), ite_eq_right (by have := this.1; omega)]; exact this.2
    · exact ⟨by omega, by simp [lookup_bind]⟩
    · have := H.bytes p hp
      refine ⟨by have := this.1; omega, ?_⟩
      simp only [lookup_bind]
      rw [ite_eq_right (by have := this.1; omega), ite_eq_right (by have := this.1; omega)]; exact this.2
    · exact hfin _ _ _ _ lv hv
  | succ m ih =>
    intro j env jps x y hj hx hy hf
    refine .jmp (argVals := [word _, word _]) (by simp [hx, hy]; exact ⟨rfl, rfl⟩) hf rfl ?_
    have hlt : Cmp.lt.eval (UInt64.ofNat j) n = true := by
      simp [Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
    refine .guardTrue (hlt ▸ guard_ult (by simp [lookup_bind])
      (by simp [lookup_bind, Nat.ne_of_lt hn, Nat.ne_of_lt (Nat.lt_succ_of_lt hn), hnv])) ?_
    refine code_ok (vs := vs) (ai := true) (aa := true) (i := UInt64.ofNat j)
      (a := k.after vs z j) hr _ _ _ _ wstep (hstep _ _ (by omega))
      ⟨fun p hp => ?_, fun _ => ?_, fun _ => ?_, fun p hp => ?_⟩
      fun e' v c' l g lv hv => ?_
    · have := H.param p hp
      refine ⟨by have := this.1; omega, ?_⟩
      simp only [lookup_bind]
      rw [ite_eq_right (by have := this.1; omega), ite_eq_right (by have := this.1; omega)]; exact this.2
    · exact ⟨by omega, by simp [lookup_bind] <;> omega⟩
    · exact ⟨by omega, by simp [lookup_bind]⟩
    · have := H.bytes p hp
      refine ⟨by have := this.1; omega, ?_⟩
      simp only [lookup_bind]
      rw [ite_eq_right (by have := this.1; omega), ite_eq_right (by have := this.1; omega)]; exact this.2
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
    | nil => exact ⟨env, rfl, fun _ _ => rfl, nofun⟩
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

theorem scalar_u64 {k : K} (h : k.scalar = true) : ∀ t ∈ k.params, t = Ty.u64 := fun t ht => by
  simpa using List.all_eq_true.mp h t ht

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

theorem wordCode_lit {b vars jps k} {x : Nat} {n : BitVec 64}
    (h : wordCode b ((x, .i64) :: vars) jps k = true) :
    wordCode b vars jps (.letLit x i64 (.word .i64 n) k) = true := by
  simp only [wordCode, Bool.and_eq_true]
  exact ⟨rfl, h⟩

theorem wordCode_op {b vars jps k op as r} {x : Nat} {args : List VarId}
    (ho : wordOp op = some (as, r)) (ha : args.map (vars.lookup ·) = as.map some)
    (h : wordCode b ((x, r) :: vars) jps k = true) :
    wordCode b vars jps (.letOp x (.scalar r) op args k) = true := by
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
  bytes : ∀ p : Nat, ps[p]? = some .bytes → p < c ∧ vars.lookup p = some .i64

/-- The code of `e` is word-only: no `size`, and with `r` reads of byte arrays only. -/
def Exp.low (r : Bool) (ps : List Ty) : Exp → Bool
  | .size _ => false
  | .read p j => r && ps[p]? == some .bytes && j.low r ps
  | .bin _ a b => a.low r ps && b.low r ps
  | .ite _ a b t e => a.low r ps && b.low r ps && t.low r ps && e.low r ps
  | _ => true

theorem Exp.low_scalar {ps ai aa} (r : Bool) (hs : ∀ t ∈ ps, t = Ty.u64) :
    ∀ e : Exp, e.wf ps ai aa = true → e.low r ps = true := by
  have no : ∀ {p : Nat} {t : Ty}, ps[p]? = some t → t = .u64 := fun h => hs _ (List.mem_of_getElem? h)
  intro e
  induction e with
  | size p =>
    intro h; simp only [Exp.wf, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> cases no h
  | read p j =>
    intro h; simp only [Exp.wf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.1 with h | h <;> cases no h
  | bin op a b iha ihb =>
    intro h; simp only [Exp.wf, Exp.low, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b t e iha ihb iht ihe =>
    intro h; simp only [Exp.wf, Exp.low, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨iha h.1.1.1, ihb h.1.1.2⟩, iht h.1.2⟩, ihe h.2⟩
  | _ => intro _; rfl

/-- The same for a loop. -/
def K.low (r : Bool) (k : K) : Bool :=
  k.count.low r k.params && k.init.low r k.params && k.step.low r k.params && k.result.low r k.params

theorem K.low_scalar {k : K} (r : Bool) (hw : k.wf = true) (hs : k.scalar = true) : k.low r = true := by
  simp only [K.wf, Bool.and_eq_true] at hw
  simp only [K.low, Bool.and_eq_true]
  have hs := scalar_u64 hs
  exact ⟨⟨⟨Exp.low_scalar r hs _ hw.1.1.1, Exp.low_scalar r hs _ hw.1.1.2⟩, Exp.low_scalar r hs _ hw.1.2⟩,
    Exp.low_scalar r hs _ hw.2⟩

theorem K.runs_scalar {k : K} {vs} (hw : k.wf = true) (hs : k.scalar = true) : k.Runs vs := by
  simp only [K.wf, Bool.and_eq_true] at hw
  have hs := scalar_u64 hs
  exact ⟨Exp.runs_scalar hs _ hw.1.1.1, Exp.runs_scalar hs _ hw.1.1.2, fun _ _ _ => Exp.runs_scalar hs _ hw.1.2,
    fun _ => Exp.runs_scalar hs _ hw.2⟩

theorem Typed.mono {ps ai aa iv av} {c c' : Nat} {vars vars'} (H : Typed ps ai aa iv av c vars)
    (hc : c ≤ c') (ha : Below c vars vars') : Typed ps ai aa iv av c' vars' where
  param p hp := have h := H.param p hp; ⟨by omega, (ha _ h.1).trans h.2⟩
  idx hi := have h := H.idx hi; ⟨by omega, (ha _ h.1).trans h.2⟩
  acc hi := have h := H.acc hi; ⟨by omega, (ha _ h.1).trans h.2⟩
  bytes p hp := have h := H.bytes p hp; ⟨by omega, (ha _ h.1).trans h.2⟩

theorem code_typed {r jps ps ai aa iv av} (e : Exp) :
    ∀ (c : Nat) (k : Nat → Nat → Code) (vars : List (VarId × ScalarTy)),
      e.wf ps ai aa = true → e.low r ps = true → Typed ps ai aa iv av c vars →
      (∀ (vars' : List (VarId × ScalarTy)) (v c' : Nat), c ≤ c' → Below c vars vars' → v < c' →
        vars'.lookup v = some .i64 → wordCode r vars' jps (k v c') = true) →
      wordCode r vars jps (e.code iv av c k) = true := by
  induction e with
  | lit n =>
    intro c k vars _ _ _ hk
    exact wordCode_lit (hk _ _ _ (by omega) (Below.cons (Nat.le_refl _)) (by omega)
      (by simp))
  | param p =>
    intro c k vars hw hs H hk
    have := H.param p (by simpa [Exp.wf] using hw)
    exact hk _ _ _ (Nat.le_refl _) (fun _ _ => rfl) this.1 this.2
  | idx =>
    intro c k vars hw hs H hk
    exact hk _ _ _ (Nat.le_refl _) (fun _ _ => rfl) (H.idx hw).1 (H.idx hw).2
  | acc =>
    intro c k vars hw hs H hk
    exact hk _ _ _ (Nat.le_refl _) (fun _ _ => rfl) (H.acc hw).1 (H.acc hw).2
  | bin op a b iha ihb =>
    intro c k vars hw hs H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    simp only [Exp.low, Bool.and_eq_true] at hs
    refine iha _ _ _ hw.1 hs.1 H fun e1 x c1 l1 g1 lx hx => ?_
    refine ihb _ _ _ hw.2 hs.2 (H.mono l1 g1) fun e2 y c2 l2 g2 ly hy => ?_
    refine wordCode_op (wordOp_prim op) (by simp [g2 x lx, hx, hy]) ?_
    exact hk _ _ _ (by omega) ((g1.trans l1 g2).trans (by omega) (Below.cons (Nat.le_refl _)))
      (by omega) (by simp)
  | ite cmp a b t e iha ihb iht ihe =>
    intro c k vars hw hs H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    simp only [Exp.low, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨wa, wb⟩, wt⟩, we⟩ := hw
    refine iha _ _ _ wa hs.1.1.1 H fun e1 x c1 l1 g1 lx hx => ?_
    have H1 := H.mono l1 g1
    refine ihb _ _ _ wb hs.1.1.2 H1 fun e2 y c2 l2 g2 ly hy => ?_
    have H2 := H1.mono l2 g2
    refine iht _ _ _ wt hs.1.2 H2 fun e3 u c3 l3 g3 lu hu => ?_
    refine ihe _ _ _ we hs.2 (H2.mono l3 g3) fun e4 w c4 l4 g4 lw hw => ?_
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
  | size p => intro c k vars _ hs; simp [Exp.low] at hs
  | read p j ih =>
    intro c k vars hw hs H hk
    simp only [Exp.wf, Bool.and_eq_true] at hw
    simp only [Exp.low, Bool.and_eq_true, beq_iff_eq] at hs
    refine ih _ _ _ hw.2 hs.2 H fun e1 x c1 l1 g1 lx hx => ?_
    have hb := H.bytes p hs.1.2
    have hk := hk ((c1, .i64) :: e1) c1 (c1 + 1) (by omega) (g1.trans l1 (Below.cons (Nat.le_refl _))) (by omega) (by simp)
    simp only [wordCode, Bool.and_eq_true]
    refine ⟨⟨⟨⟨hs.1.1, by simp⟩, rfl⟩, ?_⟩, hk⟩
    simp only [List.map_cons, List.map_nil, (g1 p hb.1).trans hb.2, hx]; exact BEq.rfl

theorem turn_typed {r} {k : K} {vars} {nv c : Nat} (hs : k.low r = true)
    (hw : k.wf = true) (H : Typed k.params false false 0 0 c vars) (hn : nv < c)
    (hnv : vars.lookup nv = some .i64) :
    wordCode r ((c, .i64) :: (c + 1, .i64) :: vars) [(0, 2)] (k.turn nv c (c + 1) (c + 2)) = true := by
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
      fun _ => ⟨by omega, hc⟩, fun _ => ⟨by omega, ha⟩,
      fun p hp => have h := H.bytes p hp; ⟨by omega, (g p h.1).trans h.2⟩⟩
  simp only [K.low, Bool.and_eq_true] at hs
  simp only [K.turn, wordCode, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [wordCond, hc, (g nv hn).trans hnv]; rfl
  · refine code_typed _ _ _ _ wstep hs.1.2 (HT true _ (Nat.le_refl _)) fun e v d l b lv hv => ?_
    refine wordCode_lit (wordCode_op (as := [.i64, .i64]) rfl ?_ ?_)
    · simp [lookup_cons, Nat.ne_of_lt (show c < d by omega), (b c (by omega)).trans hc]
    · simp [wordCode, lookup_cons, Nat.ne_of_lt lv, Nat.ne_of_lt (Nat.lt_succ_of_lt lv), hv]
  · refine code_typed _ _ _ _ wres hs.2 (HT false _ (by omega)) fun e v d l b lv hv => ?_
    simp [wordCode, hv]

theorem body_typed {r} {k : K} {vars} (hw : k.wf = true) (hs : k.low r = true)
    (H : Typed k.params false false 0 0 k.params.length vars) : wordCode r vars [] k.body = true := by
  have hs' := hs
  simp only [K.low, Bool.and_eq_true] at hs'
  have hw' := hw
  simp only [K.wf, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨wc, wi⟩, _⟩, _⟩ := hw'
  refine code_typed _ _ _ _ wc hs'.1.1.1 H fun e1 nv c1 l1 g1 ln hn => ?_
  have H1 := H.mono l1 g1
  refine code_typed _ _ _ _ wi hs'.1.1.2 H1 fun e2 zv c2 l2 g2 lz hz => ?_
  have H2 := H1.mono l2 g2
  have g : Below c2 e2 ((c2, .i64) :: e2) := Below.cons (Nat.le_refl _)
  have ht := turn_typed (c := c2 + 1) hs hw (H2.mono (Nat.le_succ _) g) (by omega)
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
  | read p j ih =>
    intro iv av c k l js hk
    have he : c + (Exp.read p j).fresh = c + j.fresh + 1 := by simp only [Exp.fresh]; omega
    rw [he] at hk
    refine (ih _ _ _ _ (List.range' (c + j.fresh) 1 ++ l) js fun x => ?_).trans (by rw [glue]; rfl)
    simp [binders, hk]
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
  code_ok := body_typed hw (K.low_scalar _ hw hs) ⟨fun p hp => by
    have hlt : p < k.params.length := (List.getElem?_eq_some_iff.mp hp).1
    exact ⟨hlt, Nat.zero_add p ▸ paramsFrom_typed k.params 0 p hlt⟩, nofun, nofun, fun p hp => by
    cases scalar_u64 hs _ (List.mem_of_getElem? hp)⟩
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

/-- The loop, ending in any code `fin` that uses the result word. -/
theorem body_run {P : ProgEnv} {k : K} {vs : List Val} {base} {h : Heap} {env : VarEnv}
    {fin : VarId → VarId → Code} {Q : Semantics.Val → Heap → Prop}
    (hw : k.wf = true) (hr : Reads P k.params vs base) (hs : k.Runs vs)
    (hfin : ∀ (env : VarEnv) (jps : JPEnv) r c, r < c → env.lookup? r = some (word (k.run vs)) →
      OmniEval P env jps h (fin r c) Q)
    (H : Holds k.params vs base false false 0 0 0 0 k.params.length env) :
    OmniEval P env [] h (k.body fin) Q := by
  have hw' := hw
  simp only [K.wf, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨wc, wi⟩, _⟩, _⟩ := hw'
  refine code_ok hr _ _ _ _ wc hs.count H fun e1 nv c1 l1 g1 ln hn => ?_
  have H1 := HoldsU.below H l1 g1
  refine code_ok hr _ _ _ _ wi hs.init H1 fun e2 zv c2 l2 g2 lz hz => ?_
  have H2 := HoldsU.below H1 l2 g2
  refine .letLit (.jp ?_)
  have g : ∀ v, Agree c2 e2 (e2.bind c2 v) := fun v => Agree.bind (Nat.le_refl _)
  refine loop_ok (n := k.count.eval vs 0 0) (z := k.init.eval vs 0 0) hr hs.step hs.result hfin hw
    (HoldsU.below H2 (Nat.le_succ _) (g _)) (nv := nv) (by omega) ?_ _ 0 _ _ _ _ (Nat.zero_add _) ?_ ?_ rfl
  · rw [g _ nv (by omega), g2 nv ln, hn]
  · simp [lookup_bind, evalLit, word]
  · rw [g _ zv lz, hz]; rfl

theorem body_ok {P : ProgEnv} {k : K} {vs : List Val} {base} {h : Heap} {env : VarEnv}
    (hw : k.wf = true) (hr : Reads P k.params vs base) (hs : k.Runs vs)
    (H : Holds k.params vs base false false 0 0 0 0 k.params.length env) :
    OmniEval P env [] h k.body (fun v t => v = word (k.run vs) ∧ t = h) :=
  body_run hw hr hs (fun _ _ _ _ _ hl => .ret hl rfl ⟨rfl, rfl⟩) H

theorem lower_ok : LowerSpec lower := by
  intro name k hw hs
  refine ⟨lower_shape name k hw hs, fun P hP env jps h vars xs dst rest Q hl hv hrest => ?_⟩
  obtain ⟨env', hb, _, hp⟩ := paramsFrom_bind k.params 0 xs [] hl
  refine .callInternal hv hP hb (body_ok (vs := xs.map Val.u64) (base := fun _ => 0) hw (reads_scalar (scalar_u64 hs))
    (K.runs_scalar hw hs) ⟨fun p hp' => ?_, nofun, nofun, fun p hp => ?_⟩)
    fun v t ⟨ev, et⟩ => ?_
  · have hlt : p < k.params.length := (List.getElem?_eq_some_iff.mp hp').1
    exact ⟨hlt, by simpa using hp p hlt⟩
  · cases scalar_u64 hs _ (List.mem_of_getElem? hp)
  · subst ev et; exact hrest

end LeanNative.Replace
