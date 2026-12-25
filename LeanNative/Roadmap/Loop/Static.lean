import LeanNative.Roadmap.Loop.Flow

/-! # What holds of the lowered code without running it: counters, labels, unchanged variables -/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

theorem lowerBin_static (op : BinOp) (w : IntWidth) (a b : Operand) (n : Nat) :
    n ≤ (lowerBin op w a b n).n ∧ Op (lowerBin op w a b n).n (lowerBin op w a b n).op := by
  cases op <;> exact ⟨by simp [lowerBin], .reg _ (by simp [lowerBin])⟩

theorem lowerConv_static (s : Bool) (w w' : IntWidth) {a : Operand} {n : Nat} (h : Op n a) :
    n ≤ (lowerConv s w w' a n).n ∧ Op (lowerConv s w w' a n).n (lowerConv s w w' a n).op := by
  unfold lowerConv
  split
  · exact ⟨Nat.le_refl _, h⟩
  · split
    · exact ⟨Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩
    · split <;> exact ⟨Nat.le_succ _, .reg _ (Nat.lt_succ_self _)⟩

theorem lowerE_static {w : IntWidth} (e : Exp w) {vm : VMap} {n : Nat} (hb : VBound n vm) :
    n ≤ (lowerExp vm e n).n ∧ Op (lowerExp vm e n).n (lowerExp vm e n).op := by
  induction e generalizing n with
  | lit v => exact ⟨Nat.le_refl _, .const _ _⟩
  | var i => exact ⟨Nat.le_refl _, (hb _).op⟩
  | @bin w op a b iha ihb =>
    have ha := iha hb
    have hb' := ihb (hb.mono ha.1)
    have hc := lowerBin_static op w (lowerExp vm a n).op (lowerExp vm b (lowerExp vm a n).n).op
      (lowerExp vm b (lowerExp vm a n).n).n
    exact ⟨Nat.le_trans ha.1 (Nat.le_trans hb'.1 hc.1), hc.2⟩
  | cmp op a b iha ihb =>
    have ha := iha hb
    have hb' := ihb (hb.mono ha.1)
    exact ⟨Nat.le_trans ha.1 (Nat.le_trans hb'.1 (Nat.le_succ _)), .reg _ (Nat.lt_succ_self _)⟩
  | sel c a b ihc iha ihb =>
    have hc := ihc hb
    have ha := iha (hb.mono hc.1)
    have hb' := ihb ((hb.mono hc.1).mono ha.1)
    exact ⟨Nat.le_trans hc.1 (Nat.le_trans ha.1 (Nat.le_trans hb'.1 (Nat.le_succ _))),
      .reg _ (Nat.lt_succ_self _)⟩
  | @conv w s w' a iha =>
    have ha := iha hb
    have hc := lowerConv_static s w w' ha.2
    exact ⟨Nat.le_trans ha.1 hc.1, hc.2⟩
  | popcount a iha =>
    have ha := iha hb
    exact ⟨Nat.le_trans ha.1 (Nat.le_add_right _ 12), .reg _ (Nat.lt_succ_self _)⟩

theorem lowerSel_static (op : CmpOp) (w' w : IntWidth) (nl : Nat) (a b t e : Operand) (k : Nat) :
    ∀ {i : Nat} {r : Operand} {n : Nat}, OpT n (.vec nl w) r →
      n ≤ (lowerSel op w' w nl a b t e k i r n).n ∧ OpT (lowerSel op w' w nl a b t e k i r n).n
        (.vec nl w) (lowerSel op w' w nl a b t e k i r n).op := by
  induction k with
  | zero => intro i r n h; exact ⟨Nat.le_refl _, h⟩
  | succ k ih =>
    intro i r n _
    have h := ih (i := i + 1) (r := reg (n + 6)) (n := n + 7) (.reg _ _ (by omega))
    exact ⟨Nat.le_trans (Nat.le_add_right n 7) h.1, h.2⟩

theorem lowerVBin_static (op : VBin) (nl : Nat) (w : IntWidth) (a b : Operand) (n : Nat) :
    n ≤ (lowerVBin op nl w a b n).n ∧
      OpT (lowerVBin op nl w a b n).n (.vec nl w) (lowerVBin op nl w a b n).op := by
  cases op
  case umin | umax | smin | smax => exact lowerSel_static _ _ _ _ _ _ _ _ _ (.lanes ..)
  all_goals exact ⟨by simp [lowerVBin], .reg _ _ (by simp [lowerVBin])⟩

theorem lowerV_static {nl : Nat} {w : IntWidth} (e : VExp nl w) {vm : VMap} {n : Nat}
    (hb : VBound n vm) :
    n ≤ (lowerV vm e n).n ∧ OpT (lowerV vm e n).n (.vec nl w) (lowerV vm e n).op := by
  induction e generalizing n with
  | splat e =>
    exact ⟨Nat.le_trans (lowerE_static e hb).1 (Nat.le_add_right _ 2),
      .reg _ _ (Nat.lt_succ_self _)⟩
  | @var nl w i => exact ⟨Nat.le_refl _, hb (.vec nl w, i)⟩
  | @bin nl w op a b iha ihb =>
    have ha := iha hb
    have hb' := ihb (hb.mono ha.1)
    have hc := lowerVBin_static op nl w (lowerV vm a n).op (lowerV vm b (lowerV vm a n).n).op
      (lowerV vm b (lowerV vm a n).n).n
    exact ⟨Nat.le_trans ha.1 (Nat.le_trans hb'.1 hc.1), hc.2⟩
  | @sel nl w' w op a b t e iha ihb iht ihe =>
    have h1 := iha hb
    have b1 := hb.mono h1.1
    have h2 := ihb b1
    have b2 := b1.mono h2.1
    have h3 := iht b2
    have b3 := b2.mono h3.1
    have h4 := ihe b3
    have hc := lowerSel_static op w' w nl (lowerV vm a n).op (lowerV vm b (lowerV vm a n).n).op
      (lowerV vm t (lowerV vm b (lowerV vm a n).n).n).op
      (lowerV vm e (lowerV vm t (lowerV vm b (lowerV vm a n).n).n).n).op nl (i := 0)
      (n := (lowerV vm e (lowerV vm t (lowerV vm b (lowerV vm a n).n).n).n).n) (.lanes _ 0 _)
    exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 (Nat.le_trans h4.1 hc.1))), hc.2⟩
  | clmul _ a b iha ihb | compress a b iha ihb =>
    have ha := iha hb
    have hb' := ihb (hb.mono ha.1)
    exact ⟨Nat.le_trans ha.1 (Nat.le_trans hb'.1 (Nat.le_succ _)), .reg _ _ (Nat.lt_succ_self _)⟩
  | shuffle mask a b iha ihb =>
    have ha := iha hb
    have hb' := ihb (hb.mono ha.1)
    unfold lowerV
    simp only []
    split
    · exact ⟨Nat.le_refl _, .lanes ..⟩
    · exact ⟨Nat.le_trans ha.1 (Nat.le_trans hb'.1 (Nat.le_succ _)), .reg _ _ (Nat.lt_succ_self _)⟩

/-! ## Labels -/

/-- Numbers of the blocks that a stream opens. -/
def labs : List Item → List BlockLabel
  | [] => []
  | .ins _ :: r => labs r
  | .blk _ l _ :: r => l :: labs r

@[simp] theorem labs_append (a b : List Item) : labs (a ++ b) = labs a ++ labs b := by
  induction a with
  | nil => rfl
  | cons i a ih => cases i <;> simp [labs, ih]

@[simp] theorem labs_ins (is : List LLVMInstr) : labs (is.map .ins) = [] := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [labs, ih]

/-- The labels `ls` are pairwise different and have numbers in `[l, l')`. -/
def Fresh (l l' : Nat) (ls : List BlockLabel) : Prop :=
  ls.Nodup ∧ ∀ x ∈ ls, ∃ i, x = bn i ∧ l ≤ i ∧ i < l'

theorem Fresh.nil (l l' : Nat) : Fresh l l' [] := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem Fresh.one {l l' i : Nat} (h : l ≤ i) (h' : i < l') : Fresh l l' [bn i] :=
  ⟨by simp, fun x hx => ⟨i, by simpa using hx, h, h'⟩⟩

theorem Fresh.wide {l l' a b : Nat} {ls : List BlockLabel} (h : Fresh l l' ls) (ha : a ≤ l)
    (hb : l' ≤ b) : Fresh a b ls :=
  ⟨h.1, fun x hx => by obtain ⟨i, e, h1, h2⟩ := h.2 x hx; exact ⟨i, e, by omega, by omega⟩⟩

theorem Fresh.append {l m l' : Nat} {a b : List BlockLabel} (ha : Fresh l m a) (hb : Fresh m l' b)
    (h : l ≤ m) (h' : m ≤ l') : Fresh l l' (a ++ b) := by
  refine ⟨List.nodup_append.mpr ⟨ha.1, hb.1, fun x hx y hy e => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨i, e1, _, h2⟩ := ha.2 x hx
    obtain ⟨j, e2, h3, _⟩ := hb.2 y hy
    have := bn_inj (e1.symm.trans (e.trans e2)); omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact (ha.wide (Nat.le_refl _) h').2 x hx
    · exact (hb.wide h (Nat.le_refl _)).2 x hx

/-- A label outside the range in front. -/
theorem Fresh.cons {l l' m m' i : Nat} {ls : List BlockLabel} (h : Fresh l l' ls)
    (hi : i < l ∨ l' ≤ i) (h1 : m ≤ i) (h2 : i < m') (h3 : m ≤ l) (h4 : l' ≤ m') :
    Fresh m m' (bn i :: ls) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_, h.1⟩, fun x hx => ?_⟩
  · obtain ⟨j, e, h5, h6⟩ := h.2 _ hx
    have := bn_inj e; omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨i, rfl, h1, h2⟩
    · exact (h.wide h3 h4).2 x hx

theorem Fresh.perm {l l' : Nat} {a b : List BlockLabel} (h : Fresh l l' a) (p : a.Perm b) :
    Fresh l l' b :=
  ⟨p.nodup_iff.mp h.1, fun x hx => h.2 x (p.mem_iff.mpr hx)⟩

theorem find_block {T : Terminator} (pre r : List Item) (t : Terminator) (l : BlockLabel)
    (ph : List PhiNode) (h : (labs (pre ++ .blk t l ph :: r)).Nodup) :
    (split (pre ++ .blk t l ph :: r) T).2.2.find? (fun b => b.label == l) =
      some ⟨l, ph, (split r T).1, (split r T).2.1⟩ := by
  induction pre with
  | nil => simp [split]
  | cons i pre ih =>
    cases i with
    | ins i => exact ih h
    | blk t' l' ph' =>
      simp only [List.cons_append, labs, List.nodup_cons] at h
      have hne : l' ≠ l := fun e => h.1 (by simp [e, labs])
      simp only [List.cons_append, split]
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih h.2

/-! ## Statements -/

structure Stat (a : List Var) (vm : VMap) (n l cur : Nat) (c : SCode) : Prop where
  hn : n ≤ c.n
  hl : l ≤ c.l
  hcur : c.cur = cur ∨ (l ≤ c.cur ∧ c.cur < c.l)
  vb : VBound c.n c.vm
  same : ∀ v, v ∉ a → c.vm v = vm v
  fresh : Fresh l c.l (labs c.items)

theorem VBound.set {n : Nat} {vm : VMap} (h : VBound n vm) (v : Var) {o : Operand} (ho : OpT n v.1 o) :
    VBound n (vm.set v o) := by
  intro u; unfold VMap.set; split
  · rename_i e; subst e; exact ho
  · exact h u

theorem lowerS_static (s : Stmt) {pm : Nat → Operand} {vm : VMap} {n : Nat} (l cur : Nat)
    (hb : VBound n vm) : Stat s.assigned vm n l cur (lowerS s pm vm n l cur) := by
  induction s generalizing pm vm n l cur with
  | skip => exact ⟨Nat.le_refl _, Nat.le_refl _, .inl rfl, hb, fun _ _ => rfl, .nil _ _⟩
  | seq a b iha ihb =>
    have ha := iha (pm := pm) l cur hb
    have hb' := ihb (pm := pm) (lowerS a pm vm n l cur).l (lowerS a pm vm n l cur).cur ha.vb
    refine ⟨Nat.le_trans ha.hn hb'.hn, Nat.le_trans ha.hl hb'.hl, ?_, hb'.vb, fun v hv => ?_, ?_⟩
    · have h1 := ha.hcur; have h2 := hb'.hcur; have h3 := ha.hl; have h4 := hb'.hl
      simp only [lowerS]; omega
    · simp only [Stmt.assigned, List.mem_append, not_or] at hv
      exact (hb'.same v hv.2).trans (ha.same v hv.1)
    · simp only [lowerS, labs_append]
      exact ha.fresh.append hb'.fresh ha.hl hb'.hl
  | set w x e =>
    have he := lowerE_static e hb
    refine ⟨he.1, Nat.le_refl _, .inl rfl, (hb.mono he.1).set _ (he.2.int _), fun v hv => ?_, ?_⟩
    · simp only [Stmt.assigned, List.mem_singleton] at hv
      simp [lowerS, VMap.set, hv]
    · simp only [lowerS, labs_ins]; exact .nil _ _
  | load w x src off =>
    have he := lowerE_static off hb
    refine ⟨Nat.le_trans he.1 (Nat.le_add_right _ 2), Nat.le_refl _, .inl rfl,
      (hb.mono (Nat.le_trans he.1 (Nat.le_add_right _ 2))).set _ (.reg _ _ (Nat.lt_succ_self _)),
      fun v hv => ?_, ?_⟩
    · simp only [Stmt.assigned, List.mem_singleton] at hv
      simp [lowerS, VMap.set, hv]
    · simp only [lowerS, labs_ins]; exact .nil _ _
  | store w b off e =>
    have ho := lowerE_static off hb
    have he := lowerE_static e (hb.mono ho.1)
    have hle := Nat.le_trans ho.1 (Nat.le_trans he.1 (Nat.le_succ _))
    refine ⟨hle, Nat.le_refl _, .inl rfl, hb.mono hle, fun _ _ => rfl, ?_⟩
    simp only [lowerS, labs_ins]; exact .nil _ _
  | ite c a b iha ihb =>
    have hc := lowerE_static c hb
    have ha := iha (pm := pm) (l + 3) l (hb.mono hc.1)
    have hb' := ihb (pm := pm) (lowerS a pm vm (lowerExp vm c n).n (l + 3) l).l (l + 1)
      ((hb.mono hc.1).mono ha.hn)
    have hle := Nat.le_trans hc.1 (Nat.le_trans ha.hn hb'.hn)
    have h1 := ha.hl; have h2 := hb'.hl
    refine ⟨Nat.le_trans hle (Nat.le_add_right _ _), by simp only [lowerS]; omega,
      .inr ⟨Nat.le_add_right _ _, by simp only [lowerS]; omega⟩,
      setRegs_bound hb _ hle, fun v hv => ?_, ?_⟩
    · exact setRegs_notin (by rw [List.mem_eraseDups]; exact hv) _
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append]
      have h3 := (ha.fresh.append hb'.fresh h1 h2)
      have h4 := ((h3.cons (i := l + 2) (m := l + 2) (.inl (by omega)) (Nat.le_refl _) (by omega)
        (by omega) (Nat.le_refl _)).cons (i := l + 1) (m := l + 1) (.inl (by omega)) (Nat.le_refl _)
        (by omega) (by omega) (Nat.le_refl _)).cons (i := l) (m := l) (.inl (by omega))
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)
      refine h4.perm (.cons _ ?_)
      refine ((List.Perm.cons _ ?_).trans List.perm_middle.symm)
      rw [← List.append_assoc]
      exact List.perm_append_singleton _ _ |>.symm
  | for_ x lo hi step body ih =>
    have h1 := lowerE_static lo hb
    have h2 := lowerE_static hi (hb.mono h1.1)
    have h3 := lowerE_static step ((hb.mono h1.1).mono h2.1)
    have hle := Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)
    let vs := (body.assigned.filter (· ≠ (.i64, x))).eraseDups
    let iv := (lowerExp vm step (lowerExp vm hi (lowerExp vm lo n).n).n).n
    have hH : VBound (iv + 1 + vs.length) (vm.setRegs (iv + 1) vs) :=
      setRegs_bound hb vs (Nat.le_trans hle (Nat.le_succ _))
    have hB := ih (pm := pm) (l + 3) (l + 1) ((hH.mono (Nat.le_succ _)).set (.i64, x)
      (.reg _ iv (by omega)))
    have h4 := hB.hn; have h5 := hB.hl
    refine ⟨?_, Nat.le_trans (Nat.le_add_right l 3) h5,
      .inr ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.lt_succ_self (l + 2)) h5⟩, hH.mono ?_, fun v hv => ?_, ?_⟩
    · refine Nat.le_trans hle (Nat.le_trans ?_ (Nat.le_succ _))
      exact Nat.le_trans (by omega : iv ≤ iv + 1 + vs.length + 1) h4
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans h4 (Nat.le_succ _))
    · exact setRegs_notin (by rw [List.mem_eraseDups]; exact hv) _
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append]
      have h6 := ((hB.fresh.cons (i := l + 2) (m := l + 2) (.inl (by omega)) (Nat.le_refl _)
        (by omega) (by omega) (Nat.le_refl _)).cons (i := l + 1) (m := l + 1) (.inl (by omega))
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)).cons (i := l) (m := l)
        (.inl (by omega)) (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)
      exact h6.perm (.cons _ (.cons _ (List.perm_append_singleton _ _).symm))
  | alloc b size body ih =>
    have h1 := lowerE_static size hb
    have hB := ih (pm := fun c' => if c' = b then reg (lowerExp vm size n).n else pm c') l cur
      ((hb.mono h1.1).mono (Nat.le_succ _))
    refine ⟨Nat.le_trans h1.1 (Nat.le_trans (Nat.le_succ _) hB.hn), hB.hl, hB.hcur, hB.vb, hB.same, ?_⟩
    simp only [lowerS, labs_append, labs_ins, labs, List.nil_append, List.append_nil]
    exact hB.fresh
  | while_ fuel c body ih =>
    let vs := body.assigned.eraseDups
    have hH : VBound (n + vs.length) (vm.setRegs n vs) := setRegs_bound hb vs (Nat.le_refl _)
    have hc := lowerE_static c hH
    have hB := ih (pm := pm) (l + 3) (l + 1) (hH.mono hc.1)
    have h5 := hB.hl
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hc.1 hB.hn),
      Nat.le_trans (Nat.le_add_right l 3) h5,
      .inr ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.lt_succ_self (l + 2)) h5⟩,
      hH.mono (Nat.le_trans hc.1 hB.hn), fun v hv => ?_, ?_⟩
    · exact setRegs_notin (by rw [List.mem_eraseDups]; exact hv) _
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append]
      have h6 := ((hB.fresh.cons (i := l + 2) (m := l + 2) (.inl (by omega)) (Nat.le_refl _)
        (by omega) (by omega) (Nat.le_refl _)).cons (i := l + 1) (m := l + 1) (.inl (by omega))
        (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)).cons (i := l) (m := l)
        (.inl (by omega)) (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _)
      exact h6.perm (.cons _ (.cons _ (List.perm_append_singleton _ _).symm))
  | vset nl w x e =>
    have he := lowerV_static e hb
    refine ⟨he.1, Nat.le_refl _, .inl rfl, (hb.mono he.1).set _ he.2, fun v hv => ?_, ?_⟩
    · simp only [Stmt.assigned, List.mem_singleton] at hv
      simp [lowerS, VMap.set, hv]
    · simp only [lowerS, labs_ins]; exact .nil _ _
  | vload nl w x src off =>
    have he := lowerE_static off hb
    refine ⟨Nat.le_trans he.1 (Nat.le_add_right _ 2), Nat.le_refl _, .inl rfl,
      (hb.mono (Nat.le_trans he.1 (Nat.le_add_right _ 2))).set _ (.reg _ _ (Nat.lt_succ_self _)),
      fun v hv => ?_, ?_⟩
    · simp only [Stmt.assigned, List.mem_singleton] at hv
      simp [lowerS, VMap.set, hv]
    · simp only [lowerS, labs_ins]; exact .nil _ _
  | vstore nl w b off e =>
    have ho := lowerE_static off hb
    have he := lowerV_static e (hb.mono ho.1)
    have hle := Nat.le_trans ho.1 (Nat.le_trans he.1 (Nat.le_succ _))
    refine ⟨hle, Nat.le_refl _, .inl rfl, hb.mono hle, fun _ _ => rfl, ?_⟩
    simp only [lowerS, labs_ins]; exact .nil _ _
  | prefetch src off loc =>
    have he := lowerE_static off hb
    refine ⟨Nat.le_trans he.1 (Nat.le_succ _), Nat.le_refl _, .inl rfl, hb.mono (Nat.le_trans he.1 (Nat.le_succ _)),
      fun _ _ => rfl, ?_⟩
    simp only [lowerS, labs_ins]; exact .nil _ _
  | lane nl w x e i =>
    have he := lowerV_static e hb
    unfold lowerS
    simp only []
    split
    · refine ⟨Nat.le_trans he.1 (Nat.le_succ _), Nat.le_refl _, .inl rfl,
        (hb.mono (Nat.le_trans he.1 (Nat.le_succ _))).set _ (.reg _ _ (Nat.lt_succ_self _)),
        fun v hv => ?_, ?_⟩
      · simp only [Stmt.assigned, List.mem_singleton] at hv
        simp [VMap.set, hv]
      · simp only [labs_ins]; exact .nil _ _
    · refine ⟨Nat.le_refl _, Nat.le_refl _, .inl rfl, hb.set _ ((Op.const w 0).int w),
        fun v hv => ?_, .nil _ _⟩
      simp only [Stmt.assigned, List.mem_singleton] at hv
      simp [VMap.set, hv]

/-! ## Monotonicity of the run flags -/

/-- `t` comes later than `s`: failures stay, and the room asked for grows. -/
def Later (s t : St) : Prop := (t.ok = true → s.ok = true) ∧ s.used ≤ t.used

theorem Later.refl (s : St) : Later s s := ⟨id, Nat.le_refl _⟩

theorem Later.trans {s t u : St} (h : Later s t) (h' : Later t u) : Later s u :=
  ⟨fun e => h.1 (h'.1 e), Nat.le_trans h.2 h'.2⟩

theorem need_later (s : St) (p : Bool) : Later s (s.need p) :=
  ⟨fun e => (Bool.and_eq_true_iff.mp e).1, Nat.le_refl _⟩

theorem loop_later {f : Nat → St → St} (hf : ∀ i s, Later s (f i s)) (d n i : Nat) (s : St) :
    Later s (loop f d n i s) := by
  induction n generalizing i s with
  | zero => exact .refl _
  | succ n ih => exact (hf i s).trans (ih _ _)

theorem while_later {c : St → Bool} {f : St → St} (hf : ∀ s, Later s (f s)) (n : Nat) (s : St) :
    Later s (whileLoop c f n s) := by
  induction n generalizing s with
  | zero => exact need_later s _
  | succ n ih =>
    simp only [whileLoop]; split
    · exact (hf s).trans (ih _)
    · exact .refl _

theorem exec_later (inp : Nat → ByteArray) (c : Stmt) (s : St) : Later s (c.exec inp s) := by
  induction c generalizing s with
  | skip => exact .refl _
  | seq a b iha ihb => exact (iha s).trans (ihb _)
  | set w x e => exact ⟨id, Nat.le_refl _⟩
  | load w x src off => exact need_later s _
  | store w b off e =>
    simp only [Stmt.exec]; split
    · exact ⟨id, Nat.le_refl _⟩
    · exact need_later s _
  | ite c a b iha ihb =>
    simp only [Stmt.exec]; split
    · exact iha s
    · exact ihb s
  | for_ x lo hi step body ih =>
    exact (need_later s _).trans
      (loop_later (fun i t => Later.trans (t := t.setVar _ _) ⟨id, Nat.le_refl _⟩ (ih _)) _ _ _ _)
  | alloc b size body ih =>
    refine Later.trans ⟨fun e => (Bool.and_eq_true_iff.mp e).1, Nat.le_add_right _ _⟩ (ih _)
  | while_ fuel c body ih => exact while_later ih _ _
  | vset n w x e => exact ⟨id, Nat.le_refl _⟩
  | vload n w x src off => exact need_later s _
  | vstore n w b off e =>
    simp only [Stmt.exec]; split
    · exact ⟨id, Nat.le_refl _⟩
    · exact need_later s _
  | lane n w x e i => exact ⟨id, Nat.le_refl _⟩
  | prefetch src off loc => exact need_later s _

end LeanNative.Loop
