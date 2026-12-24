import LeanNative.Roadmap.Loop.ParWorker

/-!
# Start all chunks but the first, then finish them all

`Plan` says what the parent has prepared: one job for each chunk, apart from each other and from the
cells. `phases` runs the starts and the finishes, for every pattern of refused threads.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName)

theorem steps_range {M : LLVMModule} {O : Oracle} {code : Nat → List LLVMInstr} {W : Nat}
    {I : Nat → ExecState → Prop}
    (h : ∀ k st, k < W → I k st → ∃ st', Steps M O st (code k) st' ∧ I (k + 1) st') {st : ExecState}
    (h0 : I 0 st) : ∃ st', Steps M O st ((List.range W).flatMap code) st' ∧ I W st' := by
  have key : ∀ j, j ≤ W → ∃ st', Steps M O st ((List.range j).flatMap code) st' ∧ I j st' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨st, .nil _, h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, h1, h2⟩ := ih (by omega)
      obtain ⟨s', h3, h4⟩ := h j s hj h2
      refine ⟨s', ?_, h4⟩
      rw [List.range_succ, List.flatMap_append]
      refine h1.append ?_
      simpa using h3
  exact key W (Nat.le_refl _)

theorem _root_.ThreadRules.LL.SameBut.refl (X : Nat → Prop) (m : ByteMem) : SameBut X m m := ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem _root_.ThreadRules.LL.SameBut.trans {X Y : Nat → Prop} {a b c : ByteMem} (h : SameBut X a b) (h' : SameBut Y b c)
    (hY : ∀ x, Y x → X x) : SameBut X a c :=
  ⟨h'.1.trans h.1, fun k hk x hx hn =>
    (h'.2 k (h.1 ▸ hk) x hx fun hy => hn (hY x hy)).trans (h.2 k hk x hx hn)⟩

theorem WF.same {m m' : ByteMem} (h : WF m) (e : m'.allocs = m.allocs) : WF m' :=
  ⟨fun k hk => h.sane k (e ▸ hk), e ▸ h.apart⟩

theorem _root_.ThreadRules.LL.Job.Works.move {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)}
    {g : GlobalSym} {J : Job} {m m' : ByteMem} (h : J.Works M gl g m)
    (e : m'.allocs = m.allocs) (hr : ∀ a, J.reads a → m'.readByte a = m.readByte a) :
    J.Works M gl g m' :=
  fun m1 h1 h2 h3 => h m1 h1 ((ThreadRules.LL.Job.Stays.same e).trans h2)
    fun a ha => (h3 a ha).trans (hr a ha)

/-- The jobs `J 0, ..., J (W - 1)`, prepared in memory `m`, with the cells at `c`. -/
structure Plan (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (P : Par) (W c : Nat)
    (J : Nat → Job) (m : ByteMem) : Prop where
  wf : WF m
  mod : c % 8 = 0
  head : ∃ kc rest, m.allocs = kc :: rest ∧ kc.writable = true ∧ kc.base = c ∧ P.ctlSize W ≤ kc.size
  small : P.ctlSize W < 2 ^ 63
  arg : ∀ k, k < W → (J k).arg = BitVec.ofNat 64 (c + P.argsAt W k)
  ret : ∀ k, k < W → (J k).ret = 0
  works : ∀ k, k < W → (J k).Works M gl (workerName P.name) m
  inside : ∀ k, k < W → (J k).Inside m
  apart : ∀ j k, j < W → k < W → j ≠ k → (J j).Apart (J k)
  cells : ∀ k, k < W → ∀ a, c ≤ a → a < c + 24 * W → ¬ (J k).touches a

/-- What the threads may change. -/
def Free (W c : Nat) (J : Nat → Job) (a : Nat) : Prop :=
  (c ≤ a ∧ a < c + 24 * W) ∨ ∃ k, k < W ∧ (J k).own a

/-- The jobs among `i, ..., i + n - 1` that have a thread. -/
def running (J : Nat → Job) (S : Nat → Option (BitVec 64)) (i n : Nat) : List (BitVec 64 × Job) :=
  (List.range' i n).filterMap fun k => (S k).map fun id => (id, J k)

theorem mem_running {J : Nat → Job} {S : Nat → Option (BitVec 64)} {i n : Nat}
    {x : BitVec 64 × Job} (h : x ∈ running J S i n) :
    ∃ k, i ≤ k ∧ k < i + n ∧ S k = some x.1 ∧ x.2 = J k := by
  simp only [running, List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff] at h
  obtain ⟨k, ⟨h1, h2⟩, id, h3, h4⟩ := h
  subst h4
  exact ⟨k, h1, h2, h3, rfl⟩

theorem filterMap_eq {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem running_congr {J : Nat → Job} {S S' : Nat → Option (BitVec 64)} {i n : Nat}
    (h : ∀ k, i ≤ k → k < i + n → S k = S' k) : running J S i n = running J S' i n := by
  unfold running
  refine filterMap_eq fun k hk => ?_
  rw [List.mem_range'_1] at hk
  rw [h k hk.1 hk.2]

theorem running_last {J : Nat → Job} {S : Nat → Option (BitVec 64)} (n : Nat) :
    running J S 0 (n + 1) = running J S 0 n ++ ((S n).map fun id => (id, J n)).toList := by
  unfold running
  rw [List.range'_concat, List.filterMap_append]
  simp only [Nat.zero_add, Nat.one_mul, List.filterMap_cons, List.filterMap_nil]
  cases S n <;> rfl

theorem running_first {J : Nat → Job} {S : Nat → Option (BitVec 64)} (i n : Nat) :
    running J S i (n + 1) = ((S i).map fun id => (id, J i)).toList ++ running J S (i + 1) n := by
  unfold running
  rw [List.range'_succ, List.filterMap_cons]
  cases S i <;> rfl

namespace Par

/-- The functions for threads are where they should be, under names of their own. -/
structure Threaded (M : LLVMModule) (f : String) : Prop where
  names : ∀ g, g = startName f ∨ g = spawnName f ∨ g = joinName f ∨ g = finishName f ∨
    g = workerName f → reserved.contains g = false
  start : M.fns.find? (fun g => g.name == startName f) = some (startFn f)
  spawn : M.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f)
  join : M.fns.find? (fun g => g.name == joinName f) = some (joinFn f)
  finish : M.fns.find? (fun g => g.name == finishName f) = some (finishFn f)
  create_ext : M.fns.find? (fun g => g.name == "pthread_create") = none
  join_ext : M.fns.find? (fun g => g.name == "pthread_join") = none
  plain : ThreadRules.LL.Plain M (startName f)

variable {P : Par} {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {A : Allocator}
  {e : BitVec 64} {W c n : Nat} {J : Nat → Job} {m : ByteMem} {st0 : ExecState}

/-- The state when the threads of chunks below `j` have been started or refused. -/
structure Spawned (T : Threads A M gl (startName P.name) e) (W c n : Nat) (J : Nat → Job)
    (m : ByteMem) (st0 : ExecState) (S : Nat → Option (BitVec 64)) (s : Nat → BitVec 32) (j : Nat)
    (st : ExecState) : Prop where
  frame : Frame n st0 st
  gl : st.globals = gl
  same : SameBut (Free W c J) m st.mem
  room : ∀ r, A.Room (r + j * T.cost) m → A.Room r st.mem
  live : T.Live st.mem (running J S 0 j)
  status : ∀ k, k < j → (S k = none ↔ s k ≠ 0)
  regs : ∀ k, k < j → evalOperand st (reg (n + 3 * k)) = .ptr (BitVec.ofNat 64 (c + 24 * k)) ∧
    evalOperand st (reg (n + 3 * k + 1)) = .ptr (J k).arg ∧
    evalOperand st (reg (n + 3 * k + 2)) = .bits .i32 (s k)
  ids : ∀ k id, k < j → S k = some id →
    loadVal st.mem (BitVec.ofNat 64 (c + 24 * k + 8)) (.int .i64) = .bits .i64 id

theorem _root_.LeanNative.Loop.Plan.lt (h : Plan M gl P W c J m) : c + P.ctlSize W ≤ 2 ^ 64 := by
  obtain ⟨kc, rest, h1, _, h2, h3⟩ := h.head
  have := (h.wf.sane kc (h1 ▸ List.mem_cons_self ..)).2.2
  omega

theorem ctl_cells (P : Par) {W k : Nat} (h : k < W) :
    24 * k + 24 ≤ 24 * W ∧ P.argsAt W k + P.argBytes ≤ P.argsAt W W ∧ P.argsAt W W ≤ P.ctlSize W ∧
      24 * W ≤ P.argsAt W k := by
  have : P.argBytes * (k + 1) ≤ P.argBytes * W := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at this
  refine ⟨by omega, by unfold argsAt; omega, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem _root_.LeanNative.Loop.Plan.cell (h : Plan M gl P W c J m) {m' : ByteMem}
    (e : m'.allocs = m.allocs) {k : Nat} (hk : k < W) : Cell24 m' (c + 24 * k) := by
  obtain ⟨kc, rest, h1, h4, h2, h3⟩ := h.head
  have := ctl_cells P hk
  have hm := h.mod
  exact ⟨h.wf.same e, by omega, kc, by rw [e, h1]; exact List.mem_cons_self .., h4, by omega, by omega⟩

/-- What a job reads is not changed by the threads. -/
theorem _root_.LeanNative.Loop.Plan.reads (h : Plan M gl P W c J m) {m' : ByteMem}
    (hs : SameBut (Free W c J) m m') {k : Nat} (hk : k < W) {a : Nat} (ha : (J k).reads a) :
    m'.readByte a = m.readByte a := by
  obtain ⟨b, hb, h1⟩ := (h.inside k hk).reads a ha
  refine hs.2 b hb a h1 ?_
  rintro (⟨h2, h3⟩ | ⟨j, hj, h2⟩)
  · exact h.cells k hk a h2 h3 (.inl ha)
  · by_cases hne : j = k
    · subst hne; exact (h.inside j hj).apart a ha h2
    · exact (h.apart j k hj hk hne a).1 h2 (.inl ha)

theorem word_cell {k d : Nat} (hk : k < W) (hd : d = 8 ∨ d = 16) {a : Nat}
    (ha : Word8 (c + 24 * k + d) a) :
    c + 24 * k + d ≤ a ∧ a < c + 24 * k + d + 8 ∧ c ≤ a ∧ a < c + 24 * W := by
  unfold Word8 at ha
  omega

/-- The id in a cell stays if the cell is not written. -/
theorem id_keep (h : Plan M gl P W c J m) {m1 m2 : ByteMem} {X : Nat → Prop} (e : m1.allocs = m.allocs)
    (hs : SameBut X m1 m2) {k : Nat} (hk : k < W)
    (hX : ∀ a, c + 24 * k + 8 ≤ a → a < c + 24 * k + 16 → ¬ X a) :
    loadVal m2 (BitVec.ofNat 64 (c + 24 * k + 8)) (.int .i64) =
      loadVal m1 (BitVec.ofNat 64 (c + 24 * k + 8)) (.int .i64) := by
  have h64 := h.lt
  have hc := ctl_cells P hk
  refine loadVal_congr fun a h1 h2 => ?_
  rw [ofNat_toNat (by omega)] at h1 h2
  have h2 : a < c + 24 * k + 8 + 8 := h2
  obtain ⟨kc, rest, k1, _, k2, k3⟩ := h.head
  exact hs.2 kc (e ▸ k1 ▸ List.mem_cons_self ..) a ⟨by omega, by omega⟩ (hX a h1 (by omega))

theorem spawn_step (T : Threads A M gl (startName P.name) e) (he : gl.lookup (startName P.name) = some e)
    (hF : Threaded M P.name) (h : Plan M gl P W c J m) {ctl : Operand} (hop : Op n ctl)
    (hctl : evalOperand st0 ctl = .ptr (BitVec.ofNat 64 c)) {S : Nat → Option (BitVec 64)}
    {s : Nat → BitVec 32} {j : Nat} {st : ExecState} (hj : j < W) (h0 : j ≠ 0)
    (hI : Spawned T W c n J m st0 S s j st) :
    ∃ st' S' s', Steps M A.oracle st (P.spawnCode ctl W n j) st' ∧
      Spawned T W c n J m st0 S' s' (j + 1) st' := by
  have h64 := h.lt
  have hc := ctl_cells P hj
  have hsm := h.small
  have hwf := h.wf.same hI.same.1
  have hL : ∀ x ∈ running J S 0 j, ∃ k, k < j ∧ x.2 = J k := fun x hx => by
    obtain ⟨k, _, h2, _, h4⟩ := mem_running hx; exact ⟨k, by omega, h4⟩
  have hdoes : (J j).Does M gl (startName P.name) st.mem :=
    start_does (hF.names _ (.inl rfl)) hF.start (h.ret j hj) ((h.works j hj).move hI.same.1 fun a ha => h.reads hI.same hj ha)
  have hin : (J j).Inside st.mem := (h.inside j hj).keep (.same hI.same.1)
  obtain ⟨u, m', h1, h2, h3, h4⟩ := spawn_ok T he (hF.names _ (.inr (.inl rfl))) hF.spawn hF.create_ext hF.plain
    (h.cell hI.same.1 hj) hI.live hdoes hin
    (fun x hx => by obtain ⟨k, h1, h2⟩ := hL x hx; rw [h2]; exact h.apart j k hj (by omega) (by omega))
    (fun a ha => by
      obtain ⟨_, _, g1, g2⟩ := word_cell hj (.inl rfl) ha
      refine ⟨h.cells j hj a g1 g2, fun x hx => ?_⟩
      obtain ⟨k, h1, h2⟩ := hL x hx; rw [h2]; exact h.cells k (by omega) a g1 g2)
  let s1 := bindReg st (rn (n + 3 * j)) (.ptr (BitVec.ofNat 64 (c + 24 * j)))
  let s2 := bindReg s1 (rn (n + 3 * j + 1)) (.ptr (J j).arg)
  let s3 := back s2 (some (rn (n + 3 * j + 2))) (.int .i32) (some (.bits .i32 u)) m'
  have hc0 : evalOperand st ctl = .ptr (BitVec.ofNat 64 c) := (hop.eval hI.frame).trans hctl
  have f1 : Frame (n + 3 * j) st s1 := .bind _ _ (Nat.le_refl _)
  have f2 : Frame (n + 3 * j) st s2 := f1.trans (.bind s1 _ (Nat.le_refl _)) (Nat.le_succ _)
  have f3 : Frame (n + 3 * j) st s3 :=
    f2.trans (m := n + 3 * j + 2) (.bind { s2 with mem := m' } _ (Nat.le_refl _)) (by omega)
  have r1 : evalOperand s2 (reg (n + 3 * j)) = .ptr (BitVec.ofNat 64 (c + 24 * j)) :=
    (eval_reg_bind_ne s1 _ (by omega)).trans (eval_reg_bind _ _ _)
  have r2 : evalOperand s2 (reg (n + 3 * j + 1)) = .ptr (J j).arg := eval_reg_bind _ _ _
  have run : Steps M A.oracle st (P.spawnCode ctl W n j) s3 := by
    unfold spawnCode
    rw [ite_eq_right h0]
    refine Steps.cons (t := s1) (fun rc => gep_k64 rc st _ hc0 (by unfold cellAt; omega) (by omega))
      (Steps.cons (t := s2) (fun rc => ?_) (Steps.call ?_ (h4 s2 _ rfl hI.gl)))
    · have := gep_k64 rc s1 (n + 3 * j + 1) (o := P.argsAt W j) ((hop.eval (f1.mono (by omega))).trans hc0)
        (by omega) (by omega)
      rw [← h.arg j hj] at this
      exact this
    · show [evalOperand s2 _, evalOperand s2 _] = _
      rw [r1, r2]
  have hsame : SameBut (Free W c J) m m' := hI.same.trans h2 fun x hx => by
    rcases hx with hx | hx | ⟨y, hy, hx⟩
    · obtain ⟨_, _, g⟩ := word_cell hj (.inl rfl) hx; exact .inl g
    · exact .inr ⟨j, hj, hx⟩
    · obtain ⟨k, g1, g2⟩ := hL y hy; exact .inr ⟨k, by omega, g2 ▸ hx⟩
  obtain ⟨o, ho1, ho2, ho3⟩ : ∃ o : Option (BitVec 64), (o = none ↔ u ≠ 0) ∧
      T.Live m' (running J S 0 j ++ (o.map fun id => (id, J j)).toList) ∧ ∀ id, o = some id →
        loadVal m' (BitVec.ofNat 64 (c + 24 * j + 8)) (.int .i64) = .bits .i64 id := by
    rcases h3 with ⟨g1, g2⟩ | ⟨g1, id, g2, g3⟩
    · exact ⟨none, ⟨fun _ => g1, fun _ => rfl⟩, by simpa using g2, fun _ h => nomatch h⟩
    · exact ⟨some id, ⟨(fun h => nomatch h), fun h => absurd g1 h⟩, g3, fun _ h => Option.some.inj h ▸ g2⟩
  refine ⟨s3, fun k => if k = j then o else S k, fun k => if k = j then u else s k, run, ?_⟩
  have old : ∀ {i}, i < n + 3 * j → evalOperand s3 (reg i) = evalOperand st (reg i) :=
    fun hi => (Op.reg _ hi).eval f3
  refine ⟨hI.frame.trans (f3.mono (by omega)) (Nat.le_refl _), hI.gl, hsame,
    fun r hr => h1 r (hI.room _ (by
      rw [Nat.add_assoc, Nat.add_comm T.cost, ← Nat.succ_mul]; exact hr)), ?_, fun k hk => ?_, fun k hk => ?_, fun k id hk hid => ?_⟩
  · rw [running_last, ite_eq_left rfl, running_congr (S' := S)]
    · exact ho2
    · intro k _ hk; rw [ite_eq_right (by omega)]
  · by_cases ek : k = j
    · subst ek; simp only [ite_true]; exact ho1
    · simp only [ek, ite_false]; exact hI.status k (by omega)
  · by_cases ek : k = j
    · subst ek; simp only [ite_true]
      exact ⟨(eval_reg_bind_ne { s2 with mem := m' } _ (by omega)).trans r1,
        (eval_reg_bind_ne { s2 with mem := m' } _ (by omega)).trans r2, eval_reg_bind _ _ _⟩
    · simp only [ek, ite_false]
      rw [old (by omega), old (by omega), old (by omega)]; exact hI.regs k (by omega)
  · by_cases ek : k = j
    · subst ek; simp only [ite_true] at hid; exact ho3 id hid
    · simp only [ek, ite_false] at hid
      refine (id_keep h hI.same.1 h2 (by omega) fun a g1 g2 => ?_).trans (hI.ids k id (by omega) hid)
      have hck := ctl_cells P (show k < W by omega)
      rintro (hx | hx | ⟨y, hy, hx⟩)
      · obtain ⟨g3, g4, _⟩ := word_cell hj (.inl rfl) hx; omega
      · exact h.cells j hj a (by omega) (by omega) (.inr hx)
      · obtain ⟨i, g3, g4⟩ := hL y hy
        exact h.cells i (by omega) a (by omega) (by omega) (.inr (g4 ▸ hx))

/-- Chunk 0 is left to the parent; no thread runs yet. -/
theorem own_step (T : Threads A M gl (startName P.name) e) (h : Plan M gl P W c J m) {ctl : Operand}
    (hop : Op n ctl) (hctl : evalOperand st0 ctl = .ptr (BitVec.ofNat 64 c)) {S : Nat → Option (BitVec 64)}
    {s : Nat → BitVec 32} {st : ExecState} (hj : 0 < W) (hI : Spawned T W c n J m st0 S s 0 st) :
    ∃ st' S' s', Steps M A.oracle st (P.spawnCode ctl W n 0) st' ∧
      Spawned T W c n J m st0 S' s' 1 st' := by
  have h64 := h.lt
  have hc := ctl_cells P hj
  have hsm := h.small
  let s1 := bindReg st (rn (n + 3 * 0)) (.ptr (BitVec.ofNat 64 (c + 24 * 0)))
  let s2 := bindReg s1 (rn (n + 3 * 0 + 1)) (.ptr (J 0).arg)
  let s3 := bindReg s2 (rn (n + 3 * 0 + 2)) (.bits .i32 1#32)
  have hc0 : evalOperand st ctl = .ptr (BitVec.ofNat 64 c) := (hop.eval hI.frame).trans hctl
  have f1 : Frame n st s1 := .bind _ _ (Nat.le_refl _)
  have f2 : Frame n st s2 := f1.trans (m := n + 1) (.bind s1 _ (Nat.le_refl _)) (by omega)
  have f3 : Frame n st s3 := f2.trans (m := n + 2) (.bind s2 _ (Nat.le_refl _)) (by omega)
  have run : Steps M A.oracle st (P.spawnCode ctl W n 0) s3 := by
    unfold spawnCode
    rw [ite_eq_left rfl]
    refine Steps.cons (t := s1) (fun rc => gep_k64 rc st _ hc0 (by unfold cellAt; omega) (by omega))
      (Steps.cons (t := s2) (fun rc => ?_) (Steps.cons (t := s3) (fun rc => rfl) (.nil _)))
    have := gep_k64 rc s1 (n + 3 * 0 + 1) (o := P.argsAt W 0) ((hop.eval f1).trans hc0) (by omega) (by omega)
    rw [← h.arg 0 hj] at this
    exact this
  refine ⟨s3, fun _ => none, fun _ => 1, run, hI.frame.trans f3 (Nat.le_refl _), hI.gl, hI.same,
    fun r hr => hI.room r (A.room_mono hr (by omega)), hI.live, fun k _ => ⟨fun _ => by decide, fun _ => rfl⟩,
    fun k hk => ?_, fun k id _ h => nomatch h⟩
  obtain rfl : k = 0 := by omega
  exact ⟨((eval_reg_bind_ne s2 _ (by omega)).trans (eval_reg_bind_ne s1 _ (by omega))).trans (eval_reg_bind _ _ _),
    (eval_reg_bind_ne s2 _ (by omega)).trans (eval_reg_bind _ _ _), eval_reg_bind _ _ _⟩

/-- The state when the chunks below `j` are done. -/
structure Finished (T : Threads A M gl (startName P.name) e) (W c n : Nat) (J : Nat → Job)
    (m : ByteMem) (st0 : ExecState) (S : Nat → Option (BitVec 64)) (j : Nat)
    (st : ExecState) : Prop where
  frame : Frame (n + 3 * W) st0 st
  gl : st.globals = gl
  same : SameBut (Free W c J) m st.mem
  room : ∀ r, A.Room (r + W * T.cost) m → A.Room r st.mem
  live : T.Live st.mem (running J S j (W - j))
  done : ∀ k, k < j → ∀ a, (J k).own a → st.mem.readByte a = (J k).fin a
  ids : ∀ k id, j ≤ k → k < W → S k = some id →
    loadVal st.mem (BitVec.ofNat 64 (c + 24 * k + 8)) (.int .i64) = .bits .i64 id

theorem finish_step (T : Threads A M gl (startName P.name) e) (hF : Threaded M P.name)
    (h : Plan M gl P W c J m) {S : Nat → Option (BitVec 64)} {s : Nat → BitVec 32} {j : Nat}
    {st st1 : ExecState} (hj : j < W) (hS : Spawned T W c n J m st0 S s W st1)
    (hI : Finished T W c n J m st1 S j st) :
    ∃ st', Steps M A.oracle st (P.finishCode n j) st' ∧ Finished T W c n J m st1 S (j + 1) st' := by
  have h64 := h.lt
  obtain ⟨r1, r2, r3⟩ := hS.regs j hj
  have old : ∀ {i}, i < n + 3 * W → evalOperand st (reg i) = evalOperand st1 (reg i) :=
    fun hi => (Op.reg _ hi).eval hI.frame
  have hL : ∀ x ∈ running J S (j + 1) (W - (j + 1)), ∃ k, j < k ∧ k < W ∧ x.2 = J k := fun x hx => by
    obtain ⟨k, h1, h2, _, h4⟩ := mem_running hx; exact ⟨k, by omega, by omega, h4⟩
  have hsplit : running J S j (W - j) =
      ((S j).map fun id => (id, J j)).toList ++ running J S (j + 1) (W - (j + 1)) := by
    rw [show W - j = (W - (j + 1)) + 1 by omega, running_first]
  have hargs : ([(ptrTy, reg (n + 3 * j)), (ptrTy, reg (n + 3 * j + 1)), (.int .i32, reg (n + 3 * j + 2))].map
      fun a => evalTypedOperand st a.1 a.2) =
      [.ptr (BitVec.ofNat 64 (c + 24 * j)), .ptr (J j).arg, .bits .i32 (s j)] := by
    show [evalOperand st _, evalOperand st _, evalOperand st _] = _
    rw [old (by omega), old (by omega), old (by omega), r1, r2, r3]
  have hnf := hF.names _ (.inr (.inr (.inr (.inl rfl))))
  -- the state after a step that wrote `X`
  have next : ∀ (m' : ByteMem) (X : Nat → Prop), SameBut X st.mem m' →
      (∀ a, X a → Word8 (c + 24 * j + 16) a ∨ (J j).own a ∨
        ∃ x ∈ running J S (j + 1) (W - (j + 1)), x.2.own a) →
      (∀ r, A.Room r st.mem → A.Room r m') → T.Live m' (running J S (j + 1) (W - (j + 1))) →
      (∀ a, (J j).own a → m'.readByte a = (J j).fin a) →
      Finished T W c n J m st1 S (j + 1) { st with mem := m' } := by
    intro m' X g1 g2 g3 g4 g5
    refine ⟨hI.frame, hI.gl, hI.same.trans g1 fun a ha => ?_, fun r hr => g3 r (hI.room r hr), g4,
      fun k hk a ha => ?_, fun k id h1 h2 h3 => ?_⟩
    · rcases g2 a ha with g | g | ⟨x, hx, g⟩
      · obtain ⟨_, _, g⟩ := word_cell hj (.inr rfl) g; exact .inl g
      · exact .inr ⟨j, hj, g⟩
      · obtain ⟨k, _, g6, g7⟩ := hL x hx; exact .inr ⟨k, g6, g7 ▸ g⟩
    · by_cases ek : k = j
      · subst ek; exact g5 a ha
      · obtain ⟨b, hb, hin, _⟩ := (h.inside k (by omega)).own a ha
        refine (g1.2 b (hI.same.1 ▸ hb) a hin fun hx => ?_).trans (hI.done k (by omega) a ha)
        rcases g2 a hx with g | g | ⟨x, hx, g⟩
        · obtain ⟨_, _, g6, g7⟩ := word_cell hj (.inr rfl) g
          exact h.cells k (by omega) a g6 g7 (.inr ha)
        · exact (h.apart k j (by omega) hj ek a).1 ha (.inr g)
        · obtain ⟨i, g6, g7, g8⟩ := hL x hx
          exact (h.apart k i (by omega) g7 (by omega) a).1 ha (.inr (g8 ▸ g))
    · refine (id_keep h hI.same.1 g1 h2 fun a g6 g7 hx => ?_).trans (hI.ids k id (by omega) h2 h3)
      have hck := ctl_cells P h2
      rcases g2 a hx with g | g | ⟨x, hx, g⟩
      · obtain ⟨g8, g9, _⟩ := word_cell hj (.inr rfl) g; omega
      · exact h.cells j hj a (by omega) (by omega) (.inr g)
      · obtain ⟨i, _, g8, g9⟩ := hL x hx
        exact h.cells i g8 a (by omega) (by omega) (.inr (g9 ▸ g))
  cases hSj : S j with
  | some id =>
    have hs0 : s j = 0 := Decidable.byContradiction fun hne => by
      have := (hS.status j hj).2 hne; rw [hSj] at this; cases this
    have hlive := hI.live
    rw [hsplit, hSj] at hlive
    obtain ⟨m', g1, g2, g3, g4, g5⟩ := join_ok T (hF.names _ (.inr (.inr (.inl rfl)))) hF.join hF.join_ext
      (h.cell hI.same.1 hj) (hI.ids j id (Nat.le_refl _) hj hSj) hlive (fun a ha x hx => by
        obtain ⟨_, _, g6, g7⟩ := word_cell hj (.inr rfl) ha
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.cells j hj a g6 g7
        · obtain ⟨k, _, g8, g9⟩ := hL x hx; rw [g9]; exact h.cells k g8 a g6 g7)
    refine ⟨{ st with mem := m' }, Steps.call hargs ?_, next m' _ g4 (fun a ha => ha) g1 g2 g3⟩
    rw [hs0]
    exact finish_join hnf hF.finish fun s dst e1 e2 => g5 s dst e1 (e2.trans hI.gl)
  | none =>
    have hs0 : s j ≠ 0 := (hS.status j hj).1 hSj
    have hlive := hI.live
    rw [hsplit, hSj] at hlive
    have hlive : T.Live st.mem (running J S (j + 1) (W - (j + 1))) := hlive
    obtain ⟨m', g1, g0, g2⟩ := h.works j hj st.mem (h.wf.same hI.same.1) (.same hI.same.1) fun a ha => h.reads hI.same hj ha
    refine ⟨{ st with mem := m' }, Steps.call hargs (finish_self hnf hF.finish hs0
      fun s dst e1 e2 => g2 _ s dst e1 (e2.trans hI.gl)), next m' (J j).own ⟨g1.allocs, g1.other⟩
      (fun a ha => .inr (.inl ha)) (fun r hr => A.room_cells hr g1.allocs g0) ?_ g1.own⟩
    exact T.work (J := J j) (h.wf.same hI.same.1).heap hlive
      (((h.works j hj).move hI.same.1 fun a ha => h.reads hI.same hj ha).runs) ((h.inside j hj).keep (.same hI.same.1))
      (fun x hx => by obtain ⟨k, g3, g4, g5⟩ := hL x hx; rw [g5]; exact h.apart j k hj g4 (by omega)) g1 g2

/-- **All chunks run**, in threads or in the parent, and all are done. -/
theorem phases (T : Threads A M gl (startName P.name) e) (he : gl.lookup (startName P.name) = some e)
    (hF : Threaded M P.name) (h : Plan M gl P W c J m) {ctl : Operand} (hop : Op n ctl)
    (hctl : evalOperand st0 ctl = .ptr (BitVec.ofNat 64 c)) (hm : st0.mem = m) (hg : st0.globals = gl) :
    ∃ st', Steps M A.oracle st0 ((List.range W).flatMap (P.spawnCode ctl W n) ++
        (List.range W).flatMap (P.finishCode n)) st' ∧
      Frame n st0 st' ∧ st'.globals = gl ∧ SameBut (Free W c J) m st'.mem ∧
      (∀ r, A.Room (r + W * T.cost) m → A.Room r st'.mem) ∧
      ∀ k, k < W → ∀ a, (J k).own a → st'.mem.readByte a = (J k).fin a := by
  obtain ⟨st1, h1, S, s, h2⟩ := steps_range (M := M) (O := A.oracle) (code := P.spawnCode ctl W n) (W := W)
    (I := fun j st => ∃ S s, Spawned T W c n J m st0 S s j st)
    (fun k st hk ⟨S, s, hI⟩ => by
      by_cases h0 : k = 0
      · subst h0
        obtain ⟨st', S', s', g1, g2⟩ := own_step T h hop hctl hk hI
        exact ⟨st', g1, S', s', g2⟩
      · obtain ⟨st', S', s', g1, g2⟩ := spawn_step T he hF h hop hctl hk h0 hI
        exact ⟨st', g1, S', s', g2⟩)
    ⟨fun _ => none, fun _ => 1, .refl _ _, hg, hm ▸ .refl _ _, fun r hr => by rw [Nat.zero_mul] at hr; exact hm ▸ hr, T.none _,
      fun k hk => by omega, fun k hk => by omega, fun k _ hk => by omega⟩
  obtain ⟨st2, h3, h4⟩ := steps_range (M := M) (O := A.oracle) (code := P.finishCode n) (W := W)
    (I := fun j st => Finished T W c n J m st1 S j st)
    (fun k st hk hI => finish_step T hF h hk h2 hI)
    ⟨.refl _ _, h2.gl, h2.same, h2.room, h2.live, fun k hk => by omega, fun k id _ h5 h6 => h2.ids k id h5 h6⟩
  exact ⟨st2, h1.append h3, h2.frame.trans h4.frame (by omega), h4.gl, h4.same, h4.room, h4.done⟩

end Par

end LeanNative.Loop
