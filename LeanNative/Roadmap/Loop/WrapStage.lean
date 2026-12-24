import LeanNative.Roadmap.Loop.StageCode

/-!
# A stage computes its sequential kernel

`stage_gives`: a call of `s.name` returns the word of `s.whole`, whichever threads start, leaves no block
behind and changes no live byte. `Stage.Fits` is what is left to show: a statement about values.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startName startFn spawnFn joinFn workerName)

theorem truth_one' {c : BitVec 1} : truth c = true ↔ c = 1#1 := by unfold truth; exact beq_iff_eq

theorem truth_one {c : BitVec 1} (h : truth c = true) : c = 1#1 := truth_one'.mp h

/-! ## Arguments -/

theorem callArgs_ops (ps : List PTy) : ∀ j, (callArgs j ps).map Prod.snd = argOps j ps := by
  induction ps with
  | nil => intro j; rfl
  | cons p ps ih => intro j; cases p <;> simp [callArgs, argOps, ih]

theorem callArgs_typed (st : ExecState) (ps : List PTy) : ∀ j, ∀ o ∈ callArgs j ps,
    evalTypedOperand st o.1 o.2 = evalOperand st o.2 := by
  induction ps with
  | nil => intro j o h; cases h
  | cons p ps ih =>
    intro j o h
    cases p with
    | word w =>
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact ih _ o h
    | bytes =>
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rcases List.mem_cons.mp h with rfl | h
        · rfl
        · exact ih _ o h

theorem callArgs_eval {ps : List PTy} {vs : List LLVMVal} {n : Nat} {st st' : ExecState}
    (h : (argOps 0 ps).map (evalOperand st) = vs) (ho : ∀ o ∈ argOps 0 ps, Op n o) (hf : Frame n st st') :
    (callArgs 0 ps).map (fun a => evalTypedOperand st' a.1 a.2) = vs := by
  rw [List.map_congr_left (callArgs_typed st' ps 0), ← h, ← callArgs_ops, List.map_map]
  exact List.map_congr_left fun o hm => (ho o.2 (by rw [← callArgs_ops]; exact List.mem_map_of_mem hm)).eval hf

theorem bindArgs_mem {ps : List LLVMParam} {m : ByteMem} : ∀ {vs : List LLVMVal} {st st' : ExecState},
    bindArgs st ps vs = some st' → bindArgs { st with mem := m } ps vs = some { st' with mem := m } := by
  induction ps with
  | nil =>
    intro vs st st' h
    cases vs with
    | nil => simp only [bindArgs, Option.some.injEq] at h ⊢; rw [h]
    | cons v vs => simp [bindArgs] at h
  | cons p ps ih =>
    intro vs st st' h
    cases vs with
    | nil => simp [bindArgs] at h
    | cons v vs => simp only [bindArgs] at h ⊢; exact ih h

/-! ## Calls of kernels that return a word -/

theorem quietWord_ok {k : K} (h : quietWord k = true) : k.check = true ∧ k.allocs = false ∧
    quietFn (lower k) = true ∧ ∃ e, k.out = .word .i64 e := by
  simp only [quietWord, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  have := h.2
  split at this
  · exact ⟨_, ‹_›⟩
  · cases this

/-- As `quiet_call`, for a kernel that returns a word. -/
theorem quiet_word {k : K} (hq : quietWord k = true) {M : LLVMModule}
    (hM : M.fns.find? (fun f => f.name == k.name) = some (lower k)) {xs : List Arg}
    {vals : List LLVMVal} {m : ByteMem} (gl : List (GlobalSym × BitVec 64)) (hm : WF m)
    (ha : ArgsRep m k.params xs vals) (hb : k.inBounds xs = true) :
    ∃ x m', k.denote xs = .word .i64 x ∧ m'.allocs = m.allocs ∧ m'.nextAlloc = m.nextAlloc ∧
      Keeps (fun _ => True) m m' ∧
      ∀ (O : Oracle) (st : ExecState) (d : RegName), st.mem = m → st.globals = gl →
        Calls M O st (some d) (.int .i64) k.name vals (bindReg { st with mem := m' } d (.bits .i64 x)) := by
  obtain ⟨hc, hal, hqf, e, ho⟩ := quietWord_ok hq
  obtain ⟨s, v, m', h1, h2, h3⟩ := lower_runs idle k hm ha hb (used_zero hal xs)
    (st := { mem := m, globals := gl }) rfl (by rw [ho]; rfl) (K.check_body hc)
  obtain ⟨x, hx⟩ : ∃ x, k.denote xs = .word .i64 x := by unfold K.denote; rw [ho]; exact ⟨_, rfl⟩
  rw [hx] at h2
  obtain ⟨h2, rfl, h2'⟩ := h2
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  have hs : s.mem = m := by
    have := bindArgs_mem (m := m) h1
    have h : some s = some { s with mem := m } := h1.symm.trans this
    exact congrArg ExecState.mem (Option.some.inj h)
  have hmem : entry ∈ (lower k).blocks := h4 ▸ List.mem_cons_self ..
  let rc0 : RunCall := fun s d _ t g a => extCall idle.oracle s d t g a
  have h6 : ∀ rc f, F ≤ f → execBlockBy rc (lower k) f s entry = .returned (some (.bits .i64 x)) m' :=
    fun rc f hf => ((block_quiet hqf rc rc0 f s entry hmem).1).trans
      (h5 f hf rc0 fun _ _ _ _ _ _ _ => rfl)
  have hn : reserved.contains k.name = false := by
    simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
  refine ⟨x, m', hx, h2', ?_, h2, fun O st d e1 e2 => ?_⟩
  · exact ((block_quiet hqf rc0 rc0 F s entry hmem).2 _ _ (h6 rc0 F (Nat.le_refl _))).trans (by rw [hs])
  · subst e1; subst e2
    exact Calls.fn (fn := lower k) (dst := some d) (ty := .int .i64) hn hM rfl h4 h1
      ⟨F, fun f g _ hg => h6 _ g hg⟩

/-! ## The stage -/

/-- **The obligation for a stage**: `pre` is defined; if threads pay, the rounds and `post` are defined,
the summaries split, and the result is the result of `whole`. -/
def Stage.Fits (s : Stage) (W : Nat) (xs : List Arg) : Prop :=
  s.whole.inBounds xs = true ∧ s.pre.inBounds xs = true ∧ ∀ w, s.pre.denote xs = .word .i64 w →
    truth ((s.go W).eval (s.par.vars0 (xs ++ [.word .i64 w]))) = true →
      s.par.seq.inBounds (xs ++ [.word .i64 w]) = true ∧ s.par.Splittable (xs ++ [.word .i64 w]) ∧
      ∀ B, s.par.seq.denote (xs ++ [.word .i64 w]) = .buf B →
        s.post.inBounds (xs ++ [.word .i64 w] ++ [.bytes B]) = true ∧
        s.post.denote (xs ++ [.word .i64 w] ++ [.bytes B]) = s.whole.denote xs

/-- All that the theorem needs of the module. -/
structure Stage.Linked (s : Stage) (W : Nat) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == s.name) = some (s.fn W)
  name : reserved.contains s.name = false
  whole : quietWord s.whole = true ∧ M.fns.find? (fun f => f.name == s.whole.name) = some (lower s.whole)
  pre : quietWord s.pre = true ∧ M.fns.find? (fun f => f.name == s.pre.name) = some (lower s.pre)
  post : quietWord s.post = true ∧ M.fns.find? (fun f => f.name == s.post.name) = some (lower s.post)
  par : Par.Linked M s.par W
  reduce : s.par.isReduce = true
  params : s.pre.params = s.whole.params ∧ s.par.params = s.whole.params ++ [.word .i64] ∧
    s.post.params = s.par.params ++ [.bytes]

theorem Stage.placed_linked {s : Stage} {W : Nat} {M : LLVMModule} (h : s.placed W M = true) :
    s.Linked W M := by
  simp only [Stage.placed, Stage.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hf⟩, hx⟩, hj⟩ := h
  have hp : ∀ f ∈ s.par.parFns W, f ∈ s.fns W := fun f hf => by simp [Stage.fns, hf]
  have hs : ∀ f ∈ s.par.parFns W, M.fns.find? (fun g => g.name == f.name) = some f :=
    fun f h => (hf f (hp f h)).1
  have hr : ∀ f ∈ s.par.parFns W, reserved.contains f.name = false := fun f h => (hf f (hp f h)).2
  have m1 : startFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m2 : spawnFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m3 : joinFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m4 : finishFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m5 : s.par.workerFn ∈ s.par.parFns W := by simp [Par.parFns]
  refine ⟨(hf (s.fn W) (by simp [Stage.fns])).1, (hf (s.fn W) (by simp [Stage.fns])).2,
    ⟨h7, (hf (lower s.whole) (by simp [Stage.fns])).1⟩, ⟨h8, (hf (lower s.pre) (by simp [Stage.fns])).1⟩,
    ⟨h9, (hf (lower s.post) (by simp [Stage.fns])).1⟩, ?_, h3, h10, h11, h12⟩
  refine ⟨⟨hs, fun g hg => hx g (by rcases hg with rfl | rfl | rfl | rfl <;> simp)⟩,
    ⟨fun g hg => ?_, hs _ m1, hs _ m2, hs _ m3, hs _ m4, hx _ (by simp), hx _ (by simp), ⟨hj, ?_⟩⟩,
    hr (s.par.parentFn W) (by simp [Par.parFns]), h1, Par.quietB_ok h2, fun _ => Par.quietB_ok h4, h5, h6⟩
  · rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hr _ m1
    · exact hr _ m2
    · exact hr _ m3
    · exact hr _ m4
    · exact hr _ m5
  · exact Par.shallow_start (hs _ m1) (hs _ m5) (hs (lower s.par.chunk) (by simp [Par.parFns]))
      (Par.quietB_ok h2).quiet

variable {A : Allocator} {M : LLVMModule} {s : Stage} {W : Nat} {e : BitVec 64}
  {gl : List (GlobalSym × BitVec 64)} {xs : List Arg}

/-- The room of a stage: the threads, the control area, the summary. -/
def Stage.need (s : Stage) (W cost : Nat) : Nat :=
  W * cost + allocCost (s.par.ctlSize W) + allocCost (8 * s.par.width)

theorem Par.reduce_out (h : s.par.isReduce = true) (ys : List Arg) :
    s.par.seq.outSize ys = BitVec.ofNat 64 (8 * s.par.width) := by
  rw [Par.seq_outSize, Par.total]
  unfold Par.isReduce at h
  split at h
  · cases h
  · simp only [*]

/-- A call of the parallel code, from any state. -/
theorem par_call {P : Par} (hL : Par.Linked M P W) (T : Threads A M gl (startName P.name) e)
    (he : gl.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0) {st : ExecState}
    (hg : st.globals = gl) (hm : WF st.mem) {vs : List LLVMVal} (ha : ArgsRep st.mem P.params xs vs)
    (hb : P.seq.inBounds xs = true) (hs : P.Splittable xs) {p : BitVec 64}
    (hl : Lent st.mem xs vs p (P.seq.outSize xs))
    (hr : A.Room (W * T.cost + allocCost (P.ctlSize W)) st.mem) :
    ∃ m', Fills st.mem (P.seq.denote xs) p (P.seq.outSize xs) m' ∧ A.Room 0 m' ∧ ∀ d,
      Calls M A.oracle st (some d) ptrTy P.name (vs ++ [.ptr p, .bits .i64 (P.seq.outSize xs)])
        (bindReg { st with mem := m' } d (.ptr p)) := by
  subst hg
  have : Par.RunsAsSeq M P A st xs vs p := by
    unfold Par.Splittable at hs
    cases hk : P.kind with
    | slices s => rw [hk] at hs; exact Par.correct_slices hk hL st T he hal hm ha hb hs hl hr
    | reduce u o j =>
      rw [hk] at hs
      obtain ⟨S, hs⟩ := hs
      exact Par.correct_reduce hk hL st T he hal hm ha hb hs hl hr
  obtain ⟨F, m', a1, a2, a3⟩ := this
  exact ⟨m', a1, a2, fun d => ⟨F, fun f hf => a3 f hf d⟩⟩

/-- **A stage computes its sequential kernel.** -/
theorem stage_gives (hL : s.Linked W M) (T : Threads A M gl (startName s.par.name) e)
    (he : gl.lookup (startName s.par.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hs : s.Fits W xs) :
    GivesWord A M gl s.name s.whole.params xs (s.whole.denote xs) .i64 (s.need W T.cost) := by
  intro st us dst hm hg ha hr
  subst hg
  obtain ⟨p1, p2, p3⟩ := hL.params
  obtain ⟨b1, b2, b3⟩ := hs
  -- `pre`
  obtain ⟨sa, a1, a2, -⟩ := bind_ok ha (j := 0) (st := { mem := st.mem, globals := st.globals })
    (zero_bound _) (zero_rel _)
  obtain ⟨o1, -, o3, o4⟩ := bind_ops ha a1
  simp only [Nat.zero_add] at o4
  obtain ⟨w, m1, c1, c2, c3, c4, c5⟩ := quiet_word hL.pre.1 hL.pre.2 st.globals hm (p1 ▸ ha) b2
  have hm1 : WF m1 := hm.same c2
  have keep1 : ∀ a, Touch xs us a → m1.readByte a = st.mem.readByte a := fun a ht => by
    obtain ⟨k, hk, hin, _⟩ := ha.touch ht
    exact c4 k hk trivial a hin
  have ha1 : ArgsRep m1 s.whole.params xs us := ha.congr (fun k hk => c2 ▸ hk) keep1
  -- the state after it is the state after binding one word more
  have hap : ArgsRep m1 s.par.params (xs ++ [.word .i64 w]) (us ++ [.bits .i64 w]) :=
    p2 ▸ ha1.append (.word .i64 w .nil)
  let s1 := bindReg { sa with mem := m1 } (rn s.wordAt) (.bits .i64 w)
  obtain ⟨sb, d1, d2, d3, d4, d5, -⟩ := bind_ok hap (j := 0)
    (st := { mem := m1, globals := st.globals }) (zero_bound _) (zero_rel _)
  obtain ⟨q1, -, -, q4⟩ := bind_ops hap d1
  simp only [Nat.zero_add] at d4 q4
  have hsb : sb = s1 := by
    have h := bindArgs_mem (m := m1) a1
    have h2 : lowerParams 0 s.par.params =
        lowerParams 0 s.whole.params ++ [⟨rn s.wordAt, .int .i64, []⟩] := by
      have key : ∀ (ps : List PTy) j, lowerParams j (ps ++ [.word .i64]) =
          lowerParams j ps ++ [⟨rn (2 * (j + ps.length)), .int .i64, []⟩] := by
        intro ps
        induction ps with
        | nil => intro j; rfl
        | cons p ps ih =>
          intro j
          cases p <;> simp [lowerParams, ih, Nat.add_assoc, Nat.add_comm 1]
      rw [p2, key, Nat.zero_add]; rfl
    rw [h2] at d1
    have h3 := (bindArgs_append (qs := [⟨rn s.wordAt, .int .i64, []⟩]) (us := [.bits .i64 w]) h).symm.trans d1
    exact (Option.some.inj h3).symm
  subst hsb
  have hcall : Steps M A.oracle sa
      [.call (some (rn s.wordAt)) (.int .i64) s.pre.name (callArgs 0 s.whole.params)] s1 :=
    Steps.call (callArgs_eval o1 o4 (.refl _ _)) (c5 A.oracle sa _ a2 o3)
  -- the condition
  have R := lowerE_ok (s.go W) d4 d5
  obtain ⟨s2, r1, r2⟩ := R.fresh
  have rle := R.le
  have hgo : (Exp.eval (initVars 0 s.par.params (xs ++ [.word .i64 w]) []).1 (s.go W)) =
    (s.go W).eval (s.par.vars0 (xs ++ [.word .i64 w])) := rfl
  rw [hgo] at r2
  have hm2 : s2.mem = m1 := r1.mem
  have hg2 : s2.globals = st.globals := r1.globals.trans o3
  have lens : s.par.params.length = s.whole.params.length + 1 := by rw [p2]; simp
  -- the end of the function
  have finish : ∀ {x : BitVec 64} {m' : ByteMem}, s.whole.denote xs = .word .i64 x →
      m'.allocs = st.mem.allocs → Keeps (fun _ => True) st.mem m' →
      Ends M A.oracle (s.fn W) sa ⟨bn 0, [], .call (some (rn s.wordAt)) (.int .i64) s.pre.name
        (callArgs 0 s.whole.params) :: (s.goCode W).is, .condBr (s.goCode W).op (bn 1) (bn 2)⟩
        (.returned (some (.bits .i64 x)) m') → ∃ x m', s.whole.denote xs = .word .i64 x ∧
        m'.allocs = st.mem.allocs ∧ Keeps (fun _ => True) st.mem m' ∧
        Calls M A.oracle st (some dst) (.int .i64) s.name us
          (bindReg { st with mem := m' } dst (.bits .i64 x)) := fun h1 h2 h3 h4 =>
    ⟨_, _, h1, h2, h3, Calls.fn (fn := s.fn W) (dst := some dst) (ty := .int .i64) hL.name hL.self rfl rfl a1 h4⟩
  have hbody := hcall.append (Steps.of_all r1.run)
  by_cases ht : truth ((s.go W).eval (s.par.vars0 (xs ++ [.word .i64 w]))) = true
  · -- threads
    obtain ⟨g1, g2, g3⟩ := b3 w c1 ht
    have hout := Par.reduce_out hL.reduce (xs ++ [.word .i64 w])
    have hsm := hL.par.small
    have hw8 : 8 * s.par.width < 2 ^ 63 := by
      have := Par.width_small hsm
      exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hL.par.pos) this
    have hz : (BitVec.ofNat 64 (8 * s.par.width)).toNat = 8 * s.par.width := ofNat_toNat (by omega)
    generalize hn : (s.goCode W).n = n at *
    have hle : 2 * s.par.params.length ≤ n := hn ▸ rle
    obtain ⟨kc, m2, e1, e2, e3, e4, e5, e6, e7, _, e9, e10⟩ := A.calloc m1
      (BitVec.ofNat 64 (8 * s.par.width)) (W * T.cost + allocCost (s.par.ctlSize W)) hm1 (by omega)
      (by rw [hz]; exact A.room_cells hr c2 c3)
    rw [hz] at e5
    have hkb : (BitVec.ofNat 64 kc.base).toNat = kc.base := ofNat_toNat (by have := e3; unfold Sane at this; omega)
    have hm2' : WF m2 := by
      refine ⟨fun k hk => ?_, by rw [e7, List.pairwise_cons]; exact ⟨e6, hm1.apart⟩⟩
      rw [e7] at hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact e3
      · exact hm1.sane k hk
    have ha2 : ArgsRep m2 s.par.params (xs ++ [.word .i64 w]) (us ++ [.bits .i64 w]) :=
      hap.congr (fun k hk => e7 ▸ List.mem_cons_of_mem _ hk) fun a hta => by
        obtain ⟨k, hk, hin, _⟩ := hap.touch hta
        exact e9 k hk trivial a hin
    let s3 := bindReg { ({ s2 with prevBlock := some (bn 0) } : ExecState) with mem := m2 } (rn n)
      (.ptr (BitVec.ofNat 64 kc.base))
    have f3 : Frame (2 * s.par.params.length) s1 s3 :=
      r1.frame.trans (b := s2) (.bind { ({ s2 with prevBlock := some (bn 0) } : ExecState) with mem := m2 } _
        (Nat.le_refl n)) hle
    -- the rounds
    have hlent : Lent m2 (xs ++ [.word .i64 w]) (us ++ [.bits .i64 w]) (BitVec.ofNat 64 kc.base)
        (s.par.seq.outSize (xs ++ [.word .i64 w])) := by
      rw [hout]
      intro _
      refine ⟨kc, e7 ▸ List.mem_cons_self .., e4, by omega, by omega, fun q hq hin => ?_⟩
      obtain ⟨k, hk, hin'⟩ := hap.ptr hq
      exact (e6 k hk).not_in hin hin'
    obtain ⟨m3, ⟨k1, k2, B, k3, k4, k5⟩, k6, k7⟩ := par_call hL.par T he hal (st := s3) hg2 hm2' ha2 g1 g2
      hlent e10
    rw [hout] at k2 k4 k7
    rw [hkb] at k2 k5
    rw [hz] at k2 k4
    obtain ⟨g4, g5⟩ := g3 B k3
    have k1 : m3.allocs = kc :: m1.allocs := k1.trans e7
    have hm3 : WF m3 := hm2'.same (k1.trans e7.symm)
    have old3 : ∀ k ∈ m1.allocs, ∀ a, In a k → m3.readByte a = m1.readByte a := fun k hk a hin =>
      (k2 k (show k ∈ m2.allocs from e7 ▸ List.mem_cons_of_mem _ hk) a hin fun h =>
        (e6 k hk).not_in (a := a) ⟨h.1, by omega⟩ hin).trans (e9 k hk trivial a hin)
    have ha3 : ArgsRep m3 s.post.params (xs ++ [.word .i64 w] ++ [.bytes B])
        (us ++ [.bits .i64 w] ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 (BitVec.ofNat 64 (8 * s.par.width))]) := by
      rw [p3, ← k4]
      refine (hap.congr (fun k hk => k1 ▸ List.mem_cons_of_mem _ hk) fun a hta => ?_).append
        (.bytes B _ ⟨by omega, fun _ => ⟨kc, k1 ▸ List.mem_cons_self .., by omega, by omega⟩, ?_⟩ .nil)
      · obtain ⟨k, hk, hin, _⟩ := hap.touch hta
        exact old3 k hk a hin
      · rw [hkb]; exact k5
    -- `post`
    let s4 := bindReg { s3 with mem := m3 } (rn (n + 1)) (.ptr (BitVec.ofNat 64 kc.base))
    have f4 : Frame (n + 1) s3 s4 := .bind { s3 with mem := m3 } _ (Nat.le_refl _)
    obtain ⟨y, m4, l1, l2, l3, l4, l5⟩ := quiet_word hL.post.1 hL.post.2 st.globals hm3 ha3 g4
    rw [g5] at l1
    let s5 := bindReg { s4 with mem := m4 } (rn (n + 2)) (.bits .i64 y)
    have f5 : Frame (n + 2) s4 s5 := .bind { s4 with mem := m4 } _ (Nat.le_refl _)
    -- `free`
    have l2 : m4.allocs = kc :: m1.allocs := l2.trans k1
    have hm4 : WF m4 := hm3.same (l2.trans k1.symm)
    obtain ⟨m5, n1, n2, n3, _⟩ := A.free m4 kc 0 hm4 (l2 ▸ List.mem_cons_self ..) e2
      (A.room_cells k6 (l2.trans k1.symm) l3)
    have hne : ∀ k ∈ m1.allocs, k.base ≠ kc.base := fun k hk => (e6 k hk).ne e3 (hm1.sane k hk)
    have n2 : m5.allocs = st.mem.allocs := by
      rw [n2, l2, List.filter_cons_of_neg (by simp), ← c2, List.filter_eq_self]
      exact fun k hk => decide_eq_true (hne k hk)
    have r3 : evalOperand s3 (reg n) = .ptr (BitVec.ofNat 64 kc.base) := eval_reg_bind _ _ _
    have r4 : evalOperand s4 (reg n) = .ptr (BitVec.ofNat 64 kc.base) :=
      ((Op.reg (n := n + 1) n (by omega)).eval f4).trans r3
    have r5 : evalOperand s5 (reg n) = .ptr (BitVec.ofNat 64 kc.base) :=
      ((Op.reg (n := n + 2) n (by omega)).eval f5).trans r4
    have args : ∀ {t : ExecState}, Frame (2 * s.par.params.length) s1 t →
        evalOperand t (reg n) = .ptr (BitVec.ofNat 64 kc.base) →
        (callArgs 0 s.par.params ++ s.lentArgs n).map (fun a => evalTypedOperand t a.1 a.2) =
          us ++ [.bits .i64 w] ++
            [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 (BitVec.ofNat 64 (8 * s.par.width))] := by
      intro t hf ht
      rw [List.map_append, callArgs_eval q1 q4 hf]
      congr 1
      exact congrArg (· :: [_]) ht
    have hthreads : Steps M A.oracle { s2 with prevBlock := some (bn 0) } (s.threadsBody n)
        { s5 with mem := m5 } := by
      refine Steps.append (a := [_]) (t := s3) (Steps.call
        (vs := [.bits .i64 (BitVec.ofNat 64 (8 * s.par.width)), .bits .i64 1#64]) rfl
        (Calls.ext (by decide) (by unfold intrinsicResult; rfl) (hL.par.hosts.ext _ (by simp))
          (by rw [← hm2] at e1; exact e1))) ?_
      refine Steps.append (a := [_]) (t := s4) (Steps.call (args f3 r3) (k7 _)) ?_
      refine Steps.append (a := [_]) (t := s5)
        (Steps.call (args (f3.trans f4 (by omega)) r4) (l5 A.oracle s4 _ rfl hg2)) ?_
      exact Steps.call (vs := [.ptr (BitVec.ofNat 64 kc.base)]) (congrArg (· :: []) r5)
        (Calls.void (by decide) (by unfold intrinsicResult; rfl) (hL.par.hosts.ext _ (by simp)) n1)
    have hret : Ends M A.oracle (s.fn W) { s2 with prevBlock := some (bn 0) }
        ⟨bn 1, [], s.threadsBody n, .ret (some (.int .i64, reg (n + 2)))⟩
        (.returned (some (.bits .i64 y)) m5) :=
      Ends.ret (st' := { s5 with mem := m5 }) rfl hthreads fun rc f => by
        show CalleeRes.returned (some (evalOperand s5 (reg (n + 2)))) _ = _
        rw [show evalOperand s5 (reg (n + 2)) = .bits .i64 y from eval_reg_bind _ _ _]
    refine finish l1 n2 (fun k hk _ a hin => ?_) (Ends.cond (b' :=
      ⟨bn 1, [], s.threadsBody n, .ret (some (.int .i64, reg (n + 2)))⟩) rfl hbody r2 rfl ?_ hret)
    · have hk1 : k ∈ m1.allocs := c2 ▸ hk
      have hk4 : k ∈ m3.allocs := k1 ▸ List.mem_cons_of_mem _ hk1
      exact (n3 k (l2 ▸ List.mem_cons_of_mem _ hk1) (hne k hk1) a hin).trans
        ((l4 k hk4 trivial a hin).trans ((old3 k hk1 a hin).trans (c4 k hk trivial a hin)))
    · refine Eq.trans (congrArg (findBlock (s.fn W)) (ite_eq_left ht)) ?_
      rw [← hn]
      rfl
  · -- the sequential kernel
    obtain ⟨y, m2, l1, l2, l3, l4, l5⟩ := quiet_word hL.whole.1 hL.whole.2 st.globals hm1 ha1 b1
    let t0 : ExecState := { s2 with prevBlock := some (bn 0) }
    let s3 := bindReg { t0 with mem := m2 } (rn ((s.goCode W).n + 3)) (.bits .i64 y)
    have fr : Frame (2 * s.whole.params.length) sa t0 :=
      Frame.trans (b := s1) (.bind { sa with mem := m1 } _ (Nat.le_refl _)) r1.frame (by omega)
    have hret : Ends M A.oracle (s.fn W) t0
        ⟨bn 2, [], [.call (some (rn ((s.goCode W).n + 3))) (.int .i64) s.whole.name (callArgs 0 s.whole.params)],
          .ret (some (.int .i64, reg ((s.goCode W).n + 3)))⟩ (.returned (some (.bits .i64 y)) m2) :=
      Ends.ret (st' := s3) rfl (Steps.call (callArgs_eval o1 o4 fr) (l5 A.oracle t0 _ hm2 hg2)) fun rc f => by
        show CalleeRes.returned (some (evalOperand s3 (reg ((s.goCode W).n + 3)))) _ = _
        rw [show evalOperand s3 (reg ((s.goCode W).n + 3)) = .bits .i64 y from eval_reg_bind _ _ _]
    refine finish l1 (l2.trans c2) (fun k hk _ a hin =>
      (l4 k (c2 ▸ hk) trivial a hin).trans (c4 k hk trivial a hin)) (Ends.cond rfl hbody r2 rfl ?_ hret)
    refine Eq.trans (congrArg (findBlock (s.fn W)) (ite_eq_right ht)) ?_
    rfl

end LeanNative.Loop
