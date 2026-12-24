import LeanNative.Proofs.Par.LL.ParentHeap
import LeanNative.Proofs.Par.LL.ParentShape

/-!
# The parent starts its chunks

`start_run`: the code `startC` allocates a cell and an argument object per chunk and starts a thread,
or not: a refused start is recorded in the status.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering

variable {ll : LLVMModule} {f : String} {O : Oracle} {gl : List (GlobalSym × BitVec 64)} {e : BitVec 64}
  {R : Runtime O} {T : Threads O R.Room rtNames ll gl (startName f) e} {n w : BitVec 64} {g : Nat → BitVec 64} {μ : ByteMem}

theorem of_blks {l : List Ch} {k : AllocBlock} (h : k ∈ blks l) : ∃ x ∈ l, k = x.a ∨ k = x.c := by
  induction l with
  | nil => cases h
  | cons y r ih =>
    simp only [blks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · obtain ⟨x, h1, h2⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩
    · exact ⟨y, List.mem_cons_self .., h⟩

theorem Hp.all {m : ByteMem} {l : List AllocBlock} {cs lv : List Ch} {r : Nat} (h : Hp R T n w g μ m l cs lv r) :
    ∀ k ∈ blks cs ++ μ.allocs, k ∈ l := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨x, hx, rfl | rfl⟩ := of_blks hk
    · exact h.allocs ▸ (h.good x hx).args.mem
    · exact h.allocs ▸ (h.good x hx).cell.mem
  · exact h.sub k hk

theorem Upd.trans {a b c : ExecState} {d d' : RegName} {v v' : LLVMVal} (h : Upd a b d v) (h' : Upd b c d' v') (hd : d ≠ d') :
    evalOperand c (.reg d) = v := (h'.other d hd).trans h.new

theorem rt_call (P : Par ll f gl e n w g) {s : String} (h : s ∈ rtNames) :
    (s == "llvm.trap") = false ∧ (∀ a, intrinsicResult s a = none) ∧ ll.fns.find? (fun x => x.name == s) = none := by
  have : s ∉ intrinsics := by revert s; decide
  exact ⟨(intrinsic_none this []).1, fun a => (intrinsic_none this a).2, P.rt s h⟩

theorem run_alloc (P : Par ll f gl e n w g) {st : ExecState} {l : List AllocBlock} {cs lv : List Ch} {r sz : Nat} (d : RegName)
    (h : Hp R T n w g μ st.mem l cs lv (r + 1)) (hz : sz = 16 ∨ sz = 24) :
    ∃ k st', Steps ll O st [allocI d sz] st' ∧ Upd st st' d (.ptr (BitVec.ofNat 64 k.base)) ∧
      Hp R T n w g μ st'.mem (k :: l) cs lv r ∧ (∀ k' ∈ l, Apart k k') ∧
      (k.writable = true ∧ k.base % 8 = 0 ∧ 8 + sz ≤ k.size) ∧ R.Own st'.mem k ∧ Keeps (fun _ => True) st.mem st'.mem := by
  obtain ⟨k, m', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := R.alloc (sz := BitVec.ofNat 32 sz) h.wf h.room
    (by rcases hz with rfl | rfl <;> simp)
  have hsz : (BitVec.ofNat 32 sz).toNat = sz := by rcases hz with rfl | rfl <;> rfl
  rw [h.allocs] at h6 h7
  obtain ⟨c1, c2, c3⟩ := rt_call P (s := "lean_native_rt_alloc_ctor") (by decide)
  refine ⟨k, bindReg { st with mem := m' } d (.ptr (BitVec.ofNat 64 k.base)), Steps.call rfl (Calls.ext c1 (c2 _) c3 h1), upd_bind,
    ?_, h6, ⟨h3, h4, by omega⟩, h9, h8⟩
  refine h.next (m' := m') (by decide) h1 ⟨?_, ?_⟩ h7 (fun _ hx => hx) h.lsub (fun k' hk' => ⟨List.mem_cons_of_mem _ (h.all k' hk'), ?_⟩) h10
  · rw [h7]; intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact h2
    · exact h.wf.sane k' (h.allocs ▸ hk')
  · rw [h7, List.pairwise_cons]; exact ⟨h6, h.allocs ▸ h.wf.apart⟩
  · exact h8 k' (h.allocs ▸ h.all k' hk') trivial

theorem run_set (P : Par ll f gl e n w g) {st : ExecState} {l : List AllocBlock} {cs lv : List Ch} {r i : Nat} {d : RegName}
    {k : AllocBlock} {o : Operand} {v : BitVec 64} (h : Hp R T n w g μ st.mem l cs lv r) (hk : k ∈ l) (ho : R.Own st.mem k)
    (hi : i = 0 ∨ i = 8 ∨ i = 16) (hs : 8 + i + 8 ≤ k.size) (hA : ∀ k' ∈ blks cs ++ μ.allocs, Apart k k')
    (h1 : evalOperand st (.reg d) = .ptr (BitVec.ofNat 64 k.base)) (h2 : evalTypedOperand st (.int .i64) o = .bits .i64 v) :
    ∃ st', Steps ll O st [setI d i o] st' ∧ Frame st st' ∧ Hp R T n w g μ st'.mem l cs lv r ∧
      word st'.mem (k.base + (8 + i)) = .bits .i64 v ∧ SameBut (Word8 (k.base + (8 + i))) st.mem st'.mem ∧ R.Own st'.mem k := by
  have hii : (BitVec.ofNat 32 i).toNat = i := by rcases hi with rfl | rfl | rfl <;> rfl
  have hk' : k ∈ st.mem.allocs := h.allocs ▸ hk
  obtain ⟨m', h3, h4, h5, h6⟩ := R.set (n := BitVec.ofNat 32 i) (v := v) h.wf hk' ho (by omega) (by omega) h.room
  rw [hii] at h4 h5
  obtain ⟨c1, c2, c3⟩ := rt_call P (s := "lean_native_rt_ctor_set_uint64") (by decide)
  refine ⟨{ st with mem := m' }, Steps.call (vs := [.ptr (BitVec.ofNat 64 k.base), .bits .i32 (BitVec.ofNat 32 i), .bits .i64 v]) ?_ (Calls.void c1 (c2 _) c3 h3),
    ⟨rfl, evalOperand_mem⟩, ?_, h4, h5, ?_⟩
  · simp only [List.map_cons, List.map_nil, h2]
    rw [← h1]; rfl
  · refine h.next (m' := m') (by decide) h3 (h.wf.same h5.1) (h5.1.trans h.allocs) (fun _ hx => hx) h.lsub (fun k' hk' => ⟨h.all k' hk', fun b hb => ?_⟩) h6
    refine h5.2 k' (h.allocs ▸ h.all k' hk') b hb fun hw => (hA k' hk').not_in (a := b) ?_ hb
    unfold Word8 at hw
    exact ⟨by omega, by omega⟩
  · refine R.own_keep ho hk' (h5.1 ▸ hk') fun b b1 b2 => h5.2 k hk' b ⟨b1, by omega⟩ ?_
    unfold Word8; omega

/-- The start function does the job of a chunk. -/
theorem job_does (P : Par ll f gl e n w g) {m : ByteMem} {x : Ch} (h : Args n w m x.a x.j) (hm : WF m) :
    (job g x).Does ll gl (startName f) m := by
  intro m1 h1 h2 h3
  have hs := h.size
  have hj : ∀ b, x.a.base ≤ b → b < x.a.base + 32 → (job g x).reads b := fun b b1 b2 => ⟨b1, b2⟩
  obtain ⟨k, hk, k1, k2, k3, k4, -⟩ := h2.reads x.a h.mem x.a.base 32 (by omega) (Nat.le_refl _) (by omega) hj
  have hb : k.base = x.a.base := Nat.le_antisymm k3 k1
  have hl : Lone m1 k := fun k' hk' e' => hm.lone h.mem k'
    (h2.gap x.a h.mem (.inl (hj _ (Nat.le_refl _) (by omega))) k' hk' (e'.trans hb)) (e'.trans hb)
  have hw : ∀ i, 8 + i + 8 ≤ 32 → word m1 (k.base + (8 + i)) = word m (x.a.base + (8 + i)) := fun i hi => by
    rw [hb]
    have := (hm.sane _ h.mem).2.2
    exact word_congr (by omega) fun b hb => h3 b (hj b (by have := hb.1; omega) (by have := hb.2; omega))
  refine ⟨m1, ⟨rfl, fun _ hb => hb.elim, fun _ _ _ _ _ => rfl⟩, fun O => start_gives P.start ?_⟩
  show Gives _ _ _ _ _ [.ptr (BitVec.ofNat 64 x.a.base)] _ _ _
  rw [← hb]
  exact P.worker O h1 hk hl (hb ▸ h.mod) (by omega) ((hw 0 (by omega)).trans h.w0) ((hw 8 (by omega)).trans h.w1)
    ((hw 16 (by omega)).trans h.w2)

theorem run_spawn (P : Par ll f gl e n w g) {st : ExecState} {cs : List Ch} {r i : Nat} {d dc da : RegName} {c a : AllocBlock}
    (hg : st.globals = gl) (h : Hp R T n w g μ st.mem (a :: c :: (blks cs ++ μ.allocs)) cs cs (r + T.cost)) (ha : Args n w st.mem a i) (hoa : R.Own st.mem a)
    (hc : CellAt st.mem c) (hoc : R.Own st.mem c)
    (h1 : evalOperand st (.reg dc) = .ptr (BitVec.ofNat 64 c.base)) (h2 : evalOperand st (.reg da) = .ptr (BitVec.ofNat 64 a.base)) :
    ∃ x st', x.j = i ∧ x.c = c ∧ x.a = a ∧ Steps ll O st [.call (some d) (.int .i32) (spawnName f) [(.ptr 0, .reg dc), (.ptr 0, .reg da)]] st' ∧
      Upd st st' d (.bits .i32 x.s) ∧ Hp R T n w g μ st'.mem (blks (cs ++ [x]) ++ μ.allocs) (cs ++ [x]) (cs ++ [x]) r := by
  let y : Ch := ⟨i, c, a, 0, 0⟩
  have hp := h.wf.apart
  rw [h.allocs, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨p1, p2, -⟩ := hp
  have hcs := hc.size
  have has := ha.size
  have wc : ∀ {b}, Word8 (c.base + 8) b → In b c := fun hb => by unfold Word8 at hb; exact ⟨by omega, by omega⟩
  have ja : ∀ {x : Ch} {b}, 32 ≤ x.a.size → (job g x).touches b → In b x.a := by
    rintro x b hx (hb | hb)
    · have hb : x.a.base ≤ b ∧ b < x.a.base + 32 := hb
      exact ⟨by omega, by omega⟩
    · exact hb.elim
  obtain ⟨s, m', h3, h4, h5, h6⟩ := spawn_ok T P.sym P.spawn P.create P.plain h.wf hc h.live (job_does P (x := y) ha h.wf)
    ⟨fun b hb => ⟨a, ha.mem, ja (x := y) has (.inl hb)⟩, fun b hb => hb.elim, fun _ _ => id⟩
    (fun z hz b => by
      obtain ⟨x, -, rfl⟩ := mem_jobs hz
      exact ⟨fun h => h.elim, fun h => h.elim⟩)
    (fun b hb => ⟨fun ht => (p1 c (List.mem_cons_self ..)).not_in (ja (x := y) has ht) (wc hb), fun z hz ht => by
      obtain ⟨x, hx, rfl⟩ := mem_jobs hz
      exact (p2 x.a (List.mem_append.mpr (.inl (mem_blks hx).1))).not_in (wc hb) (ja (h.good x hx).args.size ht)⟩)
  have same : ∀ k ∈ st.mem.allocs, ∀ b, In b k → ¬ Word8 (c.base + 8) b → m'.readByte b = st.mem.readByte b := by
    intro k hk b hb hw
    refine h4.2 k hk b hb ?_
    rintro (hh | hh | ⟨z, hz, hh⟩)
    · exact hw hh
    · exact hh.elim
    · obtain ⟨x, -, rfl⟩ := mem_jobs hz; exact hh.elim
  have hm' := h.wf.same h4.1
  have hn : Hp R T n w g μ m' (a :: c :: (blks cs ++ μ.allocs)) cs [] r :=
    h.rest hm' (h4.1.trans h.allocs) (fun _ hx => hx) (fun k hk => ⟨h.all k hk, fun b hb =>
      same k (h.allocs ▸ h.all k hk) b hb fun hw => (p2 k hk).not_in (wc hw) hb⟩) (h3 _ h.room)
  have ha' : a ∈ m'.allocs := h4.1 ▸ ha.mem
  have hc' : c ∈ m'.allocs := h4.1 ▸ hc.mem
  have ga : Args n w m' a i := ha.keep h.wf ha' fun b b1 b2 =>
    same a ha.mem b ⟨by omega, by omega⟩ fun hw => (p1 c (List.mem_cons_self ..)).not_in (a := b) ⟨by omega, by omega⟩ (wc hw)
  have oa : R.Own m' a := R.own_keep hoa ha.mem ha' fun b b1 b2 =>
    same a ha.mem b ⟨by omega, by omega⟩ fun hw => (p1 c (List.mem_cons_self ..)).not_in (a := b) ⟨by omega, by omega⟩ (wc hw)
  have oc : R.Own m' c := R.own_keep hoc hc.mem hc' fun b b1 b2 =>
    same c hc.mem b ⟨by omega, by omega⟩ (by unfold Word8; omega)
  have fin : ∀ x : Ch, x.j = i → x.c = c → x.a = a → (x.s = 0 → word m' (c.base + 8) = .bits .i64 x.id) → T.Live m' (jobs g (cs ++ [x])) →
      Hp R T n w g μ m' (blks (cs ++ [x]) ++ μ.allocs) (cs ++ [x]) (cs ++ [x]) r := by
    rintro ⟨_, _, _, s, id⟩ rfl rfl rfl hid hL
    refine ⟨hm', by rw [blks_snoc]; exact hn.allocs, fun k hk => List.mem_append.mpr (.inr hk), hn.old, fun x hx => ?_, fun _ hx => hx, hL, hn.room⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hn.good x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨ga, oa, ⟨hc', hc.wr, hc.mod, hc.size⟩, oc, hid⟩
  have run : Steps ll O st [.call (some d) (.int .i32) (spawnName f) [(.ptr 0, .reg dc), (.ptr 0, .reg da)]]
      (bindReg { st with mem := m' } d (.bits .i32 s)) :=
    Steps.call (vs := [.ptr (BitVec.ofNat 64 c.base), .ptr (BitVec.ofNat 64 a.base)]) (by rw [← h1, ← h2]; rfl) (h6 st (some d) rfl hg)
  rcases h5 with ⟨hs, hL⟩ | ⟨rfl, id, hid, hL⟩
  · refine ⟨⟨i, c, a, s, 0⟩, _, rfl, rfl, rfl, run, upd_bind, fin _ rfl rfl rfl (fun h => absurd h hs) ?_⟩
    have : jobs g (cs ++ [⟨i, c, a, s, 0⟩]) = jobs g cs := by simp [jobs, List.filter_append, List.filter_cons, hs]; exact hs
    rw [this]; exact hL
  · refine ⟨⟨i, c, a, 0, id⟩, _, rfl, rfl, rfl, run, upd_bind, fin _ rfl rfl rfl (fun _ => hid) ?_⟩
    have : jobs g (cs ++ [⟨i, c, a, 0, id⟩]) = jobs g cs ++ [(id, job g y)] := by
      simp [jobs, List.filter_append, List.filter_cons]; rfl
    rw [this]; exact hL

/-- The registers of a chunk. -/
structure Regs (st : ExecState) (x : Ch) : Prop where
  c : evalOperand st (.reg (cR x.j)) = .ptr (BitVec.ofNat 64 x.c.base)
  a : evalOperand st (.reg (aR x.j)) = .ptr (BitVec.ofNat 64 x.a.base)
  s : evalOperand st (.reg (sR x.j)) = .bits .i32 x.s

theorem ca (j : Nat) : cR j ≠ aR j := fun h => V_ne (by decide) (by decide) (by decide) (varReg_inj h).1
theorem cs (j : Nat) : cR j ≠ sR j := fun h => V_ne (by decide) (by decide) (by decide) (varReg_inj h).1
theorem as (j : Nat) : aR j ≠ sR j := fun h => V_ne (by decide) (by decide) (by decide) (varReg_inj h).1

theorem start_one (P : Par ll f gl e n w g) {st : ExecState} {l : List Ch} {r : Nat} (i : Nat) (hg : st.globals = gl)
    (hn : evalOperand st nReg = .bits .i64 n) (hc0 : nReg ≠ .reg (cR i)) (ha0 : nReg ≠ .reg (aR i))
    (h : Hp R T n w g μ st.mem (blks l ++ μ.allocs) l l (r + T.cost + 2)) :
    ∃ x st', x.j = i ∧ Steps ll O st (startI (spawnName f) nReg (.constInt .i64 w) (.constInt .i64 0) i) st' ∧ st'.globals = gl ∧
      Hp R T n w g μ st'.mem (blks (l ++ [x]) ++ μ.allocs) (l ++ [x]) (l ++ [x]) r ∧ Regs st' x ∧
      ∀ d, d ≠ cR i → d ≠ aR i → d ≠ sR i → evalOperand st' (.reg d) = evalOperand st (.reg d) := by
  obtain ⟨c, s1, t1, u1, h1, ap1, ⟨cw, cm, cz⟩, oc1, -⟩ := run_alloc (sz := 16) P (cR i) h (.inl rfl)
  obtain ⟨s2, t2, u2, h2, -, b2, oc2⟩ := run_set P (d := cR i) (k := c) (i := 0) (o := .constInt .i64 0) (v := 0) h1 (List.mem_cons_self ..) oc1
    (.inl rfl) (by omega) ap1 u1.new rfl
  have r2 := (u2.same (.reg (cR i))).trans u1.new
  obtain ⟨s3, t3, u3, h3, -, b3, oc3⟩ := run_set P (d := cR i) (k := c) (i := 8) (o := .constInt .i64 0) (v := 0) h2 (List.mem_cons_self ..) oc2
    (.inr (.inl rfl)) (by omega) ap1 r2 rfl
  have r3 := (u3.same (.reg (cR i))).trans r2
  obtain ⟨a, s4, t4, u4, h4, ap4, ⟨-, am, az⟩, oa4, k4⟩ := run_alloc (sz := 24) P (aR i) h3 (.inr rfl)
  have ma : a ∈ a :: c :: (blks l ++ μ.allocs) := List.mem_cons_self ..
  have mc : c ∈ a :: c :: (blks l ++ μ.allocs) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have apc : Apart a c := ap4 c (List.mem_cons_self ..)
  have ap4' : ∀ k' ∈ blks l ++ μ.allocs, Apart a k' := fun k' hk' => ap4 k' (List.mem_cons_of_mem _ hk')
  have c3 : c ∈ s3.mem.allocs := h3.allocs ▸ List.mem_cons_self ..
  have oc4 : R.Own s4.mem c := R.own_keep oc3 c3 (h4.allocs ▸ mc) fun b b1 b2 => k4 c c3 trivial b ⟨b1, by omega⟩
  have r4 := (u4.other _ (ca i)).trans r3
  have old : ∀ d, d ≠ cR i → d ≠ aR i → evalOperand s4 (.reg d) = evalOperand st (.reg d) := fun d d1 d2 =>
    (u4.other d d2).trans ((u3.same _).trans ((u2.same _).trans (u1.other d d1)))
  have n4 : evalOperand s4 nReg = .bits .i64 n := (old _ (fun h => hc0 (congrArg _ h)) (fun h => ha0 (congrArg _ h))).trans hn
  obtain ⟨s5, t5, u5, h5, w5, b5, oa5⟩ := run_set P (d := aR i) (k := a) (i := 0) (o := nReg) (v := n) h4 ma oa4
    (.inl rfl) (by omega) ap4' u4.new n4
  have q5 := (u5.same (.reg (aR i))).trans u4.new
  obtain ⟨s6, t6, u6, h6, w6, b6, oa6⟩ := run_set P (d := aR i) (k := a) (i := 8) (o := .constInt .i64 w) (v := w) h5 ma oa5
    (.inr (.inl rfl)) (by omega) ap4' q5 rfl
  have q6 := (u6.same (.reg (aR i))).trans q5
  obtain ⟨s7, t7, u7, h7, w7, b7, oa7⟩ := run_set P (d := aR i) (k := a) (i := 16) (o := .constInt .i64 (BitVec.ofNat 64 i)) (v := BitVec.ofNat 64 i) h6 ma oa6
    (.inr (.inr rfl)) (by omega) ap4' q6 rfl
  have q7 := (u7.same (.reg (aR i))).trans q6
  have fr : ∀ o, evalOperand s7 o = evalOperand s4 o := fun o => (u7.same o).trans ((u6.same o).trans (u5.same o))
  have hh : ∀ {m m' : ByteMem} {j : Nat}, j ≤ 16 → m.allocs = a :: c :: (blks l ++ μ.allocs) → SameBut (Word8 (a.base + (8 + j))) m m' → R.Own m c → R.Own m' c := by
    intro m m' j hj ha hb ho
    refine R.own_keep ho (ha ▸ mc) (hb.1 ▸ ha ▸ mc) fun b b1 b2 => hb.2 c (ha ▸ mc) b ⟨b1, by omega⟩ fun hw => ?_
    unfold Word8 at hw
    exact apc.not_in (a := b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have oc7 : R.Own s7.mem c := hh (Nat.le_refl _) h6.allocs b7 (hh (by decide) h5.allocs b6 (hh (by decide) h4.allocs b5 oc4))
  have args : Args n w s7.mem a i := by
    have m5 : a ∈ s5.mem.allocs := h5.allocs ▸ ma
    have m6 : a ∈ s6.mem.allocs := h6.allocs ▸ ma
    refine ⟨h7.allocs ▸ ma, am, by omega, ?_, ?_, w7⟩
    · exact (word_same h6.wf b7 m6 (by omega) (by omega) (by unfold Word8; omega)).trans
        ((word_same h5.wf b6 m5 (by omega) (by omega) (by unfold Word8; omega)).trans w5)
    · exact (word_same h6.wf b7 m6 (by omega) (by omega) (by unfold Word8; omega)).trans w6
  have g7 : s7.globals = gl := by rw [u7.globals, u6.globals, u5.globals, u4.globals, u3.globals, u2.globals, u1.globals, hg]
  obtain ⟨x, s8, rfl, rfl, rfl, t8, u8, h8⟩ := run_spawn P (d := sR i) g7 h7 args oa7 ⟨h7.allocs ▸ mc, cw, cm, by omega⟩ oc7 ((fr _).trans r4) q7
  refine ⟨x, s8, rfl, ?_, u8.globals.trans g7, h8, ⟨(u8.other _ (cs _)).trans ((fr _).trans r4), (u8.other _ (as _)).trans q7, u8.new⟩,
    fun d d1 d2 d3 => (u8.other d d3).trans ((fr _).trans (old d d1 d2))⟩
  exact t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append t8))))))

theorem reg_ne {i j a b s t : Nat} (h : j ≠ i) (ha : a < 10) (hb : b < 10) : varReg (V j a) s ≠ varReg (V i b) t :=
  fun e => V_ne' h ha hb (varReg_inj e).1

theorem Regs.keep {st st' : ExecState} {x : Ch} {i : Nat} (h : Regs st x) (hx : x.j ≠ i)
    (hs : ∀ d, d ≠ cR i → d ≠ aR i → d ≠ sR i → evalOperand st' (.reg d) = evalOperand st (.reg d)) : Regs st' x := by
  refine ⟨(hs _ ?_ ?_ ?_).trans h.c, (hs _ ?_ ?_ ?_).trans h.a, (hs _ ?_ ?_ ?_).trans h.s⟩ <;>
    exact reg_ne hx (by decide) (by decide)

theorem zero_ne {i a s t : Nat} (_ : a < 10) : varReg 0 s ≠ varReg (V i a) t :=
  fun e => lt_V (x := 0) (j := i) (by omega) (varReg_inj e).1

theorem start_run (P : Par ll f gl e n w g) {r : Nat} : ∀ (N i : Nat) {st : ExecState} {l : List Ch}, st.globals = gl →
    evalOperand st nReg = .bits .i64 n → l.map (·.j) = List.range' 0 i → (∀ x ∈ l, Regs st x) →
    Hp R T n w g μ st.mem (blks l ++ μ.allocs) l l (r + (2 + T.cost) * N) →
    ∃ l' st', Steps ll O st (startC (spawnName f) nReg (.constInt .i64 w) (.constInt .i64 0) N i) st' ∧ st'.globals = gl ∧
      l'.map (·.j) = List.range' 0 (i + N) ∧ (∀ x ∈ l', Regs st' x) ∧ Hp R T n w g μ st'.mem (blks l' ++ μ.allocs) l' l' r := by
  intro N
  induction N with
  | zero => intro i st l hg _ hl hr h; exact ⟨l, st, .nil _, hg, hl, hr, h⟩
  | succ N ih =>
    intro i st l hg hn hl hr h
    rw [show r + (2 + T.cost) * (N + 1) = r + (2 + T.cost) * N + T.cost + 2 by rw [Nat.mul_succ]; omega] at h
    obtain ⟨x, s1, rfl, t1, g1, h1, r1, o1⟩ := start_one P (r := r + (2 + T.cost) * N) i hg hn
      (fun h => zero_ne (by decide) (Operand.reg.inj h)) (fun h => zero_ne (by decide) (Operand.reg.inj h)) h
    obtain ⟨l', s2, t2, g2, l2, r2, h2⟩ := ih (x.j + 1) (l := l ++ [x]) g1
      ((o1 _ (zero_ne (by decide)) (zero_ne (by decide)) (zero_ne (by decide))).trans hn)
      (by rw [List.map_append, hl, List.range'_concat]; simp)
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have : y.j ∈ List.range' 0 x.j := hl ▸ List.mem_map_of_mem hy
          rw [List.mem_range'_1] at this
          exact (hr y hy).keep (by omega) o1
        · obtain rfl := List.mem_singleton.mp hy; exact r1) h1
    exact ⟨l', s2, t1.append t2, g2, by rw [l2]; congr 1; omega, r2, h2⟩

end ThreadRules.LL
