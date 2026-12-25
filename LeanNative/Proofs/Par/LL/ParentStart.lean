import LeanNative.Proofs.Par.LL.ParentHeap
import LeanNative.Proofs.Par.LL.ParentShape

/-!
# The parent starts its chunks

`start_run`: the code `startC` allocates a cell and an argument object per chunk and starts a thread,
or not: a refused start is recorded in the status.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering

variable {ll : LLVMModule} {f : String} {O : Oracle} {gl : List (GlobalSym × BitVec 64)} {e : BitVec 64}
  {R : Runtime O} {T : Threads O R.Room rtNames ll gl (startName f) e} {I : Inp} {g : Nat → BitVec 64} {μ : ByteMem} {z0 : BitVec 64}

theorem of_blks {l : List Ch} {k : AllocBlock} (h : k ∈ blks l) : ∃ x ∈ l, k = x.a ∨ k = x.c := by
  induction l with
  | nil => cases h
  | cons y r ih =>
    simp only [blks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · obtain ⟨x, h1, h2⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ h1, h2⟩
    · exact ⟨y, List.mem_cons_self .., h⟩

theorem Hp.all {m : ByteMem} {l : List AllocBlock} {cs lv : List Ch} {r : Nat} (h : Hp R T I g μ m l cs lv r) :
    ∀ k ∈ blks cs ++ μ.allocs, k ∈ l := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨x, hx, rfl | rfl⟩ := of_blks hk
    · exact h.allocs ▸ (h.good x hx).args.mem
    · exact h.allocs ▸ (h.good x hx).cell.mem
  · exact h.sub k hk

theorem Upd.trans {a b c : ExecState} {d d' : RegName} {v v' : LLVMVal} (h : Upd a b d v) (h' : Upd b c d' v') (hd : d ≠ d') :
    evalOperand c (.reg d) = v := (h'.other d hd).trans h.new

theorem rt_call (P : Par ll f gl e I g μ) {s : String} (h : s ∈ rtNames) :
    (s == "llvm.trap") = false ∧ (∀ a, intrinsicResult s a = none) ∧ ll.fns.find? (fun x => x.name == s) = none := by
  have : s ∉ intrinsics := by revert s; decide
  exact ⟨(intrinsic_none this []).1, fun a => (intrinsic_none this a).2, P.rt s h⟩

theorem run_alloc (P : Par ll f gl e I g μ) {st : ExecState} {l : List AllocBlock} {cs lv : List Ch} {r sz : Nat} (d : RegName)
    (h : Hp R T I g μ st.mem l cs lv (r + 1)) (hz : sz = 16 ∨ sz = 24 ∨ sz = 32) :
    ∃ k st', Steps ll O st [allocI d sz] st' ∧ Upd st st' d (.ptr (BitVec.ofNat 64 k.base)) ∧
      Hp R T I g μ st'.mem (k :: l) cs lv r ∧ (∀ k' ∈ l, Disj k k') ∧
      (k.writable = true ∧ k.base % 8 = 0 ∧ 8 + sz ≤ k.size) ∧ R.Own st'.mem k ∧ Keeps (fun _ => True) st.mem st'.mem := by
  obtain ⟨k, m', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := R.alloc (sz := BitVec.ofNat 32 sz) h.wf h.room
    (by rcases hz with rfl | rfl | rfl <;> simp)
  have hsz : (BitVec.ofNat 32 sz).toNat = sz := by rcases hz with rfl | rfl | rfl <;> rfl
  rw [h.allocs] at h6 h7
  obtain ⟨c1, c2, c3⟩ := rt_call P (s := "lean_native_rt_alloc_ctor") (by decide)
  refine ⟨k, bindReg { st with mem := m' } d (.ptr (BitVec.ofNat 64 k.base)), Steps.call rfl (Calls.ext c1 (c2 _) c3 h1), upd_bind,
    ?_, h6, ⟨h3, h4, by omega⟩, h9, h8⟩
  refine h.next (m' := m') (by decide) h1 ⟨?_, ?_⟩ h7 (fun _ hx => hx) h.lsub (fun k' hk' => ⟨List.mem_cons_of_mem _ (h.all k' hk'), ?_⟩) h10
  · rw [h7]; intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact h2
    · exact h.wf.sane k' (h.allocs ▸ hk')
  · rw [h7, List.pairwise_cons]; exact ⟨h6, h.allocs ▸ h.wf.disj⟩
  · exact h8 k' (h.allocs ▸ h.all k' hk') trivial

theorem run_set (P : Par ll f gl e I g μ) {st : ExecState} {l : List AllocBlock} {cs lv : List Ch} {r i : Nat} {d : RegName}
    {k : AllocBlock} {o : Operand} {v : BitVec 64} (h : Hp R T I g μ st.mem l cs lv r) (hk : k ∈ l) (ho : R.Own st.mem k)
    (hi : i = 0 ∨ i = 8 ∨ i = 16 ∨ i = 24) (hs : 8 + i + 8 ≤ k.size) (hA : ∀ k' ∈ blks cs ++ μ.allocs, Disj k k')
    (h1 : evalOperand st (.reg d) = .ptr (BitVec.ofNat 64 k.base)) (h2 : evalTypedOperand st (.int .i64) o = .bits .i64 v) :
    ∃ st', Steps ll O st [setI d i o] st' ∧ Frame st st' ∧ Hp R T I g μ st'.mem l cs lv r ∧
      word st'.mem (k.base + (8 + i)) = .bits .i64 v ∧ SameBut (Word8 (k.base + (8 + i))) st.mem st'.mem ∧ R.Own st'.mem k := by
  have hii : (BitVec.ofNat 32 i).toNat = i := by rcases hi with rfl | rfl | rfl | rfl <;> rfl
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
theorem job_does (P : Par ll f gl e I g μ) {m : ByteMem} {x : Ch} (h : Args I m x.a x.j) (hi : I.In μ m) (hm : Heap m) :
    (job I g x).Does ll gl (startName f) m := by
  intro m1 h1 h2 h3
  have hs := h.size
  have es : I.size = 32 + 8 * I.xs.length := rfl
  have hj : ∀ b, x.a.base ≤ b → b < x.a.base + I.size → (job I g x).reads b := fun b b1 b2 => .inl ⟨b1, b2⟩
  obtain ⟨k, hk, k1, k2, k3, k4, -⟩ := h2.reads x.a h.mem x.a.base I.size (by omega) (Nat.le_refl _) (by omega) hj
  have hb : k.base = x.a.base := Nat.le_antisymm k3 k1
  have hw : ∀ i, 8 + i + 8 ≤ I.size → word m1 (k.base + (8 + i)) = word m (x.a.base + (8 + i)) := fun i hi => by
    rw [hb]
    have := (hm.sane _ h.mem).2.2
    exact word_congr (by omega) fun b hb => h3 b (hj b (by have := hb.1; omega) (by have := hb.2; omega))
  have hi1 : I.In μ m1 := by
    refine ⟨?_, fun b b1 b2 => (h3 b (.inr ⟨b1, b2⟩)).trans (hi.byte b b1 b2)⟩
    by_cases h0 : I.len = 0
    · exact .inl h0
    · obtain ⟨k0, q1, q2, q3⟩ := hi.block.resolve_left h0
      obtain ⟨k', q4, -, -, q5, q6, -⟩ := h2.reads k0 q1 I.p I.len (by omega) q2 q3 fun b b1 b2 => .inr ⟨b1, b2⟩
      exact .inr ⟨k', q4, q5, q6⟩
  refine ⟨m1, ⟨rfl, fun _ hb => hb.elim, fun _ _ _ _ _ => rfl⟩, fun O => start_gives P.start ?_⟩
  show Gives _ _ _ _ _ [.ptr (BitVec.ofNat 64 x.a.base)] _ _ _
  rw [← hb]
  exact P.worker O h1 hk (hb ▸ h.mod) (by omega) ((hw 0 (by omega)).trans h.w0) ((hw 8 (by omega)).trans h.w1)
    ((hw 16 (by omega)).trans h.w2) (fun i v hv => by
      have : i < I.xs.length := (List.getElem?_eq_some_iff.mp hv).1
      have e := (hw (24 + 8 * i) (by omega)).trans ((congrArg (fun q => word m (x.a.base + q)) (by omega)).trans (h.wx i v hv))
      exact (congrArg (fun q => word m1 (k.base + q)) (by omega)).trans e) hi1 h.lt

theorem run_spawn (P : Par ll f gl e I g μ) {st : ExecState} {cs : List Ch} {r i : Nat} {d dc da : RegName} {c a : AllocBlock}
    (hg : st.globals = gl) (h : Hp R T I g μ st.mem (a :: c :: (blks cs ++ μ.allocs)) cs cs (r + T.cost)) (ha : Args I st.mem a i) (hoa : R.Own st.mem a)
    (hc : CellAt st.mem c) (hoc : R.Own st.mem c)
    (h1 : evalOperand st (.reg dc) = .ptr (BitVec.ofNat 64 c.base)) (h2 : evalOperand st (.reg da) = .ptr (BitVec.ofNat 64 a.base)) :
    ∃ x st', x.j = i ∧ x.c = c ∧ x.a = a ∧ Steps ll O st [.call (some d) (.int .i32) (spawnName f) [(.ptr 0, .reg dc), (.ptr 0, .reg da)]] st' ∧
      Upd st st' d (.bits .i32 x.s) ∧ Hp R T I g μ st'.mem (blks (cs ++ [x]) ++ μ.allocs) (cs ++ [x]) (cs ++ [x]) r := by
  let y : Ch := ⟨i, c, a, 0, 0⟩
  have hp := h.wf.disj
  rw [h.allocs, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨p1, p2, -⟩ := hp
  have hcs := hc.size
  have has := ha.size
  have wc : ∀ {b}, Word8 (c.base + 8) b → In b c := fun hb => by unfold Word8 at hb; exact ⟨by omega, by omega⟩
  have es : I.size = 32 + 8 * I.xs.length := rfl
  have ho : ∀ k ∈ μ.allocs, k ∈ blks cs ++ μ.allocs := fun k hk => List.mem_append.mpr (.inr hk)
  obtain ⟨s, m', h3, h4, h5, h6⟩ := spawn_ok T P.sym P.spawn P.create P.plain h.wf hc h.live (job_does P (x := y) ha h.inp h.wf)
    ⟨fun b hb => (touch (x := y) h.inp has (.inl hb)).elim (fun h => ⟨a, ha.mem, h⟩) fun ⟨k, h1, h2, _⟩ => ⟨k, h1, h2⟩, fun b hb => hb.elim, fun _ _ => id⟩
    (fun z hz b => by
      obtain ⟨x, -, rfl⟩ := mem_jobs hz
      exact ⟨fun h => h.elim, fun h => h.elim⟩)
    (fun b hb => ⟨fun ht => by
      rcases touch (x := y) h.rng has ht with h3 | ⟨k, h3, h4, -⟩
      · exact (p1 c (List.mem_cons_self ..)).not_in h3 (wc hb)
      · exact (p2 k (ho k h3)).not_in (wc hb) h4, fun z hz ht => by
      obtain ⟨x, hx, rfl⟩ := mem_jobs hz
      rcases touch h.rng (h.good x hx).args.size ht with h3 | ⟨k, h3, h4, -⟩
      · exact (p2 x.a (List.mem_append.mpr (.inl (mem_blks hx).1))).not_in (wc hb) h3
      · exact (p2 k (ho k h3)).not_in (wc hb) h4⟩)
  have same : ∀ k ∈ st.mem.allocs, ∀ b, In b k → ¬ Word8 (c.base + 8) b → m'.readByte b = st.mem.readByte b := by
    intro k hk b hb hw
    refine h4.2 k hk b hb ?_
    rintro (hh | hh | ⟨z, hz, hh⟩)
    · exact hw hh
    · exact hh.elim
    · obtain ⟨x, -, rfl⟩ := mem_jobs hz; exact hh.elim
  have hm' := h.wf.same h4.1
  have hn : Hp R T I g μ m' (a :: c :: (blks cs ++ μ.allocs)) cs [] r :=
    h.rest hm' (h4.1.trans h.allocs) (fun _ hx => hx) (fun k hk => ⟨h.all k hk, fun b hb =>
      same k (h.allocs ▸ h.all k hk) b hb fun hw => (p2 k hk).not_in (wc hw) hb⟩) (h3 _ h.room)
  have ha' : a ∈ m'.allocs := h4.1 ▸ ha.mem
  have hc' : c ∈ m'.allocs := h4.1 ▸ hc.mem
  have ga : Args I m' a i := ha.keep h.wf ha' fun b b1 b2 =>
    same a ha.mem b ⟨by omega, by omega⟩ fun hw => (p1 c (List.mem_cons_self ..)).not_in (a := b) ⟨by omega, by omega⟩ (wc hw)
  have oa : R.Own m' a := R.own_keep hoa ha.mem ha' fun b b1 b2 =>
    same a ha.mem b ⟨by omega, by omega⟩ fun hw => (p1 c (List.mem_cons_self ..)).not_in (a := b) ⟨by omega, by omega⟩ (wc hw)
  have oc : R.Own m' c := R.own_keep hoc hc.mem hc' fun b b1 b2 =>
    same c hc.mem b ⟨by omega, by omega⟩ (by unfold Word8; omega)
  have fin : ∀ x : Ch, x.j = i → x.c = c → x.a = a → (x.s = 0 → word m' (c.base + 8) = .bits .i64 x.id) → T.Live m' (jobs I g (cs ++ [x])) →
      Hp R T I g μ m' (blks (cs ++ [x]) ++ μ.allocs) (cs ++ [x]) (cs ++ [x]) r := by
    rintro ⟨_, _, _, s, id⟩ rfl rfl rfl hid hL
    refine ⟨hm', by rw [blks_snoc]; exact hn.allocs, fun k hk => List.mem_append.mpr (.inr hk), hn.old, fun x hx => ?_, fun _ hx => hx, hL, hn.room, hn.rng⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hn.good x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨ga, oa, ⟨hc', hc.wr, hc.mod, hc.size⟩, oc, hid⟩
  have run : Steps ll O st [.call (some d) (.int .i32) (spawnName f) [(.ptr 0, .reg dc), (.ptr 0, .reg da)]]
      (bindReg { st with mem := m' } d (.bits .i32 s)) :=
    Steps.call (vs := [.ptr (BitVec.ofNat 64 c.base), .ptr (BitVec.ofNat 64 a.base)]) (by rw [← h1, ← h2]; rfl) (h6 st (some d) rfl hg)
  rcases h5 with ⟨hs, hL⟩ | ⟨rfl, id, hid, hL⟩
  · refine ⟨⟨i, c, a, s, 0⟩, _, rfl, rfl, rfl, run, upd_bind, fin _ rfl rfl rfl (fun h => absurd h hs) ?_⟩
    have : jobs I g (cs ++ [⟨i, c, a, s, 0⟩]) = jobs I g cs := by simp [jobs, List.filter_append, List.filter_cons]; exact hs
    rw [this]; exact hL
  · refine ⟨⟨i, c, a, 0, id⟩, _, rfl, rfl, rfl, run, upd_bind, fin _ rfl rfl rfl (fun _ => hid) ?_⟩
    have : jobs I g (cs ++ [⟨i, c, a, 0, id⟩]) = jobs I g cs ++ [(id, job I g y)] := by
      simp [jobs, List.filter_append]; rfl
    rw [this]; exact hL

/-- The registers of a chunk. `b`: see `cR`. -/
structure Regs (b : Nat) (st : ExecState) (x : Ch) : Prop where
  c : evalOperand st (.reg (cR b x.j)) = .ptr (BitVec.ofNat 64 x.c.base)
  a : evalOperand st (.reg (aR b x.j)) = .ptr (BitVec.ofNat 64 x.a.base)
  s : evalOperand st (.reg (sR b x.j)) = .bits .i32 x.s

theorem ca (b j : Nat) : cR b j ≠ aR b j := fun h => V_ne (by decide) (by decide) (by decide) (varReg_inj h).1
theorem cs (b j : Nat) : cR b j ≠ sR b j := fun h => V_ne (by decide) (by decide) (by decide) (varReg_inj h).1
theorem as (b j : Nat) : aR b j ≠ sR b j := fun h => V_ne (by decide) (by decide) (by decide) (varReg_inj h).1

/-- `st'` comes from `st` without writing registers below `t` and join points below `nj`; memory may differ. -/
structure Aft (t nj : Nat) (st st' : ExecState) : Prop where
  globals : st'.globals = st.globals
  regs : ∀ r, RegBelowJ t nj r → evalOperand st' (.reg r) = evalOperand st (.reg r)

theorem below_mono {t t' j j' : Nat} {r : RegName} (h : RegBelowJ t j r) (ht : t ≤ t') (hj : j ≤ j') : RegBelowJ t' j' r := by
  rcases (OpOldJ.mono (.inl ⟨r, rfl, h⟩) ht hj : OpOldJ t' j' (.reg r)) with ⟨_, e, h⟩ | ⟨_, _, e⟩
  · cases e; exact h
  · cases e

theorem Aft.trans {t j : Nat} {a b c : ExecState} (h : Aft t j a b) (h' : Aft t j b c) : Aft t j a c :=
  ⟨h'.globals.trans h.globals, fun r hr => (h'.regs r hr).trans (h.regs r hr)⟩

theorem Aft.mono {t t' j j' : Nat} {a b : ExecState} (h : Aft t' j' a b) (ht : t ≤ t') (hj : j ≤ j') : Aft t j a b :=
  ⟨h.globals, fun r hr => h.regs r (below_mono hr ht hj)⟩

theorem Aft.op {t j : Nat} {st st' : ExecState} (h : Aft t j st st') {o : Operand} (ho : OpOldJ t j o) : evalOperand st' o = evalOperand st o := by
  rcases ho with ⟨r, rfl, hr⟩ | ⟨_, _, rfl⟩
  · exact h.regs r hr
  · rfl

theorem old_typed {t j : Nat} {o : Operand} (ho : OpOldJ t j o) (st : ExecState) (ty : LLVMType) : evalTypedOperand st ty o = evalOperand st o := by
  rcases ho with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem old_ne {t j s d : Nat} {r : RegName} (h : RegBelowJ t j r) (hs : t ≤ s) : r ≠ varReg d s :=
  fun e => varReg_freshJ (below_mono h hs (Nat.le_refl _)) d e.symm

theorem start_one (P : Par ll f gl e I g μ) {st : ExecState} {l : List Ch} {r b : Nat} {nO : Operand} {xo : List Operand} (i : Nat) (hg : st.globals = gl)
    (hnO : OpOldJ b 0 nO) (hn : evalOperand st nO = .bits .i64 I.n) (hxO : ∀ o ∈ xo, OpOldJ b 0 o)
    (hx : xo.map (evalOperand st) = I.xs.map (.bits .i64)) (hl : xo.length ≤ 1) (hlt : i < I.w.toNat)
    (h : Hp R T I g μ st.mem (blks l ++ μ.allocs) l l (r + T.cost + 2)) :
    ∃ x st', x.j = i ∧ Steps ll O st (startI b (spawnName f) nO (.constInt .i64 I.w) (.constInt .i64 z0) xo i) st' ∧ st'.globals = gl ∧
      Hp R T I g μ st'.mem (blks (l ++ [x]) ++ μ.allocs) (l ++ [x]) (l ++ [x]) r ∧ Regs b st' x ∧
      ∀ d, d ≠ cR b i → d ≠ aR b i → d ≠ sR b i → evalOperand st' (.reg d) = evalOperand st (.reg d) := by
  have hxl : xo.length = I.xs.length := 
    List.length_map (f := evalOperand st) ▸ (congrArg List.length hx).trans (List.length_map (as := I.xs) _)
  have es : I.size = 32 + 8 * I.xs.length := rfl
  obtain ⟨c, s1, t1, u1, h1, ap1, ⟨cw, cm, cz⟩, oc1, -⟩ := run_alloc (sz := 16) P (cR b i) h (.inl rfl)
  obtain ⟨s2, t2, u2, h2, -, b2, oc2⟩ := run_set P (d := cR b i) (k := c) (i := 0) (o := .constInt .i64 z0) (v := z0) h1 (List.mem_cons_self ..) oc1
    (.inl rfl) (by omega) ap1 u1.new rfl
  have r2 := (u2.same (.reg (cR b i))).trans u1.new
  obtain ⟨s3, t3, u3, h3, -, b3, oc3⟩ := run_set P (d := cR b i) (k := c) (i := 8) (o := .constInt .i64 z0) (v := z0) h2 (List.mem_cons_self ..) oc2
    (.inr (.inl rfl)) (by omega) ap1 r2 rfl
  have r3 := (u3.same (.reg (cR b i))).trans r2
  obtain ⟨a, s4, t4, u4, h4, ap4, ⟨-, am, az⟩, oa4, k4⟩ := run_alloc (sz := 24 + 8 * xo.length) P (aR b i) h3 (by omega)
  have ma : a ∈ a :: c :: (blks l ++ μ.allocs) := List.mem_cons_self ..
  have mc : c ∈ a :: c :: (blks l ++ μ.allocs) := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have apc : Disj a c := ap4 c (List.mem_cons_self ..)
  have ap4' : ∀ k' ∈ blks l ++ μ.allocs, Disj a k' := fun k' hk' => ap4 k' (List.mem_cons_of_mem _ hk')
  have c3 : c ∈ s3.mem.allocs := h3.allocs ▸ List.mem_cons_self ..
  have oc4 : R.Own s4.mem c := R.own_keep oc3 c3 (h4.allocs ▸ mc) fun b b1 b2 => k4 c c3 trivial b ⟨b1, by omega⟩
  have r4 := (u4.other _ (ca b i)).trans r3
  have old : ∀ d, d ≠ cR b i → d ≠ aR b i → evalOperand s4 (.reg d) = evalOperand st (.reg d) := fun d d1 d2 =>
    (u4.other d d2).trans ((u3.same _).trans ((u2.same _).trans (u1.other d d1)))
  have A4 : Aft b 0 st s4 := ⟨by rw [u4.globals, u3.globals, u2.globals, u1.globals], fun r hr => old r (old_ne hr (by omega)) (old_ne hr (by omega))⟩
  have n4 : evalOperand s4 nO = .bits .i64 I.n := (A4.op hnO).trans hn
  obtain ⟨s5, t5, u5, h5, w5, b5, oa5⟩ := run_set P (d := aR b i) (k := a) (i := 0) (o := nO) (v := I.n) h4 ma oa4
    (.inl rfl) (by omega) ap4' u4.new ((old_typed hnO _ _).trans n4)
  have q5 := (u5.same (.reg (aR b i))).trans u4.new
  obtain ⟨s6, t6, u6, h6, w6, b6, oa6⟩ := run_set P (d := aR b i) (k := a) (i := 8) (o := .constInt .i64 I.w) (v := I.w) h5 ma oa5
    (.inr (.inl rfl)) (by omega) ap4' q5 rfl
  have q6 := (u6.same (.reg (aR b i))).trans q5
  obtain ⟨s7, t7, u7, h7, w7, b7, oa7⟩ := run_set P (d := aR b i) (k := a) (i := 16) (o := .constInt .i64 (BitVec.ofNat 64 i)) (v := BitVec.ofNat 64 i) h6 ma oa6
    (.inr (.inr (.inl rfl))) (by omega) ap4' q6 rfl
  have q7 := (u7.same (.reg (aR b i))).trans q6
  have fr : ∀ o, evalOperand s7 o = evalOperand s4 o := fun o => (u7.same o).trans ((u6.same o).trans (u5.same o))
  have hh : ∀ {m m' : ByteMem} {j : Nat}, 8 + j + 8 ≤ a.size → m.allocs = a :: c :: (blks l ++ μ.allocs) → SameBut (Word8 (a.base + (8 + j))) m m' → R.Own m c → R.Own m' c := by
    intro m m' j hj ha hb ho
    refine R.own_keep ho (ha ▸ mc) (hb.1 ▸ ha ▸ mc) fun b b1 b2 => hb.2 c (ha ▸ mc) b ⟨b1, by omega⟩ fun hw => ?_
    unfold Word8 at hw
    exact apc.not_in (a := b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have oc7 : R.Own s7.mem c := hh (by omega) h6.allocs b7 (hh (by omega) h5.allocs b6 (hh (by omega) h4.allocs b5 oc4))
  have m5 : a ∈ s5.mem.allocs := h5.allocs ▸ ma
  have m6 : a ∈ s6.mem.allocs := h6.allocs ▸ ma
  have m7 : a ∈ s7.mem.allocs := h7.allocs ▸ ma
  have w0 := (word_same h6.wf b7 m6 (p := a.base + (8 + 0)) (by omega) (by omega) (by unfold Word8; omega)).trans
        ((word_same h5.wf b6 m5 (by omega) (by omega) (by unfold Word8; omega)).trans w5)
  have w1 := (word_same h6.wf b7 m6 (p := a.base + (8 + 8)) (by omega) (by omega) (by unfold Word8; omega)).trans w6
  -- the extra word
  have ext : ∃ s, Steps ll O s7 (xo.zipIdx.map fun p => setI (aR b i) (24 + 8 * p.2) p.1) s ∧ Frame s7 s ∧
      Hp R T I g μ s.mem (a :: c :: (blks l ++ μ.allocs)) l l (r + T.cost) ∧ R.Own s.mem a ∧ R.Own s.mem c ∧ Args I s.mem a i := by
    obtain ⟨xs, ex⟩ : ∃ xs, I.xs = xs := ⟨_, rfl⟩
    rw [ex] at hx hxl es
    match xo, xs, hx, hxO, hl, hxl, es, az, ex with
    | [], [], _, _, _, _, es, az, ex =>
      refine ⟨s7, .nil _, ⟨rfl, fun _ => rfl⟩, h7, oa7, oc7, m7, am, by rw [es]; exact az, w0, w1, w7, fun i v hv => ?_, hlt⟩
      rw [ex] at hv; exact nomatch (show none = some v from hv)
    | [o], [v], hx, hxO, _, _, es, az, ex =>
      replace es : I.size = 40 := es
      replace az : 8 + 32 ≤ a.size := az
      have ho := hxO o (List.mem_cons_self ..)
      have ev : evalOperand s7 o = .bits .i64 v := ((fr o).trans (A4.op ho)).trans (List.cons.inj hx).1
      obtain ⟨s8, t8, u8, h8, w8, b8, oa8⟩ := run_set P (d := aR b i) (k := a) (i := 24) (o := o) (v := v) h7 ma oa7
        (.inr (.inr (.inr rfl))) (by omega) ap4' q7 ((old_typed ho _ _).trans ev)
      refine ⟨s8, t8, u8, h8, oa8, hh (by omega) h7.allocs b8 oc7, h8.allocs ▸ ma, am, by omega, ?_, ?_, ?_, fun j v' hv => ?_, hlt⟩
      · exact (word_same h7.wf b8 m7 (by omega) (by omega) (by unfold Word8; omega)).trans w0
      · exact (word_same h7.wf b8 m7 (by omega) (by omega) (by unfold Word8; omega)).trans w1
      · exact (word_same h7.wf b8 m7 (by omega) (by omega) (by unfold Word8; omega)).trans w7
      · rw [ex] at hv
        match j, hv with
        | 0, hv => cases hv; exact w8
  obtain ⟨s, tx, ux, hX, oaX, ocX, args⟩ := ext
  have g7 : s.globals = gl := by rw [ux.globals, u7.globals, u6.globals, u5.globals, u4.globals, u3.globals, u2.globals, u1.globals, hg]
  have fr : ∀ o, evalOperand s o = evalOperand s4 o := fun o => (ux.same o).trans (fr o)
  obtain ⟨x, s8, rfl, rfl, rfl, t8, u8, h8⟩ := run_spawn P (d := sR b i) g7 hX args oaX ⟨hX.allocs ▸ mc, cw, cm, by omega⟩ ocX ((fr _).trans r4) ((fr _).trans u4.new)
  refine ⟨x, s8, rfl, ?_, u8.globals.trans g7, h8, ⟨(u8.other _ (cs _ _)).trans ((fr _).trans r4), (u8.other _ (as _ _)).trans ((fr _).trans u4.new), u8.new⟩,
    fun d d1 d2 d3 => (u8.other d d3).trans ((fr _).trans (old d d1 d2))⟩
  exact t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (tx.append t8)))))))

theorem reg_ne {i j a b s t : Nat} (h : j ≠ i) (ha : a < 10) (hb : b < 10) : varReg (V j a) s ≠ varReg (V i b) t :=
  fun e => V_ne' h ha hb (varReg_inj e).1

theorem Regs.keep {b : Nat} {st st' : ExecState} {x : Ch} {i : Nat} (h : Regs b st x) (hx : x.j ≠ i)
    (hs : ∀ d, d ≠ cR b i → d ≠ aR b i → d ≠ sR b i → evalOperand st' (.reg d) = evalOperand st (.reg d)) : Regs b st' x := by
  refine ⟨(hs _ ?_ ?_ ?_).trans h.c, (hs _ ?_ ?_ ?_).trans h.a, (hs _ ?_ ?_ ?_).trans h.s⟩ <;>
    exact reg_ne hx (by decide) (by decide)

theorem start_run (P : Par ll f gl e I g μ) {r b : Nat} {nO : Operand} {xo : List Operand} (hnO : OpOldJ b 0 nO) (hxO : ∀ o ∈ xo, OpOldJ b 0 o) (hlen : xo.length ≤ 1) :
    ∀ (N i : Nat) {st : ExecState} {l : List Ch}, i + N ≤ I.w.toNat → st.globals = gl →
    evalOperand st nO = .bits .i64 I.n → xo.map (evalOperand st) = I.xs.map (.bits .i64) → l.map (·.j) = List.range' 0 i → (∀ x ∈ l, Regs b st x) →
    Hp R T I g μ st.mem (blks l ++ μ.allocs) l l (r + (2 + T.cost) * N) →
    ∃ l' st', Steps ll O st (startC b (spawnName f) nO (.constInt .i64 I.w) (.constInt .i64 z0) xo N i) st' ∧ Aft b 0 st st' ∧
      l'.map (·.j) = List.range' 0 (i + N) ∧ (∀ x ∈ l', Regs b st' x) ∧ Hp R T I g μ st'.mem (blks l' ++ μ.allocs) l' l' r := by
  intro N
  induction N with
  | zero => intro i st l _ hg _ _ hl hr h; exact ⟨l, st, .nil _, ⟨rfl, fun _ _ => rfl⟩, hl, hr, h⟩
  | succ N ih =>
    intro i st l hW hg hn hx hl hr h
    rw [show r + (2 + T.cost) * (N + 1) = r + (2 + T.cost) * N + T.cost + 2 by rw [Nat.mul_succ]; omega] at h
    obtain ⟨x, s1, rfl, t1, g1, h1, r1, o1⟩ := start_one P (r := r + (2 + T.cost) * N) (z0 := z0) i hg hnO hn hxO hx hlen (by omega) h
    have A1 : Aft b 0 st s1 := ⟨g1.trans hg.symm, fun r hr => o1 r (old_ne hr (by omega)) (old_ne hr (by omega)) (old_ne hr (by omega))⟩
    obtain ⟨l', s2, t2, A2, l2, r2, h2⟩ := ih (x.j + 1) (l := l ++ [x]) (by omega) g1 ((A1.op hnO).trans hn)
      ((List.map_congr_left fun o ho => A1.op (hxO o ho)).trans hx)
      (by rw [List.map_append, hl, List.range'_concat]; simp)
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have : y.j ∈ List.range' 0 x.j := hl ▸ List.mem_map_of_mem hy
          rw [List.mem_range'_1] at this
          exact (hr y hy).keep (by omega) o1
        · obtain rfl := List.mem_singleton.mp hy; exact r1) h1
    exact ⟨l', s2, t1.append t2, A1.trans A2, by rw [l2]; congr 1; omega, r2, h2⟩

end ThreadRules.LL
