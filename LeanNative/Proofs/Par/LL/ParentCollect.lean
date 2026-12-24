import LeanNative.Proofs.Par.LL.ParentStart
import LeanNative.Proofs.Par.LL.LoopRun

/-!
# The parent collects its chunks

`collect_run`: a chunk whose thread was started is joined, any other is computed by a direct call of
the worker. The sum of the values is returned and all blocks of the parent are freed.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering

variable {ll : LLVMModule} {f : String} {O : Oracle} {gl : List (GlobalSym × BitVec 64)} {e : BitVec 64}
  {R : Runtime O} {T : Threads O R.Room ll gl (startName f) e} {n w : BitVec 64} {g : Nat → BitVec 64} {μ : ByteMem}

/-! ## Registers -/

/-- A register that is no register of the start phase and no earlier sum. -/
structure Far (k : Nat) (d : RegName) : Prop where
  c : ∀ j, cR j ≠ d
  a : ∀ j, aR j ≠ d
  s : ∀ j, sR j ≠ d
  sum : ∀ j t, j < k → varReg (V j 5) t ≠ d

/-- 5 is the sum of a chunk; 6, 7 and 8 are the registers of its join and of its direct call. -/
theorem far_var {k t : Nat} : Far k (varReg (V k 5) t) ∧ Far k (varReg (V k 6) t) ∧
    Far k (varReg (V k 7) t) ∧ Far k (varReg (V k 8) t) := by
  have far : ∀ a, 4 ≤ a → a < 10 → Far k (varReg (V k a) t) := fun a h h' => by
    refine ⟨fun j e => ?_, fun j e => ?_, fun j e => ?_, fun j s hj e => V_ne' (by omega) (by decide) h' (varReg_inj e).1⟩ <;>
      exact V_ne (by omega) (by decide) h' (varReg_inj e).1
  exact ⟨far 5 (by decide) (by decide), far 6 (by decide) (by decide), far 7 (by decide) (by decide),
    far 8 (by decide) (by decide)⟩
theorem far_tmp {k t : Nat} : Far k (tmpReg t) :=
  ⟨fun _ => varReg_ne_tmpReg _ _ _, fun _ => varReg_ne_tmpReg _ _ _, fun _ => varReg_ne_tmpReg _ _ _, fun _ _ _ => varReg_ne_tmpReg _ _ _⟩
theorem far_phi {k u p : Nat} : Far k (jpPhiReg u p) :=
  ⟨fun _ => varReg_ne_jpPhiReg _ _ _ _, fun _ => varReg_ne_jpPhiReg _ _ _ _, fun _ => varReg_ne_jpPhiReg _ _ _ _, fun _ _ _ => varReg_ne_jpPhiReg _ _ _ _⟩

/-- The operands that hold the sum before chunk `k`. -/
def SumOp (k : Nat) (o : Operand) : Prop := o = .constInt .i64 0 ∨ ∃ j t, j < k ∧ o = .reg (varReg (V j 5) t)

theorem SumOp.typed {k : Nat} {o : Operand} (h : SumOp k o) (st : ExecState) (ty : LLVMType) :
    evalTypedOperand st ty o = evalOperand st o := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

/-- `st'` comes from `st` by writing far registers and memory. -/
structure Aft (k : Nat) (st st' : ExecState) : Prop where
  globals : st'.globals = st.globals
  regs : ∀ x, Regs st x → Regs st' x
  sum : ∀ o, SumOp k o → evalOperand st' o = evalOperand st o

theorem Aft.trans {k : Nat} {a b c : ExecState} (h : Aft k a b) (h' : Aft k b c) : Aft k a c :=
  ⟨h'.globals.trans h.globals, fun x hx => h'.regs x (h.regs x hx), fun o ho => (h'.sum o ho).trans (h.sum o ho)⟩

theorem Upd.later {k : Nat} {st st' : ExecState} {d : RegName} {v : LLVMVal} (h : Upd st st' d v) (hd : Far k d) : Aft k st st' := by
  refine ⟨h.globals, fun x hx => ⟨(h.other _ (hd.c _)).trans hx.c, (h.other _ (hd.a _)).trans hx.a, (h.other _ (hd.s _)).trans hx.s⟩, ?_⟩
  rintro o (rfl | ⟨j, t, hj, rfl⟩)
  · rfl
  · exact h.other _ (hd.sum j t hj)

theorem Frame.later {k : Nat} {st st' : ExecState} (h : Frame st st') : Aft k st st' :=
  ⟨h.globals, fun _ hx => ⟨(h.same _).trans hx.c, (h.same _).trans hx.a, (h.same _).trans hx.s⟩, fun o _ => h.same o⟩

theorem frame_prev {st : ExecState} {p : Option BlockLabel} : Frame st { st with prevBlock := p } := by
  refine ⟨rfl, fun o => ?_⟩
  induction o with
  | aggCons a b h1 h2 => simp only [evalOperand, h1, h2]
  | _ => rfl

/-! ## Memory steps -/

theorem run_dec (P : Par ll f gl e n w g) {st : ExecState} {l1 l2 : List AllocBlock} {k : AllocBlock} {cs cs' lv : List Ch} {r : Nat}
    {d : RegName} (h : Hp R T n w g μ st.mem (l1 ++ k :: l2) cs lv r) (ho : R.Own st.mem k)
    (hc : ∀ x ∈ cs', x ∈ cs) (hl : ∀ x ∈ lv, x ∈ cs') (hs : ∀ k' ∈ blks cs' ++ μ.allocs, k' ∈ l1 ++ l2)
    (h1 : evalOperand st (.reg d) = .ptr (BitVec.ofNat 64 k.base)) :
    ∃ st', Steps ll O st [decI d] st' ∧ Frame st st' ∧ Hp R T n w g μ st'.mem (l1 ++ l2) cs' lv r ∧
      Keeps (fun k' => k'.base ≠ k.base) st.mem st'.mem := by
  have hk : k ∈ st.mem.allocs := by rw [h.allocs]; simp
  obtain ⟨m', h3, h4, h5, h6⟩ := R.dec h.wf hk ho h.room
  have hf : st.mem.allocs.filter (fun k' => k'.base != k.base) = l1 ++ l2 := by
    rw [h.allocs]; exact filter_base (h.allocs ▸ h.wf.apart) (h.allocs ▸ h.wf.sane)
  obtain ⟨c1, c2, c3⟩ := rt_call P (s := "lean_native_rt_dec") (by decide)
  refine ⟨{ st with mem := m' }, Steps.call (vs := [.ptr (BitVec.ofNat 64 k.base)]) (by rw [← h1]; rfl) (Calls.void c1 (c2 _) c3 h3),
    ⟨rfl, evalOperand_mem⟩, ?_, h5⟩
  refine h.next (m' := m') ⟨?_, ?_⟩ (h4.trans hf) hc hl (fun k' hk' => ⟨hs k' hk', ?_⟩) h6
  · rw [h4]; exact fun x hx => h.wf.sane x (List.mem_filter.mp hx).1
  · rw [h4]; exact h.wf.apart.sublist List.filter_sublist
  · have := hs k' hk'
    rw [← hf, List.mem_filter, bne_iff_ne] at this
    exact h5 k' this.1 this.2

theorem Hp.heads {m : ByteMem} {x : Ch} {r lv : List Ch} {q : Nat} (h : Hp R T n w g μ m (blks (x :: r) ++ μ.allocs) (x :: r) lv q) :
    Apart x.a x.c ∧ ∀ k ∈ blks r ++ μ.allocs, Apart x.a k ∧ Apart x.c k := by
  have hp := h.wf.apart
  rw [h.allocs] at hp
  simp only [blks, List.append_assoc, List.cons_append, List.nil_append] at hp
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨-, ⟨p1, p2, -⟩, p3⟩ := hp
  refine ⟨p1 _ (List.mem_cons_self ..), fun k hk => ?_⟩
  rcases List.mem_append.mp hk with hk | hk
  · exact ⟨(p3 k hk _ (List.mem_cons_self ..)).symm, (p3 k hk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm⟩
  · exact ⟨p1 k (List.mem_cons_of_mem _ hk), p2 k hk⟩

/-- Free the cell and the argument object of the first chunk. -/
theorem run_free (P : Par ll f gl e n w g) {st : ExecState} {x : Ch} {r : List Ch} {q : Nat}
    (h : Hp R T n w g μ st.mem (blks (x :: r) ++ μ.allocs) (x :: r) r q) (hr : Regs st x) :
    ∃ st', Steps ll O st [decI (cR x.j), decI (aR x.j)] st' ∧ Frame st st' ∧ Hp R T n w g μ st'.mem (blks r ++ μ.allocs) r r q := by
  obtain ⟨p1, -⟩ := h.heads
  have gx := h.good x (List.mem_cons_self ..)
  have hsub : ∀ k ∈ blks r ++ μ.allocs, k ∈ (blks r ++ [x.a]) ++ μ.allocs := fun k hk => by
    simp only [List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · exact .inl (.inl hk)
    · exact .inr hk
  have h' : Hp R T n w g μ st.mem ((blks r ++ [x.a]) ++ x.c :: μ.allocs) (x :: r) r q := by
    have e : blks (x :: r) ++ μ.allocs = (blks r ++ [x.a]) ++ x.c :: μ.allocs := by simp [blks]
    rw [e] at h; exact h
  obtain ⟨s1, t1, u1, h1, k1⟩ := run_dec P (cs' := r) h' gx.cown (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx) hsub hr.c
  rw [show (blks r ++ [x.a]) ++ μ.allocs = blks r ++ x.a :: μ.allocs by simp] at h1
  have am : x.a ∈ s1.mem.allocs := by rw [h1.allocs]; simp
  have hne : x.a.base ≠ x.c.base := by
    have := (h.wf.sane _ gx.args.mem).1
    have := (h.wf.sane _ gx.cell.mem).1
    unfold Apart at p1; omega
  have oa : R.Own s1.mem x.a := R.own_keep gx.aown gx.args.mem am fun b b1 b2 =>
    k1 x.a gx.args.mem hne b ⟨b1, by have := gx.args.size; omega⟩
  obtain ⟨s2, t2, u2, h2, -⟩ := run_dec P (cs' := r) h1 oa (fun _ hx => hx) (fun _ hx => hx) (fun _ hk => hk) ((u1.same _).trans hr.a)
  exact ⟨s2, t1.append t2, ⟨u2.globals.trans u1.globals, fun o => (u2.same o).trans (u1.same o)⟩, h2⟩

/-- Join the first chunk and read its value from the cell. -/
theorem run_join (P : Par ll f gl e n w g) {st : ExecState} {x : Ch} {r : List Ch} {q k : Nat} {d d' : RegName}
    (h : Hp R T n w g μ st.mem (blks (x :: r) ++ μ.allocs) (x :: r) (x :: r) q) (hr : Regs st x) (hs : x.s = 0) (hg : st.globals = gl)
    (hd : Far k d) (hd' : Far k d') :
    ∃ st', Steps ll O st [.call (some d) (.int .i32) (joinName f) [(.ptr 0, .reg (cR x.j))], getAt d' (cR x.j) 8] st' ∧ Aft k st st' ∧
      evalOperand st' (.reg d') = .bits .i64 (g x.j) ∧ Hp R T n w g μ st'.mem (blks (x :: r) ++ μ.allocs) (x :: r) r q := by
  obtain ⟨p1, p2⟩ := h.heads
  have gx := h.good x (List.mem_cons_self ..)
  have hcs := gx.cell.size
  have hj : jobs g (x :: r) = (x.id, job g x) :: jobs g r := by
    have : (x.s == 0) = true := beq_iff_eq.mpr hs
    simp only [jobs, List.filter_cons, this]; rfl
  have wc : ∀ {b}, Word8 (x.c.base + 16) b → In b x.c := fun hb => by unfold Word8 at hb; exact ⟨by omega, by omega⟩
  have hL := h.live
  rw [hj] at hL
  obtain ⟨m', h1, h2, -, h3, h4, h5⟩ := join_ok T P.join P.wait h.wf gx.cell (gx.tid hs) hL (by
    intro b hb y hy ht
    rw [← hj] at hy
    obtain ⟨z, hz, rfl⟩ := mem_jobs hy
    have hzs := (h.good z hz).args.size
    rcases ht with ht | ht
    · have ht : z.a.base + 8 ≤ b ∧ b < z.a.base + 32 := ht
      have hin : In b z.a := ⟨by omega, by omega⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact p1.not_in hin (wc hb)
      · exact (p2 z.a (List.mem_append.mpr (.inl (mem_blks hz).1))).2.not_in (wc hb) hin
    · exact ht.elim)
  have same : ∀ k ∈ st.mem.allocs, ∀ b, In b k → ¬ Word8 (x.c.base + 16) b → m'.readByte b = st.mem.readByte b := by
    intro k hk b hb hw
    refine h4.2 k hk b hb ?_
    rintro (hh | hh | ⟨z, hz, hh⟩)
    · exact hw hh
    · exact hh.elim
    · obtain ⟨x, -, rfl⟩ := mem_jobs hz; exact hh.elim
  have all : ∀ k ∈ blks r ++ μ.allocs, ∀ b, In b k → m'.readByte b = st.mem.readByte b := fun k hk b hb =>
    same k (h.allocs ▸ h.all k (by
      simp only [blks, List.mem_append] at hk ⊢
      rcases hk with hk | hk
      · exact .inl (.inl hk)
      · exact .inr hk)) b hb fun hw => (p2 k hk).2.not_in (wc hw) hb
  have hm' := h.wf.same h4.1
  have hn : Hp R T n w g μ m' (blks (x :: r) ++ μ.allocs) (x :: r) r q := by
    refine ⟨hm', h4.1.trans h.allocs, h.sub, fun k hk b hb => (all k (List.mem_append.mpr (.inr hk)) b hb).trans (h.old k hk b hb), fun y hy => ?_,
      fun y hy => List.mem_cons_of_mem _ hy, h2, h1 _ h.room⟩
    have gy := h.good y hy
    refine gy.keep h.wf (h4.1 ▸ gy.args.mem) (h4.1 ▸ gy.cell.mem) (fun b hb => ?_) (fun b hb hw => ?_)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact same _ gx.args.mem b hb fun hw => p1.not_in hb (wc hw)
      · exact all _ (List.mem_append.mpr (.inl (mem_blks hy).1)) b hb
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact same _ gx.cell.mem b hb hw
      · exact all _ (List.mem_append.mpr (.inl (mem_blks hy).2)) b hb
  obtain ⟨c1, c2, c3⟩ := rt_call P (s := "lean_native_rt_ctor_get_uint64") (by decide)
  have u1 : Upd st (bindReg { st with mem := m' } d (.bits .i32 0#32)) d (.bits .i32 0#32) := upd_bind
  have r1 := (u1.later hd).regs x hr
  have hget := R.get (n := 8#32) hm' (h4.1 ▸ gx.cell.mem) (hn.good x (List.mem_cons_self ..)).cown (by decide) (by
    show 8 + 8 + 8 ≤ _; omega)
  have h3 : word m' (x.c.base + (8 + (8#32).toNat)) = .bits .i64 (g x.j) := h3
  rw [h3] at hget
  have u2 : Upd (bindReg { st with mem := m' } d (.bits .i32 0#32)) (bindReg { (bindReg { st with mem := m' } d (.bits .i32 0#32)) with mem := m' } d' (.bits .i64 (g x.j))) d' _ := upd_bind
  refine ⟨_, Steps.append (a := [_]) (Steps.call (vs := [.ptr (BitVec.ofNat 64 x.c.base)]) (by rw [← hr.c]; rfl) (h5 st (some d) rfl hg))
    (Steps.call (vs := [.ptr (BitVec.ofNat 64 x.c.base), .bits .i32 8#32]) (by rw [← r1.c]; rfl) (Calls.ext c1 (c2 _) c3 hget)),
    (u1.later hd).trans (u2.later hd'), u2.new, hn⟩

/-- The direct call of the worker, when no thread runs for the chunk. -/
theorem run_miss (P : Par ll f gl e n w g) {st : ExecState} {x : Ch} {r : List Ch} {q k : Nat} {d : RegName}
    (h : Hp R T n w g μ st.mem (blks (x :: r) ++ μ.allocs) (x :: r) (x :: r) q) (hr : Regs st x) (hs : x.s ≠ 0) (hg : st.globals = gl)
    (hd : Far k d) :
    ∃ st', Steps ll O st [.call (some d) (.int .i64) (workerName f) [(.ptr 0, .reg (aR x.j))]] st' ∧ Aft k st st' ∧
      evalOperand st' (.reg d) = .bits .i64 (g x.j) ∧ Hp R T n w g μ st'.mem (blks (x :: r) ++ μ.allocs) (x :: r) r q := by
  have gx := (h.good x (List.mem_cons_self ..)).args
  have u : Upd st (bindReg { st with mem := st.mem } d (.bits .i64 (g x.j))) d _ := upd_bind
  refine ⟨_, Steps.call (vs := [.ptr (BitVec.ofNat 64 x.a.base)]) (by rw [← hr.a]; rfl)
    (P.worker O h.wf gx.mem gx.mod gx.size gx.w0 gx.w1 gx.w2 st (some d) rfl hg), u.later hd, u.new, ?_⟩
  have hj : jobs g (x :: r) = jobs g r := by
    have : (x.s == 0) = false := beq_eq_false_iff_ne.mpr hs
    simp only [jobs, List.filter_cons, this]; rfl
  exact ⟨h.wf, h.allocs, h.sub, h.old, h.good, fun y hy => List.mem_cons_of_mem _ hy, hj ▸ h.live, h.room⟩

/-! ## Single instructions -/

/-- The outcome of the test of a status. -/
def bit (s : BitVec 32) : BitVec 1 := if s = 0 then 1#1 else 0#1

/-- `z` and the values of the chunks `k, .., k + N - 1`. -/
def sumFrom (g : Nat → BitVec 64) (k N : Nat) (z : BitVec 64) : BitVec 64 := (List.range' k N).foldl (fun z j => z + g j) z

theorem step_test (rc : RunCall) {st : ExecState} {d r : RegName} {s : BitVec 32} (h : evalOperand st (.reg r) = .bits .i32 s) :
    stepInstrBy rc st (.icmp d .eq (.int .i32) (.reg r) (.constInt .i32 0)) = .inr (bindReg st d (.bits .i1 (bit s))) := by
  have h2 : evalOperand st (.constInt .i32 0) = .bits .i32 0#32 := rfl
  simp only [stepInstrBy, h, h2, ↓reduceDIte, icmpEval]
  by_cases hs : s = 0
  · subst hs; rfl
  · have h3 : (s == 0#32) = false := beq_eq_false_iff_ne.mpr hs
    have h4 : bit s = 0#1 := ite_eq_right hs
    rw [h4]
    show Sum.inr (bindReg st d (.bits .i1 (if (s == 0#32) = true then 1#1 else 0#1))) = _
    rw [h3]; rfl

theorem step_sum (rc : RunCall) {st : ExecState} {d : RegName} {o o' : Operand} {a b : BitVec 64}
    (h : evalOperand st o = .bits .i64 a) (h' : evalOperand st o' = .bits .i64 b) :
    stepInstrBy rc st (.add d .none .i64 o o') = .inr (bindReg st d (.bits .i64 (a + b))) := by
  simp only [stepInstrBy, h, h', binResult, ↓reduceDIte]; rfl

theorem upd_plain {st : ExecState} {d : RegName} {v : LLVMVal} : Upd st (bindReg st d v) d v := upd_bind (m := st.mem)

/-! ## All chunks -/

/-- The labels of the blocks from chunk `k` on. -/
def New (k : Nat) (l : BlockLabel) : Prop := (∃ q, 2 * k + 2 ≤ q ∧ l = blkLabel q) ∨ ∃ q, k ≤ q ∧ l = jpLabel q

theorem collect_run (P : Par ll f gl e n w g) {fn : LLVMFn} : ∀ (N k t : Nat) {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr}
    {o : Operand} {st st1 : ExecState} {z : BitVec 64} {l : List Ch}, l.map (·.j) = List.range' k N → (∀ x ∈ l, Regs st1 x) →
    st1.globals = gl → SumOp k o → evalOperand st1 o = .bits .i64 z → Hp R T n w g μ st1.mem (blks l ++ μ.allocs) l l 0 →
    Steps ll O (commitPhis st (evalPhis st st.prevBlock phis)) acc st1 →
    (∀ l, New k l → findBlock fn l = (stage (joinName f) (workerName f) phiOf N k t lbl phis acc o).tail.find? (·.label == l)) →
    ∃ b rest m', stage (joinName f) (workerName f) phiOf N k t lbl phis acc o = b :: rest ∧ b.label = lbl ∧ m'.allocs = μ.allocs ∧
      Keeps (fun _ => True) μ m' ∧
      Ends ll O fn st b (.returned (some (.bits .i64 (sumFrom g k N z))) m') := by
  intro N
  induction N with
  | zero =>
    intro k t lbl phis acc o st st1 z l hl _ _ ho hz h hS _
    obtain rfl : l = [] := List.map_eq_nil_iff.mp hl
    refine ⟨_, _, st1.mem, rfl, rfl, h.allocs, fun k hk _ b hb => h.old k hk b hb, Ends.term hS ⟨0, fun _ _ _ _ => ?_⟩⟩
    show CalleeRes.returned (some (evalTypedOperand st1 _ o)) st1.mem = _
    rw [ho.typed, hz]; rfl
  | succ N ih =>
    intro k t lbl phis acc o st st1 z l hl hr hg ho hz h hS hF
    obtain ⟨x, r, rfl, hx, hl⟩ : ∃ x r, l = x :: r ∧ x.j = k ∧ r.map (·.j) = List.range' (k + 1) N := by
      cases l with
      | nil => simp at hl
      | cons x r =>
        rw [List.map_cons, List.range'_succ, List.cons.injEq] at hl
        exact ⟨x, r, rfl, hl.1, hl.2⟩
    subst hx
    -- from the join point of the chunk on
    have land : ∀ s3 : ExecState, Aft x.j st1 s3 → evalPhis s3 s3.prevBlock (phiOf x.j t) = [(jpPhiReg x.j (V x.j 4), .bits .i64 (g x.j))] →
        Hp R T n w g μ s3.mem (blks (x :: r) ++ μ.allocs) (x :: r) r 0 →
        ∃ b m', findBlock fn (jpLabel x.j) = some b ∧ m'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ m' ∧
          Ends ll O fn s3 b (.returned (some (.bits .i64 (sumFrom g x.j (N + 1) z))) m') := by
      intro s3 L3 hp h3
      have u4 : Upd s3 (bindReg s3 (jpPhiReg x.j (V x.j 4)) (.bits .i64 (g x.j))) _ _ := upd_plain
      have L4 := L3.trans (u4.later far_phi)
      obtain ⟨s5, t5, u5, h5⟩ := run_free P (st := bindReg s3 (jpPhiReg x.j (V x.j 4)) (.bits .i64 (g x.j))) h3 (L4.regs x (hr x (List.mem_cons_self ..)))
      have L5 := L4.trans u5.later
      have u6 : Upd s5 (bindReg s5 (varReg (V x.j 5) (t + 4)) (.bits .i64 (z + g x.j : BitVec 64))) _ _ := upd_plain
      have L6 := L5.trans (u6.later far_var.1)
      obtain ⟨b, rest, m', e1, e2, e3, e4, e5⟩ := ih (x.j + 1) (t + 5) (lbl := jpLabel x.j) (phis := phiOf x.j t) (acc := nextI x.j t o)
        (o := .reg (varReg (V x.j 5) (t + 4))) (st := s3) (st1 := bindReg s5 (varReg (V x.j 5) (t + 4)) (.bits .i64 (z + g x.j : BitVec 64))) (z := z + g x.j)
        hl (fun y hy => L6.regs y (hr y (List.mem_cons_of_mem _ hy))) (L6.globals.trans hg) (.inr ⟨x.j, _, Nat.lt_succ_self _, rfl⟩) u6.new h5
        (by rw [hp]; exact t5.append (Steps.one fun rc => step_sum rc ((L5.sum o ho).trans hz) ((u5.same _).trans u4.new)))
        (fun l hl => by
          have hn : New x.j l := by
            rcases hl with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
            · exact .inl ⟨q, by omega, h2⟩
            · exact .inr ⟨q, by omega, h2⟩
          rw [hF l hn]
          have n1 : blkLabel (2 * x.j + 2) ≠ l := by
            rcases hl with ⟨q, h1, rfl⟩ | ⟨q, h1, rfl⟩
            · intro h; have := blkLabel_inj h; omega
            · exact blkLabel_ne_jpLabel _ _
          have n2 : blkLabel (2 * x.j + 2 + 1) ≠ l := by
            rcases hl with ⟨q, h1, rfl⟩ | ⟨q, h1, rfl⟩
            · intro h; have := blkLabel_inj h; omega
            · exact blkLabel_ne_jpLabel _ _
          have n3 : jpLabel x.j ≠ l := by
            rcases hl with ⟨q, h1, rfl⟩ | ⟨q, h1, rfl⟩
            · exact fun h => blkLabel_ne_jpLabel _ _ h.symm
            · intro h; have := jpLabel_inj h; omega
          simp only [stage, List.tail_cons, hitB, missB, List.find?_cons, beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2]
          cases N <;> simp only [stage, testB, List.tail_cons, List.find?_cons, beq_eq_false_iff_ne.mpr n3])
      refine ⟨b, m', ?_, e3, e4, ?_⟩
      · rw [hF _ (.inr ⟨x.j, Nat.le_refl _, rfl⟩)]
        have n1 := beq_eq_false_iff_ne.mpr (blkLabel_ne_jpLabel (2 * x.j + 2) x.j)
        have n2 := beq_eq_false_iff_ne.mpr (blkLabel_ne_jpLabel (2 * x.j + 2 + 1) x.j)
        simp only [stage, List.tail_cons, e1, hitB, missB, List.find?_cons, n1, n2, e2, beq_self_eq_true]
      · unfold sumFrom at e5 ⊢; rw [List.range'_succ, List.foldl_cons]; exact e5
    have rx := hr x (List.mem_cons_self ..)
    have u2 : Upd st1 (bindReg st1 (tmpReg t) (.bits .i1 (bit x.s))) _ _ := upd_plain
    have L2 : Aft x.j st1 _ := (u2.later far_tmp).trans (frame_prev (p := some lbl)).later
    have S2 := hS.append (Steps.one fun rc => step_test rc (d := tmpReg t) rx.s)
    have fh : findBlock fn (blkLabel (2 * x.j + 2)) = some (hitB (joinName f) x.j t) := by
      rw [hF _ (.inl ⟨_, Nat.le_refl _, rfl⟩)]
      simp only [stage, List.tail_cons, hitB, List.find?_cons, beq_self_eq_true]
    have fm : findBlock fn (blkLabel (2 * x.j + 2 + 1)) = some (missB (workerName f) x.j t) := by
      rw [hF _ (.inl ⟨_, by omega, rfl⟩)]
      have n1 : (blkLabel (2 * x.j + 2) == blkLabel (2 * x.j + 2 + 1)) = false :=
        beq_eq_false_iff_ne.mpr fun h => by have := blkLabel_inj h; omega
      simp only [stage, List.tail_cons, hitB, missB, List.find?_cons, n1, beq_self_eq_true]
    by_cases hs : x.s = 0
    · obtain ⟨s3, t3, L3, v3, h3⟩ := run_join P (k := x.j) (d := varReg (V x.j 6) (t + 1)) (d' := varReg (V x.j 7) (t + 2))
        (st := { bindReg st1 (tmpReg t) (.bits .i1 (bit x.s)) with prevBlock := some lbl }) h (L2.regs x rx) hs (L2.globals.trans hg)
        far_var.2.1 far_var.2.2.1
      obtain ⟨b, m', e1, e2, e3, e4⟩ := land { s3 with prevBlock := some (blkLabel (2 * x.j + 2)) } ((L2.trans L3).trans frame_prev.later) (by
        simp only [evalPhis, phiOf, List.map_cons, List.map_nil, resolvePhi, List.find?_cons, beq_self_eq_true]
        rw [← v3]; rfl) h3
      refine ⟨_, _, m', rfl, rfl, e2, e3, ?_⟩
      refine Ends.condBr (x := 1#1) S2 ?_ rfl fh (Ends.br t3 rfl e1 e4)
      exact u2.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_left hs))
    · obtain ⟨s3, t3, L3, v3, h3⟩ := run_miss P (k := x.j) (d := varReg (V x.j 8) (t + 3))
        (st := { bindReg st1 (tmpReg t) (.bits .i1 (bit x.s)) with prevBlock := some lbl }) h (L2.regs x rx) hs (L2.globals.trans hg)
        far_var.2.2.2
      have n1 : (blkLabel (2 * x.j + 2) == blkLabel (2 * x.j + 2 + 1)) = false :=
        beq_eq_false_iff_ne.mpr fun h => by have := blkLabel_inj h; omega
      obtain ⟨b, m', e1, e2, e3, e4⟩ := land { s3 with prevBlock := some (blkLabel (2 * x.j + 2 + 1)) } ((L2.trans L3).trans frame_prev.later) (by
        simp only [evalPhis, phiOf, List.map_cons, List.map_nil, resolvePhi, List.find?_cons, n1, beq_self_eq_true]
        rw [← v3]; rfl) h3
      refine ⟨_, _, m', rfl, rfl, e2, e3, ?_⟩
      refine Ends.condBr (x := 0#1) S2 ?_ rfl fm (Ends.br t3 rfl e1 e4)
      exact u2.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_right hs))

end ThreadRules.LL
