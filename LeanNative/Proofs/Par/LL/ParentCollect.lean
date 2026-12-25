import LeanNative.Proofs.Par.LL.ParentStart
import LeanNative.Proofs.Par.LL.LoopRun

/-!
# The parent collects its chunks

`collect_run`: a chunk whose thread was started is joined, any other is computed by a direct call of
the worker. The values are joined in the order of the chunks, and all blocks of the parent are freed.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering

variable {ll : LLVMModule} {f : String} {O : Oracle} {gl : List (GlobalSym × BitVec 64)} {e : BitVec 64}
  {R : Runtime O} {T : Threads O R.Room rtNames ll gl (startName f) e} {I : Inp} {g : Nat → BitVec 64} {μ : ByteMem} {b nj : Nat}

/-! ## Registers -/

/-- A register that is written by chunk `k`, whose first free number is `t`. -/
def Far (t k : Nat) (d : RegName) : Prop := ∀ r, RegBelowJ t k r → r ≠ d

theorem far_var {t k x s : Nat} (h : t ≤ s) : Far t k (varReg x s) := fun _ hr => old_ne hr h
theorem far_tmp {t k : Nat} : Far t k (tmpReg t) := fun _ hr e => tmpReg_freshJ hr e.symm
theorem far_phi {t k p : Nat} : Far t k (jpPhiReg k p) := fun _ hr e => jpPhiReg_freshJ hr p e.symm

theorem Upd.later {t k : Nat} {st st' : ExecState} {d : RegName} {v : LLVMVal} (h : Upd st st' d v) (hd : Far t k d) : Aft t k st st' :=
  ⟨h.globals, fun r hr => h.other r (hd r hr)⟩

theorem Frame.later {t k : Nat} {st st' : ExecState} (h : Frame st st') : Aft t k st st' := ⟨h.globals, fun _ _ => h.same _⟩

theorem Keep.later {t k : Nat} {st st' : ExecState} (h : Keep t k st st') : Aft t k st st' :=
  ⟨h.globals, fun r hr => congrArg (·.getD .poison) (h.regs r hr)⟩

theorem Regs.later {t k : Nat} {st st' : ExecState} {x : Ch} (hr : Regs b st x) (h : Aft t k st st') (hx : b + 3 * x.j + 2 < t) : Regs b st' x :=
  ⟨(h.regs _ (.inl (.inl ⟨_, _, by omega, rfl⟩))).trans hr.c, (h.regs _ (.inl (.inl ⟨_, _, by omega, rfl⟩))).trans hr.a,
    (h.regs _ (.inl (.inl ⟨_, _, hx, rfl⟩))).trans hr.s⟩

theorem frame_prev {st : ExecState} {p : Option BlockLabel} : Frame st { st with prevBlock := p } := by
  refine ⟨rfl, fun o => ?_⟩
  induction o with
  | aggCons a b h1 h2 => simp only [evalOperand, h1, h2]
  | _ => rfl

/-! ## Memory steps -/

theorem run_dec (P : Par ll f gl e I g μ) {st : ExecState} {l1 l2 : List AllocBlock} {k : AllocBlock} {cs cs' lv : List Ch} {r : Nat}
    {d : RegName} (h : Hp R T I g μ st.mem (l1 ++ k :: l2) cs lv r) (ho : R.Own st.mem k)
    (hc : ∀ x ∈ cs', x ∈ cs) (hl : ∀ x ∈ lv, x ∈ cs') (hs : ∀ k' ∈ blks cs' ++ μ.allocs, k' ∈ l1 ++ l2)
    (h1 : evalOperand st (.reg d) = .ptr (BitVec.ofNat 64 k.base)) :
    ∃ st', Steps ll O st [decI d] st' ∧ Frame st st' ∧ Hp R T I g μ st'.mem (l1 ++ l2) cs' lv r ∧
      Keeps (fun k' => k'.base ≠ k.base) st.mem st'.mem := by
  have hk : k ∈ st.mem.allocs := by rw [h.allocs]; simp
  obtain ⟨m', h3, h4, h5, h6⟩ := R.dec h.wf hk ho h.room
  have hf : st.mem.allocs.filter (fun k' => k'.base != k.base) = l1 ++ l2 := by
    rw [h.allocs]; exact filter_base (h.allocs ▸ h.wf.disj) (h.allocs ▸ h.wf.sane)
  obtain ⟨c1, c2, c3⟩ := rt_call P (s := "lean_native_rt_dec") (by decide)
  refine ⟨{ st with mem := m' }, Steps.call (vs := [.ptr (BitVec.ofNat 64 k.base)]) (by rw [← h1]; rfl) (Calls.void c1 (c2 _) c3 h3),
    ⟨rfl, evalOperand_mem⟩, ?_, h5⟩
  refine h.next (m' := m') (by decide) h3 ⟨?_, ?_⟩ (h4.trans hf) hc hl (fun k' hk' => ⟨hs k' hk', ?_⟩) h6
  · rw [h4]; exact fun x hx => h.wf.sane x (List.mem_filter.mp hx).1
  · rw [h4]; exact h.wf.disj.sublist List.filter_sublist
  · have := hs k' hk'
    rw [← hf, List.mem_filter, bne_iff_ne] at this
    exact h5 k' this.1 this.2

theorem Hp.heads {m : ByteMem} {x : Ch} {r lv : List Ch} {q : Nat} (h : Hp R T I g μ m (blks (x :: r) ++ μ.allocs) (x :: r) lv q) :
    Disj x.a x.c ∧ ∀ k ∈ blks r ++ μ.allocs, Disj x.a k ∧ Disj x.c k := by
  have hp := h.wf.disj
  rw [h.allocs] at hp
  simp only [blks, List.append_assoc, List.cons_append, List.nil_append] at hp
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨-, ⟨p1, p2, -⟩, p3⟩ := hp
  refine ⟨p1 _ (List.mem_cons_self ..), fun k hk => ?_⟩
  rcases List.mem_append.mp hk with hk | hk
  · exact ⟨(p3 k hk _ (List.mem_cons_self ..)).symm, (p3 k hk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm⟩
  · exact ⟨p1 k (List.mem_cons_of_mem _ hk), p2 k hk⟩

/-- Free the cell and the argument object of the first chunk. -/
theorem run_free (P : Par ll f gl e I g μ) {st : ExecState} {x : Ch} {r : List Ch} {q : Nat}
    (h : Hp R T I g μ st.mem (blks (x :: r) ++ μ.allocs) (x :: r) r q) (hr : Regs b st x) :
    ∃ st', Steps ll O st [decI (cR b x.j), decI (aR b x.j)] st' ∧ Frame st st' ∧ Hp R T I g μ st'.mem (blks r ++ μ.allocs) r r q := by
  obtain ⟨p1, -⟩ := h.heads
  have gx := h.good x (List.mem_cons_self ..)
  have hsub : ∀ k ∈ blks r ++ μ.allocs, k ∈ (blks r ++ [x.a]) ++ μ.allocs := fun k hk => by
    simp only [List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · exact .inl (.inl hk)
    · exact .inr hk
  have h' : Hp R T I g μ st.mem ((blks r ++ [x.a]) ++ x.c :: μ.allocs) (x :: r) r q := by
    have e : blks (x :: r) ++ μ.allocs = (blks r ++ [x.a]) ++ x.c :: μ.allocs := by simp [blks]
    rw [e] at h; exact h
  obtain ⟨s1, t1, u1, h1, k1⟩ := run_dec P (cs' := r) h' gx.cown (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx) hsub hr.c
  rw [show (blks r ++ [x.a]) ++ μ.allocs = blks r ++ x.a :: μ.allocs by simp] at h1
  have am : x.a ∈ s1.mem.allocs := by rw [h1.allocs]; simp
  have hne : x.a.base ≠ x.c.base := by
    have := (h.wf.sane _ gx.args.mem).1
    have := (h.wf.sane _ gx.cell.mem).1
    unfold Disj at p1; omega
  have oa : R.Own s1.mem x.a := R.own_keep gx.aown gx.args.mem am fun b b1 b2 =>
    k1 x.a gx.args.mem hne b ⟨b1, by have := gx.args.size; have : I.size = 32 + 8 * I.xs.length := rfl; omega⟩
  obtain ⟨s2, t2, u2, h2, -⟩ := run_dec P (cs' := r) h1 oa (fun _ hx => hx) (fun _ hx => hx) (fun _ hk => hk) ((u1.same _).trans hr.a)
  exact ⟨s2, t1.append t2, ⟨u2.globals.trans u1.globals, fun o => (u2.same o).trans (u1.same o)⟩, h2⟩

/-- Join the first chunk and read its value from the cell. -/
theorem run_join (P : Par ll f gl e I g μ) {st : ExecState} {x : Ch} {r : List Ch} {q t : Nat} {d d' : RegName}
    (h : Hp R T I g μ st.mem (blks (x :: r) ++ μ.allocs) (x :: r) (x :: r) q) (hr : Regs b st x) (hs : x.s = 0) (hg : st.globals = gl)
    (hx : b + 3 * x.j + 2 < t) (hd : Far t nj d) (hd' : Far t nj d') :
    ∃ st', Steps ll O st [.call (some d) (.int .i32) (joinName f) [(.ptr 0, .reg (cR b x.j))], getAt d' (cR b x.j) 8] st' ∧ Aft t nj st st' ∧
      evalOperand st' (.reg d') = .bits .i64 (g x.j) ∧ Hp R T I g μ st'.mem (blks (x :: r) ++ μ.allocs) (x :: r) r q := by
  obtain ⟨p1, p2⟩ := h.heads
  have gx := h.good x (List.mem_cons_self ..)
  have hcs := gx.cell.size
  have hj : jobs I g (x :: r) = (x.id, job I g x) :: jobs I g r := by
    have : (x.s == 0) = true := beq_iff_eq.mpr hs
    simp only [jobs, List.filter_cons, this]; rfl
  have wc : ∀ {b}, Word8 (x.c.base + 16) b → In b x.c := fun hb => by unfold Word8 at hb; exact ⟨by omega, by omega⟩
  have hL := h.live
  rw [hj] at hL
  obtain ⟨m', h1, h2, -, h3, h4, h5⟩ := join_ok T P.join P.wait h.wf gx.cell (gx.tid hs) hL (by
    intro b hb y hy ht
    rw [← hj] at hy
    obtain ⟨z, hz, rfl⟩ := mem_jobs hy
    have hin := touch h.rng (h.good z hz).args.size ht
    rcases hin with hin | ⟨k, h3, h4, -⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact p1.not_in hin (wc hb)
      · exact (p2 z.a (List.mem_append.mpr (.inl (mem_blks hz).1))).2.not_in (wc hb) hin
    · exact (p2 k (List.mem_append.mpr (.inr h3))).2.not_in (wc hb) h4)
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
  have hn : Hp R T I g μ m' (blks (x :: r) ++ μ.allocs) (x :: r) r q := by
    refine ⟨hm', h4.1.trans h.allocs, h.sub, fun k hk b hb => (all k (List.mem_append.mpr (.inr hk)) b hb).trans (h.old k hk b hb), fun y hy => ?_,
      fun y hy => List.mem_cons_of_mem _ hy, h2, h1 _ h.room, h.rng⟩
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
  have r1 := hr.later (u1.later hd) hx
  have hget := R.get (n := 8#32) hm' (h4.1 ▸ gx.cell.mem) (hn.good x (List.mem_cons_self ..)).cown (by decide) (by
    show 8 + 8 + 8 ≤ _; omega)
  have h3 : word m' (x.c.base + (8 + (8#32).toNat)) = .bits .i64 (g x.j) := h3
  rw [h3] at hget
  have u2 : Upd (bindReg { st with mem := m' } d (.bits .i32 0#32)) (bindReg { (bindReg { st with mem := m' } d (.bits .i32 0#32)) with mem := m' } d' (.bits .i64 (g x.j))) d' _ := upd_bind
  refine ⟨_, Steps.append (a := [_]) (Steps.call (vs := [.ptr (BitVec.ofNat 64 x.c.base)]) (by rw [← hr.c]; rfl) (h5 st (some d) rfl hg))
    (Steps.call (vs := [.ptr (BitVec.ofNat 64 x.c.base), .bits .i32 8#32]) (by rw [← r1.c]; rfl) (Calls.ext c1 (c2 _) c3 hget)),
    (u1.later hd).trans (u2.later hd'), u2.new, hn⟩

/-- The direct call of the worker, when no thread runs for the chunk. -/
theorem run_miss (P : Par ll f gl e I g μ) {st : ExecState} {x : Ch} {r : List Ch} {q t : Nat} {d : RegName}
    (h : Hp R T I g μ st.mem (blks (x :: r) ++ μ.allocs) (x :: r) (x :: r) q) (hr : Regs b st x) (hs : x.s ≠ 0) (hg : st.globals = gl)
    (hd : Far t nj d) :
    ∃ st', Steps ll O st [.call (some d) (.int .i64) (workerName f) [(.ptr 0, .reg (aR b x.j))]] st' ∧ Aft t nj st st' ∧
      evalOperand st' (.reg d) = .bits .i64 (g x.j) ∧ Hp R T I g μ st'.mem (blks (x :: r) ++ μ.allocs) (x :: r) r q := by
  have gx := (h.good x (List.mem_cons_self ..)).args
  have u : Upd st (bindReg { st with mem := st.mem } d (.bits .i64 (g x.j))) d _ := upd_bind
  refine ⟨_, Steps.call (vs := [.ptr (BitVec.ofNat 64 x.a.base)]) (by rw [← hr.a]; rfl)
    (P.worker O h.wf gx.mem gx.mod gx.size gx.w0 gx.w1 gx.w2 gx.wx h.inp gx.lt st (some d) rfl hg), u.later hd, u.new, ?_⟩
  have hj : jobs I g (x :: r) = jobs I g r := by
    have : (x.s == 0) = false := beq_eq_false_iff_ne.mpr hs
    simp only [jobs, List.filter_cons, this]; rfl
  exact ⟨h.wf, h.allocs, h.sub, h.old, h.good, fun y hy => List.mem_cons_of_mem _ hy, hj ▸ h.live, h.room, h.rng⟩

/-! ## Single instructions -/

/-- The outcome of the test of a status. -/
def bit (s : BitVec 32) : BitVec 1 := if s = 0 then 1#1 else 0#1

/-- `s` joined with the values of the chunks `k, .., k + N - 1`. -/
def joinFrom (p : Plan) (W : Nat) (n w : UInt64) (g : Nat → BitVec 64) (k N : Nat) (s : UInt64) : UInt64 :=
  (List.range' k N).foldl (fun s j => joinWord p W n w j (.ofBitVec (g j)) s) s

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

theorem upd_plain {st : ExecState} {d : RegName} {v : LLVMVal} : Upd st (bindReg st d v) d v := upd_bind (m := st.mem)

/-! ## All chunks -/

/-- The labels of the blocks from chunk `k` on. -/
def New (k : Nat) (l : BlockLabel) : Prop := (∃ q, 2 * k + 2 ≤ q ∧ l = blkLabel q) ∨ ∃ q, k ≤ q ∧ l = jpLabel q

theorem collect_run (P : Par ll f gl e I g μ) {fn : LLVMFn} {p : Plan} {W : Nat} {n w : UInt64} {nO wO : Operand} {E : Last}
    (en : I.n = n.toBitVec) (ew : I.w = w.toBitVec) (onO : OpOldJ b 0 nO) (owO : OpOldJ b 0 wO) : ∀ (Ls : List Link) (k t : Nat)
    {lbl : BlockLabel} {phis : List PhiNode} {acc : List LLVMInstr}
    {o : Operand} {st st1 : ExecState} {z : UInt64} {l : List Ch}, l.map (·.j) = List.range' k Ls.length → b + 3 * (k + Ls.length) ≤ t → (∀ x ∈ l, Regs b st1 x) →
    st1.globals = gl → evalOperand st1 nO = .bits .i64 I.n → evalOperand st1 wO = .bits .i64 I.w →
    Links p W nO wO E Ls k t o → OpOldJ t k o → evalOperand st1 o = .bits .i64 z.toBitVec → Hp R T I g μ st1.mem (blks l ++ μ.allocs) l l 0 →
    Steps ll O (commitPhis st (evalPhis st st.prevBlock phis)) acc st1 →
    (∀ l, New k l → findBlock fn l = (stage b (joinName f) (workerName f) phiOf (retT p) E (Ls.map Link.low) k t lbl phis acc o).tail.find? (·.label == l)) →
    ∃ B rest m', stage b (joinName f) (workerName f) phiOf (retT p) E (Ls.map Link.low) k t lbl phis acc o = B :: rest ∧ B.label = lbl ∧ m'.allocs = μ.allocs ∧
      Keeps (fun _ => True) μ m' ∧ Ends ll O fn st B (.returned (some (outV p (joinFrom p W n w g k Ls.length z))) m') := by
  intro Ls
  induction Ls with
  | nil =>
    intro k t lbl phis acc o st st1 z l hl _ _ _ _ _ hL _ hz h hS _
    obtain rfl : l = [] := List.map_eq_nil_iff.mp hl
    obtain ⟨s2, e2, v2, m2⟩ := LastOk.run hL (RC ll O 0) st1 z hz
    have t2 : Steps ll O st1 E.ins s2 := Steps.of_all fun rc => (exec_rc (LastOk.calls hL) rc _ st1).trans e2
    refine ⟨_, _, st1.mem, rfl, rfl, h.allocs, fun k hk _ b hb => h.old k hk b hb, Ends.term (hS.append t2) ⟨0, fun _ _ _ _ => ?_⟩⟩
    show CalleeRes.returned (some (evalTypedOperand s2 _ E.o)) s2.mem = _
    rw [m2]; exact congrArg (fun v => CalleeRes.returned (some v) st1.mem) v2
  | cons L Ls ih =>
    intro k t lbl phis acc o st st1 z l hl hbt hr hg hn hw hL ho hz h hS hF
    obtain ⟨hL, hLs⟩ := hL
    rw [List.length_cons] at hl hbt
    obtain ⟨x, r, rfl, hx, hl⟩ : ∃ x r, l = x :: r ∧ x.j = k ∧ r.map (·.j) = List.range' (k + 1) Ls.length := by
      cases l with
      | nil => simp at hl
      | cons x r =>
        rw [List.map_cons, List.range'_succ, List.cons.injEq] at hl
        exact ⟨x, r, rfl, hl.1, hl.2⟩
    subst hx
    have hxt : b + 3 * x.j + 2 < t := by omega
    have hLt := hL.le
    -- from the join point of the chunk on
    have land : ∀ s3 : ExecState, Aft t x.j st1 s3 → evalPhis s3 s3.prevBlock (phiOf x.j t) = [(jpPhiReg x.j (V x.j 4), .bits .i64 (g x.j))] →
        Hp R T I g μ s3.mem (blks (x :: r) ++ μ.allocs) (x :: r) r 0 →
        ∃ B m', findBlock fn (jpLabel x.j) = some B ∧ m'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ m' ∧
          Ends ll O fn s3 B (.returned (some (outV p (joinFrom p W n w g x.j (Ls.length + 1) z))) m') := by
      intro s3 L3 hp h3
      have u4 : Upd s3 (bindReg s3 (jpPhiReg x.j (V x.j 4)) (.bits .i64 (g x.j))) _ _ := upd_plain
      have L4 := L3.trans (u4.later far_phi)
      obtain ⟨s5, t5, u5, h5⟩ := run_free P (st := bindReg s3 (jpPhiReg x.j (V x.j 4)) (.bits .i64 (g x.j))) h3
        ((hr x (List.mem_cons_self ..)).later L4 hxt)
      have L5 := L4.trans u5.later
      have A5 : Aft b 0 st1 s5 := L5.mono (by omega) (Nat.zero_le _)
      obtain ⟨s6, e6, v6, k6⟩ := hL.run (RC ll O 0) s5 n w z (.ofBitVec (g x.j)) (((A5.op onO).trans hn).trans (congrArg _ en))
        (((A5.op owO).trans hw).trans (congrArg _ ew)) ((L5.op ho).trans hz) ((u5.same _).trans u4.new)
      have t6 : Steps ll O s5 (low L.ins) s6 := Steps.of_all fun rc => (exec_rc hL.calls rc _ s5).trans e6
      have L6 := L5.trans (k6.later.mono (by omega) (Nat.le_succ _))
      have A6 : Aft b 0 st1 s6 := L6.mono (by omega) (Nat.zero_le _)
      obtain ⟨B, rest, m', e1, e2, e3, e4, e5⟩ := ih (x.j + 1) L.t (lbl := jpLabel x.j) (phis := phiOf x.j t) (acc := freeI b x.j ++ low L.ins)
        (o := L.o) (st := s3) (st1 := s6) (z := joinWord p W n w x.j (.ofBitVec (g x.j)) z)
        hl (by omega) (fun y hy => (hr y (List.mem_cons_of_mem _ hy)).later L6 (by
          have := hl ▸ List.mem_map_of_mem (f := fun x : Ch => x.j) hy
          rw [List.mem_range'_1] at this; omega)) (L6.globals.trans hg) ((A6.op onO).trans hn) ((A6.op owO).trans hw) hLs hL.old v6 (k6.mem ▸ h5)
        (by rw [hp]; exact t5.append t6)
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
          simp only [List.map_cons, stage, List.tail_cons, hitB, missB, List.find?_cons, beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2]
          cases Ls <;> (simp only [List.map_cons, List.map_nil, stage, testB, List.tail_cons, List.find?_cons, beq_eq_false_iff_ne.mpr n3]; try rfl))
      refine ⟨B, m', ?_, e3, e4, ?_⟩
      · rw [hF _ (.inr ⟨x.j, Nat.le_refl _, rfl⟩)]
        have n1 := beq_eq_false_iff_ne.mpr (blkLabel_ne_jpLabel (2 * x.j + 2) x.j)
        have n2 := beq_eq_false_iff_ne.mpr (blkLabel_ne_jpLabel (2 * x.j + 2 + 1) x.j)
        simp only [List.map_cons, stage, List.tail_cons, show (Link.low L).ins = low L.ins from rfl, show (Link.low L).t = L.t from rfl,
          show (Link.low L).o = L.o from rfl, e1, hitB, missB, List.find?_cons, n1, n2, e2, beq_self_eq_true]
      · unfold joinFrom at e5 ⊢; rw [List.range'_succ, List.foldl_cons]; exact e5
    have rx := hr x (List.mem_cons_self ..)
    have u2 : Upd st1 (bindReg st1 (tmpReg t) (.bits .i1 (bit x.s))) _ _ := upd_plain
    have L2 : Aft t x.j st1 _ := (u2.later far_tmp).trans (frame_prev (p := some lbl)).later
    have S2 := hS.append (Steps.one fun rc => step_test rc (d := tmpReg t) rx.s)
    have fh : findBlock fn (blkLabel (2 * x.j + 2)) = some (hitB b (joinName f) x.j t) := by
      rw [hF _ (.inl ⟨_, Nat.le_refl _, rfl⟩)]
      simp only [List.map_cons, stage, List.tail_cons, hitB, List.find?_cons, beq_self_eq_true]
    have fm : findBlock fn (blkLabel (2 * x.j + 2 + 1)) = some (missB b (workerName f) x.j t) := by
      rw [hF _ (.inl ⟨_, by omega, rfl⟩)]
      have n1 : (blkLabel (2 * x.j + 2) == blkLabel (2 * x.j + 2 + 1)) = false :=
        beq_eq_false_iff_ne.mpr fun h => by have := blkLabel_inj h; omega
      simp only [List.map_cons, stage, List.tail_cons, hitB, missB, List.find?_cons, n1, beq_self_eq_true]
    by_cases hs : x.s = 0
    · obtain ⟨s3, t3, L3, v3, h3⟩ := run_join P (nj := x.j) (t := t) (d := varReg (V x.j 6) (t + 1)) (d' := varReg (V x.j 7) (t + 2))
        (st := { bindReg st1 (tmpReg t) (.bits .i1 (bit x.s)) with prevBlock := some lbl }) h (rx.later L2 hxt) hs (L2.globals.trans hg)
        hxt (far_var (by omega)) (far_var (by omega))
      obtain ⟨B, m', e1, e2, e3, e4⟩ := land { s3 with prevBlock := some (blkLabel (2 * x.j + 2)) } ((L2.trans L3).trans frame_prev.later) (by
        simp only [evalPhis, phiOf, List.map_cons, List.map_nil, resolvePhi, List.find?_cons, beq_self_eq_true]
        rw [← v3]; rfl) h3
      refine ⟨_, _, m', rfl, rfl, e2, e3, ?_⟩
      refine Ends.condBr (x := 1#1) S2 ?_ rfl fh (Ends.br t3 rfl e1 e4)
      exact u2.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_left hs))
    · obtain ⟨s3, t3, L3, v3, h3⟩ := run_miss P (nj := x.j) (t := t) (d := varReg (V x.j 8) (t + 3))
        (st := { bindReg st1 (tmpReg t) (.bits .i1 (bit x.s)) with prevBlock := some lbl }) h (rx.later L2 hxt) hs (L2.globals.trans hg)
        (far_var (by omega))
      have n1 : (blkLabel (2 * x.j + 2) == blkLabel (2 * x.j + 2 + 1)) = false :=
        beq_eq_false_iff_ne.mpr fun h => by have := blkLabel_inj h; omega
      obtain ⟨B, m', e1, e2, e3, e4⟩ := land { s3 with prevBlock := some (blkLabel (2 * x.j + 2 + 1)) } ((L2.trans L3).trans frame_prev.later) (by
        simp only [evalPhis, phiOf, List.map_cons, List.map_nil, resolvePhi, List.find?_cons, n1, beq_self_eq_true]
        rw [← v3]; rfl) h3
      refine ⟨_, _, m', rfl, rfl, e2, e3, ?_⟩
      refine Ends.condBr (x := 0#1) S2 ?_ rfl fm (Ends.br t3 rfl e1 e4)
      exact u2.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_right hs))

end ThreadRules.LL
