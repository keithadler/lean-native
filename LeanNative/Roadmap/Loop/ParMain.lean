import LeanNative.Roadmap.Loop.ParParent

/-!
# Correctness of the parallel code

`Par.runs`: a call of the parent returns the pointer to the caller's buffer, has filled it with
`Par.parDenote`, and has changed nothing else, whichever threads were refused.
`ParCorrect.lean` has the same with the meaning of the sequential kernel `P.seq`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName)

/-- The end of the parent: its own block goes back, the result stays in the caller's buffer. -/
theorem free_fills {A : Allocator} {m0 m : ByteMem} {kc : AllocBlock} {p z : BitVec 64} {b : ByteArray}
    (hm : WF m) (e : m.allocs = kc :: m0.allocs) (hh : A.Heap kc) (hr : A.Room 0 m)
    (hs : ∀ k ∈ m0.allocs, ∀ a, In a k → ¬ (p.toNat ≤ a ∧ a < p.toNat + z.toNat) →
      m.readByte a = m0.readByte a)
    (hb : b.size = z.toNat) (hH : Holds m p.toNat b)
    (hl : z.toNat ≠ 0 → ∃ k ∈ m0.allocs, k.base ≤ p.toNat ∧ p.toNat + z.toNat ≤ k.base + k.size) :
    ∃ m', A.oracle "free" [.ptr (BitVec.ofNat 64 kc.base)] m = some ⟨none, m'⟩ ∧
      Fills m0 (.buf b) p z m' ∧ A.Room 0 m' := by
  have hkc : kc ∈ m.allocs := e ▸ List.mem_cons_self ..
  obtain ⟨m', h1, h2, h3, h5⟩ := A.free m kc 0 hm hkc hh hr
  have hap := hm.apart
  rw [e, List.pairwise_cons] at hap
  have hold : ∀ k ∈ m0.allocs, k ∈ m.allocs := fun k hk => e ▸ List.mem_cons_of_mem _ hk
  have hne : ∀ k ∈ m0.allocs, k.base ≠ kc.base := fun k hk =>
    (hap.1 k hk).ne (hm.sane kc hkc) (hm.sane k (hold k hk))
  refine ⟨m', h1, ⟨?_, fun k hk a ha hn => (h3 k (hold k hk) (hne k hk) a ha).trans (hs k hk a ha hn),
    b, rfl, hb, fun i hi => ?_⟩, h5⟩
  · rw [h2, e, List.filter_cons_of_neg (by simp), List.filter_eq_self]
    exact fun k hk => decide_eq_true (hne k hk)
  · obtain ⟨k, hk, g1, g2⟩ := hl (by omega)
    exact (h3 k (hold k hk) (hne k hk) _ ⟨by omega, by omega⟩).trans (hH i hi)

/-- `Calls.fn` with one bound on the fuel for all destinations. -/
theorem call_all {M : LLVMModule} {O : Oracle} {fn : LLVMFn} {st s : ExecState} {ty : LLVMType}
    {args : List LLVMVal} {entry : LLVMBlock} {rest : List LLVMBlock} {v : LLVMVal} {m : ByteMem}
    (hn : reserved.contains fn.name = false)
    (hf : M.fns.find? (fun f => f.name == fn.name) = some fn) (hc : fn.cc = .ccc)
    (hb : fn.blocks = entry :: rest)
    (ha : bindArgs { mem := st.mem, globals := st.globals } fn.params args = some s)
    (h : Ends M O fn s entry (.returned (some v) m)) :
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ty fn.name args O =
      .inr (bindReg { st with mem := m } dst v) := by
  obtain ⟨F, h⟩ := h
  refine ⟨F + 1, fun f hf' dst => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨n1, n2⟩ := intrinsic_none hn args
  have h6 := h g (g + 1) (by omega) (by omega)
  have hcc : (fn.cc != CallingConv.ccc) = false := by rw [hc]; rfl
  simp only [runCallWith, n1, n2, hf, Bool.false_eq_true, ite_false, hcc, hb, ha]
  rw [h6]

namespace Par

variable {P : Par} {W : Nat} {xs : List Arg}

theorem part_size (hI : P.indep = true) (hx : P.shaped xs = true)
    (ht : P.total (P.rounds xs) < 2 ^ 63) (hW : 0 < W) {k : Nat} (hk : k < W) :
    (P.part xs W k).size = P.off (P.rounds xs) W (k + 1) - P.off (P.rounds xs) W k ∧
    BitVec.ofNat 64 (P.off (P.rounds xs) W (k + 1) - P.off (P.rounds xs) W k) =
      P.chunk.outSize (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) := by
  have hn : P.rounds xs < 2 ^ 64 := BitVec.isLt (P.count.eval (P.vars0 xs))
  have hc := cut_succ (P.rounds xs) W k
  have hc' : cut (P.rounds xs) W (k + 1) ≤ P.rounds xs := cut_le (by omega) hW
  cases hK : P.kind with
  | slices s =>
    simp only [total, hK] at ht
    have o0 : ∀ j, P.off (P.rounds xs) W j = cut (P.rounds xs) W j * s := fun j => by simp only [off, hK]
    rw [o0, o0, ← Nat.sub_mul]
    have w := chunk_window hK hI hx ht hc hc'
    refine ⟨by unfold part; rw [w.res]; exact w.size, ?_⟩
    simp only [K.outSize, chunk, hK]
    rw [chunk_vars hx]
    show _ = BinOp.eval .mul (BinOp.eval .sub (Env.get _ (.i64, P.hi)) (Env.get _ (.i64, P.lo)))
      (BitVec.ofNat 64 s)
    rw [chunk_lo, chunk_hi]
    show _ = (BitVec.ofNat 64 _ - BitVec.ofNat 64 _) * BitVec.ofNat 64 s
    rw [ofNat_sub hc (by omega), ← BitVec.ofNat_mul]
  | reduce u o j =>
    have o1 : P.off (P.rounds xs) W (k + 1) - P.off (P.rounds xs) W k = 8 * P.width := by
      simp only [off, hK, Nat.succ_mul]; omega
    rw [o1]
    obtain ⟨D, hR⟩ := indep_reduce hK hI
    refine ⟨?_, ?_⟩
    · unfold part
      rw [(chunk_fold hK hI hx hc hc').res]
      show (enc _).size = _
      rw [size_enc, length_foldW hR.lunit hR.ljoin]
    · simp only [K.outSize, chunk, hK]; rfl

theorem combine_out {u : List (BitVec 64)} {o j : List (Exp .i64)} (hK : P.kind = .reduce u o j) (ys : List Arg) :
    (P.combine W).outSize ys = BitVec.ofNat 64 (8 * P.width) := by
  simp only [K.outSize, combine, hK]; rfl

theorem ofNat_rounds {P : Par} {xs : List Arg} :
    P.count.eval (P.vars0 xs) = BitVec.ofNat 64 (P.rounds xs) := by
  apply BitVec.eq_of_toNat_eq
  exact (ofNat_toNat (BitVec.isLt (P.count.eval (P.vars0 xs)))).symm

/-- All that the parent needs of the module. -/
structure Linked (M : LLVMModule) (P : Par) (W : Nat) : Prop where
  hosts : Hosts M P W
  threaded : Threaded M P.name
  name : reserved.contains P.name = false
  indep : P.indep = true
  chunk : Quiet P.chunk
  combine : P.isReduce = true → Quiet (P.combine W)
  pos : 0 < W
  small : P.ctlSize W < 2 ^ 63

variable {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {A : Allocator} {e : BitVec 64}
  {vs : List LLVMVal} {p : BitVec 64} {m0 : ByteMem}

/-- The last step before `free`: a reduction folds the summaries into the caller's buffer. -/
theorem fold_ok (hL : Linked M P W) {n c b : Nat} {m : ByteMem} {st : ExecState} {ctl out : Operand}
    (h : Site P W n xs vs p c m0 m) (hx : P.shaped xs = true)
    (hal : st.mem.allocs = m.allocs) (hg : st.globals = gl)
    (he1 : evalOperand st ctl = .ptr (BitVec.ofNat 64 c))
    (ho2 : Op b out) (he2 : evalOperand st out = .ptr p)
    (hh : Holds st.mem (P.resAt W p.toNat c) (joinBytes ((List.range W).map (P.part xs W))))
    (hs : (joinBytes ((List.range W).map (P.part xs W))).size = P.off n W W) :
    ∃ st' B, Steps M A.oracle st (P.foldCode ctl out W b) st' ∧ Frame b st st' ∧
      st'.mem.allocs = st.mem.allocs ∧ st'.mem.nextAlloc = st.mem.nextAlloc ∧
      (∀ k ∈ m0.allocs, ∀ a, In a k → ¬ (p.toNat ≤ a ∧ a < p.toNat + P.total n) →
        st'.mem.readByte a = st.mem.readByte a) ∧
      P.parDenote W xs = .buf B ∧ B.size = P.total n ∧ Holds st'.mem p.toNat B := by
  unfold foldCode parDenote
  have hoff := h.off_lt (k := W) (Nat.le_refl _)
  have ht := h.total
  cases hK : P.kind with
  | slices s =>
    rcases off_all (P := P) n h.W0 with ⟨_, h2, h4⟩ | ⟨⟨_, _, _, h5⟩, _⟩
    · rw [h4] at hh
      exact ⟨st, _, .nil _, .refl _ _, rfl, rfl, fun _ _ _ _ _ => rfl, rfl, hs.trans h2, hh⟩
    · rw [hK] at h5; cases h5
  | reduce u o j =>
    rcases off_all (P := P) n h.W0 with ⟨⟨_, h5⟩, _⟩ | ⟨_, h2, h4⟩
    · rw [hK] at h5; cases h5
    rw [h4] at hh
    have hoW : P.off n W W = W * (8 * P.width) := by simp only [off, hK]
    have htW : P.total n = 8 * P.width := by simp only [total, hK]
    rw [htW] at ht ⊢
    rw [hoW] at hs h2 hoff
    obtain ⟨g1, g2⟩ := parts_words hK hL.indep hx h.W0
    rw [← h.n0] at g2
    have hin := (combine_fold hK hL.indep hoff g1 g2).2
    obtain ⟨D, hR⟩ := indep_reduce hK hL.indep
    have hpos : 0 < W * (8 * P.width) := Nat.mul_pos h.W0 (by have := hR.pos; omega)
    generalize joinBytes ((List.range W).map (P.part xs W)) = B at *
    have hwf : WF st.mem := h.wf.same hal
    obtain ⟨kc, k1, k2, k3, k4⟩ := h.head
    have hkc : kc ∈ m.allocs := k1 ▸ List.mem_cons_self ..
    have h64 := (h.wf.sane kc hkc).2.2
    have hsm := h.small
    have hred : P.isReduce = true := by simp only [isReduce, hK]
    have hq := hL.combine hred
    have ea : (BitVec.ofNat 64 (c + P.argsAt W W)).toNat = c + P.argsAt W W := ofNat_toNat (by omega)
    have hz : ((P.combine W).outSize [.bytes B]) = BitVec.ofNat 64 (8 * P.width) := combine_out hK _
    have hz' : (BitVec.ofNat 64 (8 * P.width)).toNat = 8 * P.width := ofNat_toNat (by omega)
    obtain ⟨m', f1, f2, f3⟩ := quiet_call (M := M) (p := p) (m := st.mem) (xs := [.bytes B])
      (vals := [.ptr (BitVec.ofNat 64 (c + P.argsAt W W)), .bits .i64 (BitVec.ofNat 64 B.size)]) hq
      (hL.hosts.fns (lower (P.combine W)) (by simp [parFns, hred])) gl hwf
      (by
        rw [combine_params]
        refine .bytes B _ ⟨by omega, fun _ => ⟨kc, hal ▸ hkc, by omega, by omega⟩, ?_⟩ .nil
        rw [ea]; exact hh)
      hin (by
        rw [hz]
        intro h0
        have hl := h.lent
        rw [htW] at hl
        obtain ⟨b', b1, b2, b3, b4, _⟩ := hl h0
        refine ⟨b', by rw [hal, k1]; exact List.mem_cons_of_mem _ b1, b2, b3, b4, fun q hq hin => ?_⟩
        simp only [inputPtrs] at hq
        split at hq
        · cases hq
        · obtain rfl := List.mem_singleton.mp hq
          rw [ea] at hin
          exact h.ctl_old (by omega) (by omega) b1 hin)
    rw [hz] at f1 f3
    obtain ⟨F1, F2, B', F3, F4, F5⟩ := f1
    rw [hz'] at F2 F4
    let s1 := bindReg st (rn b) (.ptr (BitVec.ofNat 64 (c + P.argsAt W W)))
    have q1 : Frame b st s1 := .bind _ _ (Nat.le_refl _)
    have hstep : ∀ rc, stepInstrBy rc st (gep b ctl (k64 (P.sumAt W 0))) = .inr s1 := fun rc =>
      gep_k64 rc st b he1 (show P.argsAt W W < 2 ^ 63 by omega) (by omega)
    refine ⟨back s1 (some (rn (b + 1))) ptrTy (some (.ptr p)) m', B', ?_, ?_, F1, f2, ?_, F3, F4, F5⟩
    · refine Steps.cons hstep (Steps.call ?_ (f3 A.oracle s1 (some (rn (b + 1))) rfl hg))
      have t1 : evalTypedOperand s1 ptrTy (reg b) = .ptr (BitVec.ofNat 64 (c + P.argsAt W W)) :=
        eval_reg_bind _ _ _
      have t2 : evalTypedOperand s1 ptrTy out = .ptr p :=
        (ho2.typedPtr s1).trans ((ho2.eval q1).trans he2)
      simp only [List.map_cons, List.map_nil, t1, t2, hs]
      rfl
    · exact q1.trans (.bind { s1 with mem := m' } _ (Nat.le_refl _)) (Nat.le_succ _)
    · intro k hk a ha hn
      exact F2 k (by rw [hal, k1]; exact List.mem_cons_of_mem _ hk) a ha hn

/-- **The parent's code**, from the state after the binding of its arguments. -/
theorem runs (hL : Linked M P W) (T : Threads A M gl (startName P.name) e)
    (he : gl.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF m0) (ha : ArgsRep m0 P.params xs vs)
    (hok : ∀ k, k < W → P.chunk.inBounds
      (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) = true)
    (ht : P.total (P.rounds xs) < 2 ^ 63) (hl : Lent m0 xs vs p (BitVec.ofNat 64 (P.total (P.rounds xs))))
    (hr : A.Room (W * T.cost + allocCost (P.ctlSize W)) m0) :
    ∃ s st', bindArgs { mem := m0, globals := gl } (P.parentFn W).params
        (vs ++ [.ptr p, .bits .i64 (BitVec.ofNat 64 (P.total (P.rounds xs)))]) = some s ∧
      Steps M A.oracle s (P.parentCode W) st' ∧
      Fills m0 (P.parDenote W xs) p (BitVec.ofNat 64 (P.total (P.rounds xs))) st'.mem ∧
      A.Room 0 st'.mem ∧
      evalOperand st' (reg (2 * P.params.length)) = .ptr p := by
  -- arguments
  obtain ⟨sa, a1, a2, a3, a4, a5, a6, _⟩ := bind_ok ha (j := 0) (st := { mem := m0, globals := gl })
    (zero_bound _) (zero_rel _)
  have hx : P.shaped xs = true := a6
  obtain ⟨o1, _, o3, o4⟩ := bind_ops ha a1
  simp only [Nat.zero_add] at a4 o4
  generalize hz : BitVec.ofNat 64 (P.total (P.rounds xs)) = z at *
  let s1 := bindReg sa (rn (2 * P.params.length)) (.ptr p)
  let s0 := bindReg s1 (rn (2 * P.params.length + 1)) (.bits .i64 z)
  have f0 : Frame (2 * P.params.length) sa s0 :=
    Frame.trans (.bind sa _ (Nat.le_refl _)) (.bind s1 _ (Nat.le_succ _)) (Nat.le_refl _)
  have hout0 : evalOperand s0 (reg (2 * P.params.length)) = .ptr p :=
    (eval_reg_bind_ne s1 _ (by omega)).trans (eval_reg_bind _ _ _)
  have hbind : bindArgs { mem := m0, globals := gl } (P.parentFn W).params (vs ++ [.ptr p, .bits .i64 z]) =
      some s0 := by
    show bindArgs _ (lowerParams 0 P.params ++ _) _ = _
    rw [bindArgs_append a1]; rfl
  -- number of rounds
  have hv0 : VRel (paramVars 0 P.params fun v => v.1.zeroOp) (P.vars0 xs) s0 := VRel.frame a5 a4 f0
  have hb0 : VBound (2 * P.params.length + 2) (paramVars 0 P.params fun v => v.1.zeroOp) :=
    a4.mono (by omega)
  have R := lowerE_ok P.count hb0 hv0
  obtain ⟨s2, r1, r2⟩ := R.fresh
  generalize hc : lowerE (paramVars 0 P.params fun v => v.1.zeroOp) P.count (2 * P.params.length + 2) = cc at *
  have rle := R.le
  -- control block
  have hsm := hL.small
  have hm2 : s2.mem = m0 := r1.mem.trans a2
  have hcn : (BitVec.ofNat 64 (P.ctlSize W)).toNat = P.ctlSize W := ofNat_toNat (by omega)
  obtain ⟨kc, m1, c1, c2, c3, c4, c5, c6, c7, _, c9, c10⟩ := A.calloc m0 (BitVec.ofNat 64 (P.ctlSize W)) (W * T.cost) hm
    (by omega) (by rw [hcn]; exact hr)
  rw [hcn] at c5
  let s3 := bindReg { s2 with mem := m1 } (rn cc.n) (.ptr (BitVec.ofNat 64 kc.base))
  have f3 : Frame cc.n s2 s3 := .bind { s2 with mem := m1 } _ (Nat.le_refl _)
  have hwf1 : WF m1 := by
    refine ⟨fun k hk => ?_, by rw [c7, List.pairwise_cons]; exact ⟨c6, hm.apart⟩⟩
    rw [c7] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact c3
    · exact hm.sane k hk
  have hS : Site P W (P.rounds xs) xs vs p kc.base m0 m1 :=
    { W0 := hL.pos
      n0 := rfl
      old := hm
      mod := hal kc c2
      head := ⟨kc, c7, c4, rfl, c5⟩
      small := hsm
      args := ha
      total := ht
      lent := hz ▸ hl
      wf := hwf1 }
  have fa : Frame (2 * P.params.length) sa s3 :=
    (f0.trans r1.frame (by omega)).trans f3 (by omega)
  have fb : Frame (2 * P.params.length + 2) s0 s3 := r1.frame.trans f3 rle
  have hR : Regs P (P.rounds xs) ((paramVars 0 P.params fun v => v.1.zeroOp).set (.i64, P.lo) cc.op)
      (reg cc.n) vs p kc.base (cc.n + 1) s3 :=
    { bound := (hb0.mono (by omega)).set _ ((R.op.mono (by omega)).int _)
      rel := ⟨(P.vars0 xs).set (.i64, P.lo) (BitVec.ofNat 64 (P.rounds xs)),
        (hv0.frame hb0 fb).set (.i64, P.lo) (by
          refine (R.op.eval f3).trans (r2.trans ?_)
          exact congrArg (LLVMVal.bits .i64) ofNat_rounds), Env.get_set_same _ _ _⟩
      ctlOp := .reg _ (by omega)
      ctlv := eval_reg_bind _ _ _
      ops := fun o ho => (o4 o ho).mono (by omega)
      vals := (List.map_congr_left fun o ho => (o4 o ho).eval fa).trans o1
      out := by omega
      outv := ((Op.reg (n := 2 * P.params.length + 2) _ (by omega)).eval fb).trans hout0 }
  -- arguments of the chunks
  obtain ⟨s4, d1, d2, d3, d4, d5, d6, d7, d8⟩ := allArgs_ok hS W 0 (by omega) (show s3.mem.allocs = m1.allocs from rfl) hR
  have hR4 := hR.move d2 d3
  have hg4 : s4.globals = gl := d4.trans (r1.globals.trans o3)
  have hargs4 : ArgsRep s4.mem P.params xs vs := ha.congr
    (fun k hk => by rw [d5]; show k ∈ m1.allocs; rw [c7]; exact List.mem_cons_of_mem _ hk)
    (fun a hta => by
      obtain ⟨b, hb, hin, _⟩ := ha.touch hta
      have hno : ¬ (kc.base ≤ a ∧ a < kc.base + P.ctlSize W) := fun h => hS.ctl_old h.1 h.2 hb hin
      have hca := ctl_cells P (show 0 < W from hL.pos)
      exact (d8 a (by omega)).trans (c9 b hb trivial a hin))
  have hS4 : Site P W (P.rounds xs) xs vs p kc.base m0 s4.mem :=
    { hS with
      wf := hS.wf.same d5
      head := by obtain ⟨k, g⟩ := hS.head; exact ⟨k, d5.trans g.1, g.2⟩ }
  -- threads
  have hplan := hS4.plan (gl := gl) hL.hosts hL.chunk (hL.threaded.names _ (by simp)) hargs4
    (fun k hk => d7 k (Nat.zero_le _) hk) hok (fun k hk => (part_size hL.indep hx ht hL.pos hk).2)
  obtain ⟨s5, e1, e2, e3, e4, e5, e6⟩ := phases T he hL.threaded hplan hR4.ctlOp hR4.ctlv rfl hg4
  have hR5 := hR4.move e2 (Nat.le_add_right _ (3 * W))
  have hroom5 : A.Room 0 s5.mem := e5 0 (by rw [Nat.zero_add]; exact A.room_cells c10 d5 d6)
  -- the results of the chunks
  have G := glue_at (off := P.off (P.rounds xs) W) (part := P.part xs W) (off_zero _ _) W fun k hk => by
    rw [(part_size hL.indep hx ht hL.pos hk).1]
    have := off_mono (P := P) (P.rounds xs) W (show k ≤ k + 1 by omega)
    omega
  have hres : Holds s5.mem (P.resAt W p.toNat kc.base) (joinBytes ((List.range W).map (P.part xs W))) := by
    intro i hi
    rw [G.1] at hi
    obtain ⟨k, hk, g1, g2⟩ := find_range (off_zero (P := P) (P.rounds xs) W) W hi
    rw [e6 k hk _ ((hS4.own_iff hk _).mpr ⟨by omega, by omega⟩)]
    have g3 := off_mono (P := P) (P.rounds xs) W (show k + 1 ≤ W from hk)
    have g4 := hS4.res_lt (by omega)
    have := G.2 k hk (i - P.off (P.rounds xs) W k)
      (by rw [(part_size hL.indep hx ht hL.pos hk).1]; omega)
    rw [show P.off (P.rounds xs) W k + (i - P.off (P.rounds xs) W k) = i by omega] at this
    rw [this]
    show MemByte.init (getB (P.part xs W k) (P.resAt W p.toNat kc.base + i -
      (P.resAt W p.toNat kc.base + P.off (P.rounds xs) W k) % 2 ^ 64)).toBitVec = _
    rw [Nat.mod_eq_of_lt (by omega)]
    congr 3; omega
  -- fold
  obtain ⟨s6, B, w1, w2, w3, w4, w5, w6, w7, w8⟩ := fold_ok (A := A) hL hS4 hx e4.1 e3 hR5.ctlv
    (.reg _ hR5.out) hR5.outv hres G.1
  have hzn : z.toNat = P.total (P.rounds xs) := by rw [← hz]; exact ofNat_toNat (by omega)
  have hal6 : s6.mem.allocs = kc :: m0.allocs := (w3.trans (e4.1.trans d5)).trans c7
  obtain ⟨m', x1, x2, x3⟩ := free_fills (p := p) (z := z) (b := B) (hS4.wf.same (w3.trans e4.1)) hal6 c2
    (A.room_cells hroom5 w3 w4) (fun b hb a hin hn => by
      rw [hzn] at hn
      have hno : ¬ (kc.base ≤ a ∧ a < kc.base + P.ctlSize W) := fun h => hS.ctl_old h.1 h.2 hb hin
      have hca := ctl_cells P (show 0 < W from hL.pos)
      refine (w5 b hb a hin hn).trans ((e4.2 b (by rw [d5]; show b ∈ m1.allocs; rw [c7]; exact List.mem_cons_of_mem _ hb) a hin ?_).trans
        ((d8 a (by omega)).trans (c9 b hb trivial a hin)))
      rintro (hf | ⟨k, hk, hf⟩)
      · omega
      · rcases hS4.own_where hk hf with ⟨_, h1, _⟩ | ⟨_, h1, h2⟩
        · exact hn h1
        · omega) (w7.trans hzn.symm) w8 (fun h0 => by
      obtain ⟨b, b1, _, b3, b4, _⟩ := hl h0
      exact ⟨b, b1, b3, b4⟩)
  have hR6 := hR5.move w2 (Nat.le_refl _)
  refine ⟨s0, { s6 with mem := m' }, hbind, ?_, w6 ▸ x2, x3, hR6.outv⟩
  unfold parentCode
  simp only [hc]
  refine (Steps.of_all r1.run).append (Steps.append (a := [_]) (t := s3)
    (Steps.call (vs := [.bits .i64 (BitVec.ofNat 64 (P.ctlSize W)), .bits .i64 1#64]) rfl
      (Calls.ext (by decide) (by unfold intrinsicResult; rfl) (hL.hosts.ext _ (by simp)) (hm2 ▸ c1)))
    ((Steps.of_all d1).append ?_))
  rw [← List.append_assoc]
  refine e1.append (w1.append (Steps.call (vs := [.ptr (BitVec.ofNat 64 kc.base)]) ?_
    (Calls.void (by decide) (by unfold intrinsicResult; rfl) (hL.hosts.ext _ (by simp)) x1)))
  simp only [List.map_cons, List.map_nil]
  exact congrArg (· :: []) ((hR6.ctlOp.typedPtr s6).trans hR6.ctlv)

/-- **Correctness of the parallel code.** With `W` chunks, whatever threads the system refuses,
a call of `P.name` returns `p`, puts `P.parDenote W xs` into the lent buffer at `p`, and changes
nothing else: no block is left over, and all other live bytes are as before. -/
theorem lower_correct (hL : Linked M P W) (st : ExecState)
    (T : Threads A M st.globals (startName P.name) e)
    (he : st.globals.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF st.mem) (ha : ArgsRep st.mem P.params xs vs)
    (hok : ∀ k, k < W → P.chunk.inBounds
      (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) = true)
    (ht : P.total (P.rounds xs) < 2 ^ 63)
    (hl : Lent st.mem xs vs p (BitVec.ofNat 64 (P.total (P.rounds xs))))
    (hr : A.Room (W * T.cost + allocCost (P.ctlSize W)) st.mem) :
    ∃ F m', Fills st.mem (P.parDenote W xs) p (BitVec.ofNat 64 (P.total (P.rounds xs))) m' ∧
      A.Room 0 m' ∧
      ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy P.name
        (vs ++ [.ptr p, .bits .i64 (BitVec.ofNat 64 (P.total (P.rounds xs)))]) A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr p)) := by
  obtain ⟨s, st', h1, h2, h3, h5, h4⟩ := runs hL T he hal hm ha hok ht hl hr
  have hE : Ends M A.oracle (P.parentFn W) s
      ⟨bn 0, [], P.parentCode W, .ret (some (ptrTy, reg (2 * P.params.length)))⟩
      (.returned (some (.ptr p)) st'.mem) :=
    Ends.ret (st' := st') rfl h2 fun rc f => by
      show CalleeRes.returned (some (evalOperand st' (reg (2 * P.params.length)))) _ = _
      rw [h4]
  obtain ⟨F, h⟩ := call_all (fn := P.parentFn W) (st := st) (ty := ptrTy) hL.name
    (hL.hosts.fns _ (by simp [parFns])) rfl rfl h1 hE
  exact ⟨F, st'.mem, h3, h5, h⟩

end Par

end LeanNative.Loop
