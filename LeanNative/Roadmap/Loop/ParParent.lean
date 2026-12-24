import LeanNative.Roadmap.Loop.ParLayout

/-! # The parent stores the arguments of all chunks -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName)

/-- A handler that lets no call through: code that runs with it keeps the globals. -/
def noCalls : RunCall := fun _ _ _ _ _ _ => .inl .outOfFuel

theorem step_globals {i : LLVMInstr} {st st' : ExecState} (e : stepInstrBy noCalls st i = .inr st') :
    st'.globals = st.globals := by
  cases i <;>
    (simp only [stepInstrBy, noCalls, binResult, divOrRem, shiftResult, floatResult, gepResult] at e
     repeat' split at e
     all_goals first
       | (cases e; done)
       | (cases e; rfl))

theorem exec_globals {is : List LLVMInstr} : ∀ {st st' : ExecState},
    execInstrsBy noCalls st is = .inr st' → st'.globals = st.globals := by
  induction is with
  | nil => intro st st' e; cases e; rfl
  | cons i r ih =>
    intro st st' e
    simp only [execInstrsBy] at e
    split at e
    · cases e
    · rename_i h; exact (ih e).trans (step_globals h)

/-- Code that only fills registers from `n` on. -/
structure Fresh' (n : Nat) (st : ExecState) (is : List LLVMInstr) (st' : ExecState) : Prop where
  run : ∀ rc, execInstrsBy rc st is = .inr st'
  frame : Frame n st st'
  mem : st'.mem = st.mem
  globals : st'.globals = st.globals

theorem Fresh'.append {n k : Nat} {a b : List LLVMInstr} {s t u : ExecState} (h : Fresh' n s a t)
    (h' : Fresh' k t b u) (hle : n ≤ k) : Fresh' n s (a ++ b) u :=
  ⟨fun rc => by rw [execInstrs_append _ _ _ _ _ (h.run rc)]; exact h'.run rc,
    h.frame.trans h'.frame hle, h'.mem.trans h.mem, h'.globals.trans h.globals⟩

theorem Fresh'.one {n d : Nat} {i : LLVMInstr} {s : ExecState} {v : LLVMVal} (hd : n ≤ d)
    (h : ∀ rc, stepInstrBy rc s i = .inr (bindReg s (rn d) v)) :
    Fresh' n s [i] (bindReg s (rn d) v) :=
  ⟨fun rc => by simp only [execInstrsBy, h], .bind _ _ hd, rfl, rfl⟩

theorem ERuns.fresh {n : Nat} {st : ExecState} {c : ECode} {v : LLVMVal} (h : ERuns n st c v) :
    ∃ st', Fresh' n st c.is st' ∧ evalOperand st' c.op = v := by
  obtain ⟨st', h1, h2, h3, h4⟩ := h.run
  exact ⟨st', ⟨h1, h3, h4, exec_globals (h1 noCalls)⟩, h2⟩

/-- The registers of the parameters hold the arguments. -/
theorem bind_ops {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (h : ArgsRep m ps xs vs) : ∀ {j : Nat} {st st' : ExecState},
    bindArgs st (lowerParams j ps) vs = some st' →
    (argOps j ps).map (evalOperand st') = vs ∧ Frame (2 * j) st st' ∧ st'.globals = st.globals ∧
      ∀ o ∈ argOps j ps, Op (2 * (j + ps.length)) o := by
  induction h with
  | nil =>
    intro j st st' e
    simp only [lowerParams, bindArgs, Option.some.injEq] at e
    subst e
    exact ⟨rfl, .refl _ _, rfl, fun _ h => by cases h⟩
  | @word w v ps xs vs _ ih =>
    intro j st st' e
    simp only [lowerParams, bindArgs] at e
    obtain ⟨h1, h2, h3, h4⟩ := ih e
    refine ⟨?_, Frame.trans (.bind _ _ (Nat.le_refl _)) h2 (by omega), h3, fun o ho => ?_⟩
    · simp only [argOps, List.map_cons, h1]
      rw [(Op.reg (n := 2 * (j + 1)) (2 * j) (by omega)).eval h2, eval_reg_bind]
    · simp only [argOps, List.length_cons] at ho ⊢
      rcases List.mem_cons.mp ho with rfl | ho
      · exact .reg _ (by omega)
      · exact (h4 o ho).mono (by omega)
  | @bytes b p ps xs vs _ _ ih =>
    intro j st st' e
    simp only [lowerParams, bindArgs] at e
    obtain ⟨h1, h2, h3, h4⟩ := ih e
    refine ⟨?_, Frame.trans (.trans (.bind _ _ (Nat.le_refl _)) (.bind _ _ (Nat.le_succ _))
      (Nat.le_refl _)) h2 (by omega), h3, fun o ho => ?_⟩
    · simp only [argOps, List.map_cons, h1]
      rw [(Op.reg (n := 2 * (j + 1)) (2 * j) (by omega)).eval h2,
        (Op.reg (n := 2 * (j + 1)) (2 * j + 1) (by omega)).eval h2, eval_reg_bind,
        eval_reg_bind_ne _ _ (by omega), eval_reg_bind]
    · simp only [argOps, List.length_cons] at ho ⊢
      rcases List.mem_cons.mp ho with rfl | ho
      · exact .reg _ (by omega)
      rcases List.mem_cons.mp ho with rfl | ho
      · exact .reg _ (by omega)
      · exact (h4 o ho).mono (by omega)

theorem ofNat_sub {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ofNat_toNat (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega)]
  omega

theorem ofNat_wrap (a : Nat) : BitVec.ofNat 64 (a % 2 ^ 64) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

namespace Par

variable {P : Par}

theorem cutE_eval {env : Env} {n W k : Nat} (hlo : env.get (.i64, P.lo) = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hW : 0 < W) (hW' : W < 2 ^ 64) (hk : k ≤ W) :
    (P.cutE W k).eval env = BitVec.ofNat 64 (cut n W k) := by
  have e1 : ((Exp.var P.lo : Exp .i64).eval env) = BitVec.ofNat 64 n := hlo
  have e2 : (lit64 W).eval env = BitVec.ofNat 64 W := rfl
  have e3 : (lit64 k).eval env = BitVec.ofNat 64 k := rfl
  have hm := Nat.mod_lt n hW
  have er : BinOp.eval .urem (BitVec.ofNat 64 n) (BitVec.ofNat 64 W) = BitVec.ofNat 64 (n % W) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.eval, BitVec.toNat_umod]
    rw [ofNat_toNat hn, ofNat_toNat hW', ofNat_toNat (by omega)]
  have ed : BinOp.eval .udiv (BitVec.ofNat 64 n) (BitVec.ofNat 64 W) = BitVec.ofNat 64 (n / W) := by
    apply BitVec.eq_of_toNat_eq
    have := Nat.div_le_self n W
    simp only [BinOp.eval, BitVec.toNat_udiv]
    rw [ofNat_toNat hn, ofNat_toNat hW', ofNat_toNat (by omega)]
  have hmin : (if truth (BitVec.ofBool ((BitVec.ofNat 64 k).ult (BitVec.ofNat 64 (n % W)))) then
      BitVec.ofNat 64 k else BitVec.ofNat 64 (n % W)) = BitVec.ofNat 64 (min k (n % W)) := by
    rw [truth_ofBool]
    unfold BitVec.ult
    rw [ofNat_toNat (by omega), ofNat_toNat (by omega)]
    by_cases h : k < n % W
    · rw [ite_eq_left (by simpa using h), Nat.min_eq_left (by omega)]
    · rw [ite_eq_right (by simpa using h), Nat.min_eq_right (by omega)]
  show BinOp.eval .add (BinOp.eval .mul (BitVec.ofNat 64 k)
      (BinOp.eval .udiv (env.get (.i64, P.lo)) (BitVec.ofNat 64 W)))
    (if truth (BitVec.ofBool ((BitVec.ofNat 64 k).ult
        (BinOp.eval .urem (env.get (.i64, P.lo)) (BitVec.ofNat 64 W)))) then BitVec.ofNat 64 k else
      BinOp.eval .urem (env.get (.i64, P.lo)) (BitVec.ofNat 64 W)) = _
  rw [hlo, er, ed, hmin]
  show BitVec.ofNat 64 k * BitVec.ofNat 64 (n / W) + BitVec.ofNat 64 (min k (n % W)) = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  rfl

/-- What holds of the registers when the arguments are computed. -/
structure Regs (P : Par) (n : Nat) (vm : VMap) (ctl : Operand) (vs : List LLVMVal) (p : BitVec 64)
    (c b : Nat) (st : ExecState) : Prop where
  bound : VBound b vm
  rel : ∃ env, VRel vm env st ∧ env.get (.i64, P.lo) = BitVec.ofNat 64 n
  ctlOp : Op b ctl
  ctlv : evalOperand st ctl = .ptr (BitVec.ofNat 64 c)
  ops : ∀ o ∈ argOps 0 P.params, Op b o
  vals : (argOps 0 P.params).map (evalOperand st) = vs
  out : 2 * P.params.length < b
  outv : evalOperand st (reg (2 * P.params.length)) = .ptr p

variable {W n c b : Nat} {xs : List Arg} {vs : List LLVMVal} {p : BitVec 64} {m0 m : ByteMem}
  {vm : VMap} {ctl : Operand} {st : ExecState}

theorem Regs.move {st' : ExecState} {b' : Nat} (h : Regs P n vm ctl vs p c b st) (hf : Frame b st st')
    (hb : b ≤ b') : Regs P n vm ctl vs p c b' st' := by
  obtain ⟨env, h1, h2⟩ := h.rel
  refine ⟨h.bound.mono hb, ⟨env, h1.frame h.bound hf, h2⟩, h.ctlOp.mono hb, (h.ctlOp.eval hf).trans h.ctlv,
    fun o ho => (h.ops o ho).mono hb, ?_, Nat.lt_of_lt_of_le h.out hb,
    ((Op.reg _ h.out).eval hf).trans h.outv⟩
  exact (List.map_congr_left fun o ho => (h.ops o ho).eval hf).trans h.vals

theorem Site.W_lt (h : Site P W n xs vs p c m0 m) : W < 2 ^ 63 ∧ n < 2 ^ 64 := by
  have h1 := h.small
  have h2 : 24 * W ≤ P.ctlSize W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨by omega, ?_⟩
  rw [h.n0]; exact BitVec.isLt _

theorem slice_ok (h : Site P W n xs vs p c m0 m) {k : Nat} (hk : k < W)
    (hR : Regs P n vm ctl vs p c b st) :
    ∃ st', Fresh' b st (P.sliceCode vm ctl W k b).1 st' ∧ b ≤ (P.sliceCode vm ctl W k b).2.2 ∧
      Op ((P.sliceCode vm ctl W k b).2.2 + 1) (P.sliceCode vm ctl W k b).2.1 ∧
      evalOperand st' (reg (P.sliceCode vm ctl W k b).2.2) =
        .ptr (BitVec.ofNat 64 (P.call n W p.toNat c k).p) ∧
      evalOperand st' (P.sliceCode vm ctl W k b).2.1 = .bits .i64 (P.call n W p.toNat c k).z := by
  obtain ⟨hW63, hn⟩ := h.W_lt
  obtain ⟨env, hv, hlo⟩ := hR.rel
  have hoff := h.off_lt (k := k) (by omega)
  have hoff1 := h.off_lt (k := k + 1) (by omega)
  have ea := cutE_eval (P := P) hlo hn h.W0 (by omega) (show k ≤ W by omega)
  have eb := cutE_eval (P := P) hlo hn h.W0 (by omega) (show k + 1 ≤ W by omega)
  show ∃ st', _ ∧ _ ∧ _ ∧ _ = LLVMVal.ptr (BitVec.ofNat 64 ((P.resAt W p.toNat c + P.off n W k) % 2 ^ 64)) ∧
    _ = LLVMVal.bits .i64 (BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k))
  rw [ofNat_wrap]
  unfold sliceCode
  cases hK : P.kind with
  | slices s =>
    have o0 : ∀ j, P.off n W j = cut n W j * s := fun j => by simp only [off, hK]
    have r0 : P.resAt W p.toNat c = p.toNat := by simp only [resAt, hK]
    rw [o0] at hoff
    simp only []
    have R1 := lowerE_ok (.bin .mul (P.cutE W k) (lit64 s)) (n := b) hR.bound hv
    obtain ⟨s1, f1, v1⟩ := R1.fresh
    have R2 := lowerE_ok (.bin .mul (.bin .sub (P.cutE W (k + 1)) (P.cutE W k)) (lit64 s))
      (hR.bound.mono R1.le) (hv.frame hR.bound f1.frame)
    obtain ⟨s2, f2, v2⟩ := R2.fresh
    have e1 : (Exp.bin .mul (P.cutE W k) (lit64 s)).eval env = BitVec.ofNat 64 (cut n W k * s) := by
      show BinOp.eval .mul ((P.cutE W k).eval env) (BitVec.ofNat 64 s) = _
      rw [ea]
      show BitVec.ofNat 64 _ * BitVec.ofNat 64 s = _
      rw [← BitVec.ofNat_mul]
    have e2 : (Exp.bin .mul (.bin .sub (P.cutE W (k + 1)) (P.cutE W k)) (lit64 s)).eval env =
        BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k) := by
      show BinOp.eval .mul (BinOp.eval .sub ((P.cutE W (k + 1)).eval env) ((P.cutE W k).eval env))
        (BitVec.ofNat 64 s) = _
      have hcn := cut_le (n := n) (show k + 1 ≤ W from hk) h.W0
      rw [ea, eb]
      show (BitVec.ofNat 64 _ - BitVec.ofNat 64 _) * BitVec.ofNat 64 s = _
      rw [ofNat_sub (cut_succ n W k) (by omega), ← BitVec.ofNat_mul, o0, o0, Nat.sub_mul]
    rw [e1] at v1
    rw [e2] at v2
    have g := step_gep (st := s2) (d := (lowerE vm (.bin .mul (.bin .sub (P.cutE W (k + 1))
        (P.cutE W k)) (lit64 s)) (lowerE vm (.bin .mul (P.cutE W k) (lit64 s)) b).n).n)
      (p := reg (2 * P.params.length)) (a := p) (v := BitVec.ofNat 64 (cut n W k * s))
      (o := (lowerE vm (.bin .mul (P.cutE W k) (lit64 s)) b).op)
    refine ⟨_, (f1.append f2 R1.le).append (.one (Nat.le_refl _) fun rc => g rc
      (((Op.reg _ hR.out).eval (f1.append f2 R1.le).frame).trans hR.outv)
      ((R1.op.eval f2.frame).trans v1) (by rw [ofNat_toNat (by omega)]; exact hoff))
        (Nat.le_trans R1.le R2.le), Nat.le_trans R1.le R2.le, R2.op.mono (Nat.le_succ _), ?_, ?_⟩
    · rw [eval_reg_bind, ofNat_toNat (by omega), o0, r0]
    · exact (R2.op.eval (.bind _ _ (Nat.le_refl _))).trans v2
  | reduce u o j =>
    have hsum : c + P.sumAt W k = P.resAt W p.toNat c + P.off n W k := by
      simp only [resAt, off, sumAt, hK]; rw [Nat.mul_comm k]; omega
    have hz : P.off n W (k + 1) - P.off n W k = 8 * P.width := by
      simp only [off, hK, Nat.succ_mul]; omega
    have hsk : P.sumAt W k ≤ P.ctlSize W :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have hsm := h.small
    have hc64 : c < 2 ^ 64 := by
      obtain ⟨kc, e, _, e1, _⟩ := h.head
      have := h.wf.sane kc (e ▸ List.mem_cons_self ..)
      unfold Sane at this; omega
    refine ⟨_, .one (Nat.le_refl _) fun rc => gep_k64 rc st b hR.ctlv (by omega) hc64, Nat.le_refl _,
      .const _ _, ?_, ?_⟩
    · rw [eval_reg_bind, hsum]
    · rw [hz]; rfl

/-- The arguments of chunk `k` are stored; nothing else changes. -/
theorem arg_ok (h : Site P W n xs vs p c m0 m) (hal : st.mem.allocs = m.allocs)
    {k : Nat} (hk : k < W) (hR : Regs P n vm ctl vs p c b st) :
    ∃ st', (∀ rc, execInstrsBy rc st (P.argCode vm ctl W k b).1 = .inr st') ∧ Frame b st st' ∧
      b ≤ (P.argCode vm ctl W k b).2 ∧ st'.globals = st.globals ∧ st'.mem.allocs = st.mem.allocs ∧
      st'.mem.nextAlloc = st.mem.nextAlloc ∧
      Slots st'.mem (c + P.argsAt W k) P.slotTys ((P.call n W p.toNat c k).vals vs) ∧
      ∀ q, q < c + P.argsAt W k ∨ c + P.argsAt W k + P.argBytes ≤ q →
        st'.mem.readByte q = st.mem.readByte q := by
  obtain ⟨hW63, hn⟩ := h.W_lt
  obtain ⟨env, hv, hlo⟩ := hR.rel
  have ea := cutE_eval (P := P) hlo hn h.W0 (by omega) (show k ≤ W by omega)
  have eb := cutE_eval (P := P) hlo hn h.W0 (by omega) (show k + 1 ≤ W by omega)
  have R1 := lowerE_ok (P.cutE W k) (n := b) hR.bound hv
  obtain ⟨s1, f1, v1⟩ := R1.fresh
  have R2 := lowerE_ok (P.cutE W (k + 1)) (hR.bound.mono R1.le) (hv.frame hR.bound f1.frame)
  obtain ⟨s2, f2, v2⟩ := R2.fresh
  rw [ea] at v1
  rw [eb] at v2
  have f12 := f1.append f2 R1.le
  have hR2 := hR.move f12.frame (Nat.le_trans R1.le R2.le)
  obtain ⟨s3, f3, l3, o3, v3, z3⟩ := slice_ok h hk hR2
  unfold argCode
  simp only []
  generalize hs : P.sliceCode vm ctl W k (lowerE vm (P.cutE W (k + 1)) (lowerE vm (P.cutE W k) b).n).n = s at *
  generalize hA : lowerE vm (P.cutE W k) b = A at *
  generalize hB : lowerE vm (P.cutE W (k + 1)) A.n = B at *
  have hle : b ≤ B.n := Nat.le_trans R1.le R2.le
  have hc := ctl_cells P hk
  have hsm := h.small
  obtain ⟨kc, e, e0, e1, e2⟩ := h.head
  have hkc : kc ∈ m.allocs := e ▸ List.mem_cons_self ..
  have hsane := h.wf.sane kc hkc
  unfold Sane at hsane
  have f123 := f12.append f3 hle
  have hR3 := hR2.move f3.frame (Nat.le_succ_of_le l3)
  let s4 := bindReg s3 (rn (s.2.2 + 1)) (.ptr (BitVec.ofNat 64 (c + P.argsAt W k)))
  have f4 : Frame (s.2.2 + 1) s3 s4 := .bind _ _ (Nat.le_refl _)
  have hal4 : s4.mem.allocs = m.allocs := (congrArg ByteMem.allocs f123.mem).trans hal
  have hfit : Fits P.slotTys ((P.call n W p.toNat c k).vals vs) := fits_vals h.args _
  have ho1 : Op (s.2.2 + 1) A.op := R1.op.mono (by have := R2.le; omega)
  have ho2 : Op (s.2.2 + 1) B.op := R2.op.mono (by omega)
  obtain ⟨s5, r5, g1, g2, g3, g4, g5, g6⟩ := putArgs_ok hfit (p := reg (s.2.2 + 1))
    (b := c + P.argsAt W k) (a := 0) (n := s.2.2 + 2) (st := s4)
    (os := argOps 0 P.params ++ [A.op, B.op, reg s.2.2, s.2.1])
    (h.wf.same hal4) (.reg _ (by omega)) (eval_reg_bind _ _ _)
    ⟨kc, hal4 ▸ hkc, e0, by omega, by show c + P.argsAt W k + 0 + P.argBytes ≤ _; omega⟩
    (by show 0 + P.argBytes < _; omega)
    (fun o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · exact (hR3.ops o ho).mono (Nat.le_succ _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact ho1.mono (Nat.le_succ _)
        · exact ho2.mono (Nat.le_succ _)
        · exact .reg _ (by omega)
        · exact o3.mono (Nat.le_succ _))
    (by
      rw [List.map_append, (hR3.move f4 (Nat.le_refl _)).vals]
      simp only [List.map_cons, List.map_nil]
      rw [ho1.eval f4, ho2.eval f4, (Op.reg (n := s.2.2 + 1) s.2.2 (by omega)).eval f4, o3.eval f4, v3, z3,
        R2.op.eval f3.frame, v2, R1.op.eval (f2.append f3 R2.le).frame, v1]
      simp only [Call.vals, List.append_assoc]; rfl)
  rw [Nat.add_zero] at g5 g6
  refine ⟨s5, fun rc => ?_, f123.frame.trans (f4.trans g1 (by omega)) (by omega), by omega, ?_, ?_, ?_, g5,
    fun q hq => (g6 q hq).trans (congrArg (·.readByte q) f123.mem)⟩
  · rw [execInstrs_append _ _ _ _ _ (f123.run rc)]
    have g := gep_k64 rc s3 (s.2.2 + 1) hR3.ctlv (show P.argsAt W k < 2 ^ 63 by omega) (by omega)
    refine Eq.trans ?_ (r5 rc)
    simp only [execInstrsBy]
    rw [g]
  · exact g2.trans f123.globals
  · exact g3.trans (congrArg ByteMem.allocs f123.mem)
  · exact g4.trans (congrArg ByteMem.nextAlloc f123.mem)

/-- All arguments are stored. -/
theorem allArgs_ok (h : Site P W n xs vs p c m0 m) : ∀ (j k : Nat) {b : Nat} {st : ExecState},
    k + j = W → st.mem.allocs = m.allocs → Regs P n vm ctl vs p c b st →
    ∃ st', (∀ rc, execInstrsBy rc st (P.allArgs vm ctl W j k b).1 = .inr st') ∧ Frame b st st' ∧
      b ≤ (P.allArgs vm ctl W j k b).2 ∧ st'.globals = st.globals ∧ st'.mem.allocs = st.mem.allocs ∧
      st'.mem.nextAlloc = st.mem.nextAlloc ∧
      (∀ i, k ≤ i → i < W →
        Slots st'.mem (c + P.argsAt W i) P.slotTys ((P.call n W p.toNat c i).vals vs)) ∧
      ∀ q, q < c + P.argsAt W k ∨ c + P.argsAt W W ≤ q → st'.mem.readByte q = st.mem.readByte q := by
  intro j
  induction j with
  | zero =>
    intro k b st _ _ _
    exact ⟨st, fun _ => rfl, .refl _ _, Nat.le_refl _, rfl, rfl, rfl, fun i _ _ => by omega, fun _ _ => rfl⟩
  | succ j ih =>
    intro k b st hj hal hR
    have hk : k < W := by omega
    have hc := ctl_cells P hk
    have hstep : P.argsAt W (k + 1) = P.argsAt W k + P.argBytes := by
      unfold argsAt; rw [Nat.mul_succ]; omega
    obtain ⟨s1, r1, f1, l1, g1, a1, x1, sl1, o1⟩ := arg_ok h hal hk hR
    obtain ⟨s2, r2, f2, l2, g2, a2, x2, sl2, o2⟩ := ih (k + 1) (by omega) (a1.trans hal) (hR.move f1 l1)
    refine ⟨s2, fun rc => ?_, f1.trans f2 l1, Nat.le_trans l1 l2, g2.trans g1, a2.trans a1, x2.trans x1,
      fun i h1 h2 => ?_, fun q hq => ?_⟩
    · show execInstrsBy rc st ((P.argCode vm ctl W k b).1 ++ _) = _
      rw [execInstrs_append _ _ _ _ _ (r1 rc)]; exact r2 rc
    · by_cases e : i = k
      · subst e
        obtain ⟨kc, e, _, e1, e2⟩ := h.head
        have hsane := h.wf.sane kc (e ▸ List.mem_cons_self ..)
        unfold Sane at hsane
        exact sl1.congr (fits_vals h.args _) (by show c + P.argsAt W i + P.argBytes ≤ _; omega)
          fun a h3 h4 => o2 a (.inl (by rw [hstep]; have : a < c + P.argsAt W i + P.argBytes := h4; omega))
      · exact sl2 i (by omega) h2
    · rw [o2 q (by omega), o1 q (by omega)]

end Par

end LeanNative.Loop
