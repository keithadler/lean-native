import LeanNative.Proofs.Par.LL.LoopRun
import LeanNative.Proofs.Par.LL.ThreadFns
import LeanNative.Proofs.Lowering.LowerJPDag

/-!
# The sequential function of an accepted module computes the sequential value
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (K Exp Ty lower)

abbrev Sigs := List (String × List LNIRType × LNIRType)

/-- The state of the code generator after one parameter. -/
def start (sigs exts : Sigs) (p : LNIR0.Param) : LowerState :=
  { ({ localSigs := sigs, externSigs := exts } : LowerState) with nextTmp := 1 }.bindVar p.id p.ty (.reg (varReg p.id 0))

theorem lower_one {sigs exts : Sigs} {d : LNIR0.Decl} {fuel : Nat} {g : LLVMFn} {xs : List String} {p : LNIR0.Param}
    (hp : d.params = [p]) (hg : guardedCountdown d.body = false) (h : lowerDeclToFn sigs d fuel exts = some (g, xs)) :
    ∃ s1 s2 bs, lowerCodeCFG (llvmTypeOfLNIR d.retTy) fuel "entry" [] [] (start sigs exts p) d.body = some s1 ∧
      drainDeferredJPs (llvmTypeOfLNIR d.retTy) fuel fuel s1 = some s2 ∧ attachJPPhis s2 = some bs ∧
      g = { retTy := llvmTypeOfLNIR d.retTy, name := d.name, params := [{ ty := llvmTypeOfLNIR p.ty, name := varReg p.id 0 }],
            blocks := applyLatchMarks (latchPreds s2.allJps) bs } := by
  simp [lowerDeclToFn, hp, hg, hasNoDupNat, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, s2, h2, bs, h3, e, -⟩ := h
  exact ⟨s1, s2, bs, h1, h2, h3, e.symm⟩

theorem fresh_start (sigs exts : Sigs) (p : LNIR0.Param) : Fresh (start sigs exts p) := by
  constructor <;> rfl

theorem look_start (sigs exts : Sigs) (p : LNIR0.Param) : Look (start sigs exts p) p.ty p.id (.reg (varReg p.id 0)) :=
  look_var _ _ _ (by decide)

theorem gc_exp {iv av : VarId} (e : Exp) : ∀ {c : VarId} {k : VarId → VarId → Code}, (∀ x c, guardedCountdown (k x c) = false) →
    guardedCountdown (e.code iv av c k) = false := by
  induction e with
  | lit | size => intros; rfl
  | read p j ih => intro c k h; exact ih fun _ _ => by simp [guardedCountdown, LeanNative.Replace.i64]
  | param | idx | acc => intro c k h; exact h _ _
  | bin op a b iha ihb => intro c k h; exact iha fun _ _ => ihb fun _ _ => rfl
  | ite op a b t e iha ihb iht ihe => intro c k h; exact iha fun _ _ => ihb fun _ _ => iht fun _ _ => ihe fun _ _ => rfl

theorem gc_body (k : K) : guardedCountdown k.body = false := gc_exp _ fun _ _ => gc_exp _ fun _ _ => rfl

/-- The operation on arrays that the loops use is known to the code generator. -/
def SigsOk (sigs exts : Sigs) : Prop :=
  sigs.find? (·.1 == LeanNative.Replace.readByte) = none ∧ ∃ s, exts.find? (·.1 == LeanNative.Replace.readByte) = some (s, [i64, i64], i64)

/-- The words `l` as the values of the parameters 0, 1, 2, .. -/
def wordsOf (l : List (BitVec 64)) (q : Nat) : UInt64 := UInt64.ofBitVec (l.getD q 0)

theorem ps_ok (p : Plan) : ∀ x ∈ Ty.u64 :: p.extra, x = .u64 ∨ x = .bytes := by cases p <;> simp [Plan.extra]

theorem chunk_ps_ok (p : Plan) : ∀ x ∈ three ++ p.extra, x = .u64 ∨ x = .bytes := by cases p <;> simp [Plan.extra, three]

/-- The parameters of the sequential loop are the registers `varReg q q`. -/
theorem lower_seq {sigs exts : Sigs} {p : Plan} {name : String} {g : LLVMFn} {xs : List String}
    (h : lowerDeclToFn sigs (lower name (seqK p)) (externSigs := exts) = some (g, xs)) :
    ∃ t0 s1 s2 bs, Fresh t0 ∧ (SigsOk sigs exts → Sig t0) ∧ (∀ q, q < (seqK p).params.length → Look t0 i64 q (.reg (varReg q q))) ∧
      lowerCodeCFG (.int .i64) 4096 "entry" [] [] t0 (seqK p).body = some s1 ∧
      drainDeferredJPs (.int .i64) 4096 4096 s1 = some s2 ∧ attachJPPhis s2 = some bs ∧
      g = { retTy := .int .i64, name := name, params := (List.range (seqK p).params.length).map fun q => { ty := .int .i64, name := varReg q q },
            blocks := applyLatchMarks (latchPreds s2.allJps) bs } := by
  cases p with
  | sum e =>
    let p : LNIR0.Param := { id := 0, ty := i64 }
    obtain ⟨s1, s2, bs, h1, h2, h3, e'⟩ := lower_one (p := p) rfl (gc_body _) h
    refine ⟨_, s1, s2, bs, fresh_start sigs exts p, fun h => ⟨h.1, h.2⟩, fun q hq => ?_, h1, h2, h3, e'⟩
    obtain rfl : q = 0 := by simp [seqK, Plan.extra] at hq; exact hq
    exact look_start sigs exts p
  | fold F =>
    let p : LNIR0.Param := { id := 0, ty := i64 }
    let q : LNIR0.Param := { id := 1, ty := i64 }
    have hp : (lower name (seqK (.fold F))).params = [p, q] := rfl
    have hg : guardedCountdown (lower name (seqK (.fold F))).body = false := gc_body _
    have hn : hasNoDupNat [p.id, q.id] = true := rfl
    simp [lowerDeclToFn, hp, hg, hn, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, bs, h3, e, -⟩ := h
    refine ⟨_, s1, s2, bs, ?_, ?_, ?_, h1, h2, h3, e.symm⟩
    · constructor <;> rfl
    · exact fun h => ⟨h.1, h.2⟩
    · intro r hr
      match r, hr with
      | 0, _ => exact ⟨rfl, .inl ⟨_, rfl, .inl (.inl ⟨0, 0, (by decide : 0 < 2), rfl⟩)⟩⟩
      | 1, _ => exact ⟨rfl, .inl ⟨_, rfl, .inl (.inl ⟨1, 1, (by decide : 1 < 2), rfl⟩)⟩⟩

theorem seqK_wf {p : Plan} (h : p.ok = true) : (seqK p).wf = true := by
  cases p with
  | sum e => have hw := (Plan.ok_step h).1; simp only [K.wf, seqK, Exp.wf, hw]; rfl
  | fold F =>
    simp only [Plan.ok, Bool.and_eq_true] at h
    exact h.1.1.2

/-- The sequential value: the accumulator after the loop, for `n` turns and the other arguments `ex`. -/
def seqVal (p : Plan) (n : BitVec 64) (ex : List LVal) : BitVec 64 := ((seqK p).run (.u64 (UInt64.ofBitVec n) :: ex)).toBitVec

/-- `for i < n: acc += e(n, i)`. -/
abbrev value (e : Exp) (n : BitVec 64) : BitVec 64 := seqVal (.sum e) n []

/-- Code without the operations on arrays is not changed. -/
theorem onBlocks_id {fn : LLVMFn} (h : ∀ b ∈ fn.blocks, b.body.flatMap readOp = b.body) : onBlocks readOp fn = fn := by
  obtain ⟨⟩ := fn
  simp only [onBlocks, LLVMFn.mk.injEq, true_and, and_true]
  refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
  rw [h b hb]; rfl

/-- The sequential function returns the value of the loop, whatever memory it is called in, if the arrays it reads are
there. It does not change the memory. -/
theorem seq_gives {ll : LLVMModule} {f : String} {p : Plan} {sigs exts : Sigs} {g0 g : LLVMFn} {xs : List String} (hp : p.ok = true)
    (hf : ll.fns.find? (·.name == seqName f) = some g) (h : lowerDeclToFn sigs (lower (seqName f) (seqK p)) (externSigs := exts) = some (g0, xs)) (ho : onBlocks readOp g0 = g)
    (hs : .bytes ∈ p.extra → SigsOk sigs exts)
    (O : Oracle) (gl : List (GlobalSym × BitVec 64)) {as : List (BitVec 64)} (hl : as.length = (seqK p).params.length) {vs : List LVal} {μ : ByteMem}
    (hm : Fits (seqK p).params vs (wordsOf as) μ) (hr : (seqK p).Runs vs) :
    Gives ll O gl w64 (seqName f) (as.map (.bits .i64)) μ (.bits .i64 ((seqK p).run vs).toBitVec) μ := by
  obtain ⟨t0, s1, s2, bs, f0, sg, L, h1, h2, h3, e'⟩ := lower_seq h
  obtain ⟨hl', P, rfl, -, -, -, R⟩ := loop_fn (M := ll) (O := O) (ps_ok p) (seqK_wf hp) (Nat.succ_pos _) f0
    (fun m => sg (hs (by simpa [seqK] using m))) (fun q hq => ⟨_, L q hq⟩) h1 h2 h3
  rw [hl', applyLatchMarks_nil] at e'
  have hg : g = { g0 with blocks := blocksOf P.low [] } := by
    rw [← ho, onBlocks, e', blocks_low]; rfl
  have hgn : g.name = seqName f := by rw [hg, e']
  intro st dst e1 e2
  subst e1
  have run : ∀ s : ExecState, s.mem = st.mem → (∀ q, q < (seqK p).params.length → evalOperand s (.reg (varReg q q)) = .bits .i64 (as.getD q 0)) →
      bindArgs { mem := st.mem, globals := st.globals } g.params (as.map (.bits .i64)) = some s →
      Calls ll O st dst w64 (seqName f) (as.map (.bits .i64)) (back st dst w64 (some (.bits .i64 ((seqK p).run vs).toBitVec)) st.mem) := by
    intro s ms hv hb
    have E := R (fn := g) (pre' := []) (σ := s) (σ0 := s) (vs := vs) (ws := wordsOf as) (by rw [hg]) (.nil s) (fun q hq o ho => by
      have e := ho.look
      rw [(L q hq).look] at e
      cases e
      exact hv q hq) (by rw [ms]; exact hm) hr
    rw [ms] at E
    rw [← hgn] at hf ⊢
    exact Calls.fn (s := s) (hgn ▸ seq_ni f) hf (by rw [hg, e']) (by rw [hg]; rfl) hb E
  have hpar : g.params = (List.range (seqK p).params.length).map fun q => { ty := .int .i64, name := varReg q q } := by rw [hg, e']
  cases p with
  | sum e =>
    match as, hl with
    | [a], _ =>
      refine run (bindReg { mem := st.mem, globals := st.globals } (varReg 0 0) (.bits .i64 a)) rfl (fun q hq => ?_) (by rw [hpar]; rfl)
      obtain rfl : q = 0 := by simp [seqK, Plan.extra] at hq; exact hq
      exact eval_bind ..
  | fold F =>
    match as, hl with
    | [a, b], _ =>
      refine run (bindReg (bindReg { mem := st.mem, globals := st.globals } (varReg 0 0) (.bits .i64 a)) (varReg 1 1) (.bits .i64 b)) rfl
        (fun q hq => ?_) (by rw [hpar]; rfl)
      match q, hq with
      | 0, _ =>
        have : evalOperand (bindReg (bindReg { mem := st.mem, globals := st.globals } (varReg 0 0) (.bits .i64 a)) (varReg 1 1) (.bits .i64 b)) (.reg (varReg 0 0)) =
            evalOperand (bindReg { mem := st.mem, globals := st.globals } (varReg 0 0) (.bits .i64 a)) (.reg (varReg 0 0)) := by
          simp only [evalOperand, lookup_bind_ne _ _ (fun e => absurd (varReg_inj e).1 (by decide) : varReg 0 0 ≠ varReg 1 1)]
        exact this.trans (eval_bind ..)
      | 1, _ => exact eval_bind ..

end ThreadRules.LL
