import LeanNative.Proofs.Par.LL.LoopRun
import LeanNative.Proofs.Par.LL.ThreadFns
import LeanNative.Proofs.Lowering.LowerJPDag

/-!
# The sequential function of an accepted module computes the sequential value
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (K Exp lower)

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
  | lit | size | read => intros; rfl
  | param | idx | acc => intro c k h; exact h _ _
  | bin op a b iha ihb => intro c k h; exact iha fun _ _ => ihb fun _ _ => rfl
  | ite op a b t e iha ihb iht ihe => intro c k h; exact iha fun _ _ => ihb fun _ _ => iht fun _ _ => ihe fun _ _ => rfl

theorem gc_body (k : K) : guardedCountdown k.body = false := gc_exp _ fun _ _ => gc_exp _ fun _ _ => rfl

theorem seqK_wf {e : Exp} (h : ownE e = true) : (seqK e).wf = true := by
  have : e.wf [.u64] true true = true := by
    unfold ownE at h
    induction e with
    | acc => rfl
    | lit | param | idx | size => exact h
    | bin op a b iha ihb => simp only [Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
    | ite c a b t e iha ihb iht ihe =>
      simp only [Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨iha h.1.1.1, ihb h.1.1.2⟩, iht h.1.2⟩, ihe h.2⟩
    | read p j ih => simp only [Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩
  simp only [K.wf, seqK, Exp.wf, this]; rfl

/-- The sequential value, `for i < n: acc += e(n, i)`. -/
def value (e : Exp) (n : BitVec 64) : BitVec 64 := ((seqK e).run [.u64 (UInt64.ofBitVec n)]).toBitVec

theorem seq_gives {ll : LLVMModule} {f : String} {e : Exp} {sigs : Sigs} {g : LLVMFn} {xs : List String} (he : ownE e = true)
    (hf : ll.fns.find? (·.name == seqName f) = some g) (h : lowerDeclToFn sigs (lower (seqName f) (seqK e)) = some (g, xs))
    (O : Oracle) (gl : List (GlobalSym × BitVec 64)) (n : BitVec 64) (μ : ByteMem) :
    Gives ll O gl w64 (seqName f) [.bits .i64 n] μ (.bits .i64 (value e n)) μ := by
  let p : LNIR0.Param := { id := 0, ty := i64 }
  obtain ⟨s1, s2, bs, h1, h2, h3, e'⟩ := lower_one (p := p) rfl (gc_body _) h
  have hw := seqK_wf he
  obtain ⟨hl, P, rfl, -, -, -, R⟩ := loop_code (k := seqK e) (by simp [seqK]) hw (by simp [seqK]) (fresh_start sigs [] p)
    (by intro q hq; obtain rfl : q = 0 := by simp [seqK] at hq; exact hq
        exact ⟨_, look_start sigs [] p⟩) h1 h2 h3
  have hgn : g.name = seqName f := by rw [e']; rfl
  rw [hl, applyLatchMarks_nil] at e'
  intro st dst e1 e2
  subst e1
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (varReg 0 0) (.bits .i64 n)
  obtain ⟨Good, R⟩ := R [.u64 (UInt64.ofBitVec n)] s (by
    intro q hq o ho
    obtain rfl : q = 0 := by simp [seqK] at hq; exact hq
    have e := ho.look
    rw [(look_start sigs [] p).look] at e
    cases e
    exact eval_bind ..)
  have hb : g.blocks = blocksOf P [] := by rw [e']
  have E := loop_ends (M := ll) (O := O) hw hb (.nil s) R
  rw [← hgn] at hf ⊢
  exact Calls.fn (s := s) (hgn ▸ seq_ni f) hf (by rw [e']) (by rw [hb]; rfl) (by rw [e']; rfl) E

end ThreadRules.LL
