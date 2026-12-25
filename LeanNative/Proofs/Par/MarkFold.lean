import LeanNative.Proofs.Par.LL.Check
import LeanNative.Proofs.Par.Fold.Source
import LeanNative.Driver.ParRecognise

/-! # From the recognised source to the code

`foldTerm?` returns `F` only if the kernel accepts the source definition and `F.source` as equal; that is a check in
each build, not a theorem. From `F.source` on everything is proved: it has a meaning `g` (`Den`), and the
code computes `g`. -/

set_option autoImplicit false

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Replace

/-- What `markFold` accepts has a law, and its sequential loop computes the meaning of the written-back source. -/
theorem markFold_sound {d d' : Decl} {F : Fold} {p : Plan} (h : markFold d F = some (p, d')) :
    p = .fold F ∧ d' = { seqDecl d.name (.fold F) with recursive := true } ∧ F.Ok ∧
      ∃ g : ByteArray → (F.finish.width F.widths).T, Den [] F.source _ g ∧ ∀ b : ByteArray, b.size < 2 ^ 64 →
        ((Plan.fold F).finish.eval [] 0 ((seqK (.fold F)).run [.u64 (UInt64.ofNat b.size), .bytes b])).toNat =
          (F.finish.width F.widths).num (g b) := by
  unfold markFold at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    cases h
    have hF : F.Ok := Fold.ok_iff (by have := ok.2; simp only [Plan.ok, Bool.and_eq_true] at this; exact this.1.1.1)
    obtain ⟨g, h1, h2⟩ := Fold.source_den hF
    exact ⟨rfl, rfl, hF, g, h1, fun b hb => (fold_value ok.2 hb).trans (h2 b).symm⟩
  · cases h

open LL LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower in
/-- The finished LLVM module computes the meaning of the written-back source. -/
theorem fold_module_source {m : Module} {ll : LLVMModule} {f : String} {F : Fold} {W minN : Nat}
    (h : threadsOk m ll f (.fold F) W minN = true) :
    ∃ g : ByteArray → (F.finish.width F.widths).T, Den [] F.source _ g ∧
      ∀ {O : Oracle} (R : Runtime O) {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (_ : gl.lookup (startName f) = some a)
        (T : Threads O R.Room rtNames ll gl (startName f) a) {μ : ByteMem} {a' : Nat} {d : ByteArray} (_ : Arr μ a' d)
        (_ : LL.Heap μ) (_ : R.Room ((2 + T.cost) * W) μ),
        ∃ μ', μ'.allocs = μ.allocs ∧ LL.Keeps (fun _ => True) μ μ' ∧
          Gives ll O gl (retT (.fold F)) f [.ptr (BitVec.ofNat 64 a')] μ
            (.bits (intWidthOfScalar (scal (.fold F))) (BitVec.ofNat _ ((F.finish.width F.widths).num (g d)))) μ' := by
  have hp := (accepted h).plan
  have hF : F.Ok := Fold.ok_iff (by simp only [Plan.ok, Bool.and_eq_true] at hp; exact hp.1.1.1)
  obtain ⟨g, h1, h2⟩ := Fold.source_den hF
  refine ⟨g, h1, fun R _ _ ha T _ _ d hd hm hr => ?_⟩
  rw [h2 d]
  exact threads_ok_fold h R ha T hd hm hr

end ThreadRules
