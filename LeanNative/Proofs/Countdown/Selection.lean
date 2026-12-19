import LeanNative.Proofs.Countdown.Reconstruct
import LeanNative.Proofs.Countdown.Binding
import LeanNative.Backend.ExtAttrs

/-! Diagnostic only. One original AST is the fallback and the reference
for replay. No entry point in the driver calls these definitions. -/
namespace LeanNative.Countdown.Selection

open LeanNative.Backend.TargetIR LeanNative.IR LeanNative.Backend LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Continuation

/-- Select the checked AST for printing. Any failed check keeps stock. -/
def choose (src : LNIR0.Module) (stock candidate : LLVMModule) (sym : GlobalSym)
    (eligible : Bool) (step : WordExpr) : LLVMModule :=
  if (reconstruct src stock candidate sym eligible step).isSome &&
      (LLVMLower.verifyModuleRoundtrip candidate).isSome then candidate else stock

theorem refusal (src : LNIR0.Module) (stock candidate : LLVMModule) (sym : GlobalSym)
    (eligible : Bool) (step : WordExpr)
    (bad : reconstruct src stock candidate sym eligible step = none) :
    PP.ppModule (choose src stock candidate sym eligible step) = PP.ppModule stock := by
  simp [choose, bad]

theorem changed (src : LNIR0.Module) (stock candidate : LLVMModule) (sym : GlobalSym)
    (eligible : Bool) (step : WordExpr)
    (diff : choose src stock candidate sym eligible step ≠ stock) :
    choose src stock candidate sym eligible step = candidate ∧
    (LLVMLower.verifyModuleRoundtrip candidate).isSome = true ∧
    ∃ w, certify src stock candidate sym eligible step w = true := by
  unfold choose at diff ⊢
  split
  · rename_i h
    obtain ⟨somePlan, roundtrip⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp somePlan
    exact ⟨rfl, roundtrip, w, reconstruct_sound hw⟩
  · rename_i h; rw [ite_eq_right h] at diff; exact False.elim (diff rfl)

/-- Recompute lowering from the same retained module used for source replay.
The caller supplies the pinned environments, a trusted original stock module
and ABI eligibility. No candidate, symbol spelling or step can be supplied.
Rejection keeps the stock AST and rolls back any diagnostic proof. -/
def selectCaptured (original : Lean.Environment) (thm root : Lean.Name)
    (table : BeforeLowering.Table) (retained : LNIR0.Module) (stock : LLVMModule)
    (eligible : Bool) (pkgPfx : String := "") : Lean.MetaM LLVMModule := do
  unless eligible do return stock
  let some lowered := (LLVMLower.lowerModuleChecked retained .x86_64).bind
      (ExtAttrs.verifyAnnotatedExtAttrs? .x86_64) | return stock
  unless lowered = stock do return stock
  let sym := LCNFIngest.mangleDeclName pkgPfx root
  let saved ← Lean.saveState
  try
    let step ← Binding.replayCaptured original thm root table retained pkgPfx
    let (candidate, none) := CountdownSplice.splice stock sym eligible step
      | throwError "countdown: refused splice"
    let output := choose retained stock candidate sym eligible step
    if output = stock then throwError "countdown: refused plan"
    return output
  catch ex =>
    saved.restore
    if ex.isInterrupt then throw ex
    return stock

end LeanNative.Countdown.Selection
