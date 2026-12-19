import LeanNative.Proofs.Countdown.Certificate

/-! Untrusted witness extraction from the original LLVM function. The
extractor only supplies names and arithmetic. Acceptance independently
replays all instructions and checks both modules. -/
namespace LeanNative.Countdown.Continuation

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Arithmetic

private def operand : Operand → Option Arg
  | .reg x => some (.reg x)
  | .constInt .i64 v => some (.lit v.toNat.toUInt64)
  | _ => none

private def chunk (k : Kind) (dst : RegName) (x y : Operand) : Option Chunk := do
  return ⟨k, dst, ← operand x, ← operand y⟩

private def chunks : List LLVMInstr → Option (List Chunk)
  | [] => some []
  | .add d .none .i64 x y :: rest => do return (← chunk .add d x y) :: (← chunks rest)
  | .sub d .none .i64 x y :: rest => do return (← chunk .sub d x y) :: (← chunks rest)
  | .mul d .none .i64 x y :: rest => do return (← chunk .mul d x y) :: (← chunks rest)
  | .xor d .i64 x y :: rest => do return (← chunk .xor d x y) :: (← chunks rest)
  | .and_ m .i64 y _ :: .shl d .none .i64 x _ :: rest => do
    return (← chunk (.shl m) d x y) :: (← chunks rest)
  | _ => none

private def propose (slow : LLVMFn) : Option Plan := do
  let [ptr, seed] := slow.params | none
  let [entry, _, b1, b2, _] := slow.blocks | none
  let [.call (some zero) .., .call (some equal) .., .icmp t ..] := entry.body | none
  let [.icmp z ..] := b1.body | none
  let .call (some one) .. :: .call (some pred) .. :: _ :: .call (some word) .. :: rest :=
    b2.body | none
  let some (.call (some dst) _ _ [_, (_, result)] ..) := rest.getLast? | none
  return ⟨ptr, seed, ⟨zero, equal, one, pred, word⟩, t, z, dst,
    ← chunks rest.dropLast, ← operand result⟩

def reconstruct (src : LNIR0.Module) (orig out : LLVMModule) (sym : GlobalSym)
    (eligible : Bool) (step : WordExpr) : Option Plan :=
  match CountdownSplice.selected orig sym with
  | none => none
  | some slow =>
    match CountdownSlow.validate slow step with
    | .error _ => none
    | .ok () =>
      match propose slow with
      | none => none
      | some w => if certify src orig out sym eligible step w then some w else none

theorem reconstruct_sound {src : LNIR0.Module} {orig out : LLVMModule} {sym : GlobalSym}
    {eligible : Bool} {step : WordExpr} {w : Plan}
    (ok : reconstruct src orig out sym eligible step = some w) :
    certify src orig out sym eligible step w = true := by
  unfold reconstruct at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  assumption

end LeanNative.Countdown.Continuation
