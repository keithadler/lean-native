import LeanNative.Proofs.Countdown.Arithmetic

namespace LeanNative.Countdown.Arithmetic.Tests

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

private def captured : List Chunk :=
  [⟨.add, "v7_9", .reg "v1_1", .reg "v6_8"⟩,
   ⟨.shl "t10", "t11", .reg "v7_9", .lit 3⟩,
   ⟨.shl "t12", "t13", .reg "t11", .lit 2⟩,
   ⟨.xor, "v10_14", .reg "v1_1", .reg "t13"⟩]

private def expected : WordExpr :=
  .xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2))

private def readStep (cs : List Chunk) :=
  recover "v1_1" "v6_8" "v5_7" cs (.reg "v10_14")

theorem captured_step : readStep captured = some expected := by decide +kernel

theorem captured_run (rc : RunCall) (st : ExecState) (a n : BitVec 64)
    (hs : lookupReg st "v1_1" = some (.bits .i64 a))
    (hw : lookupReg st "v6_8" = some (.bits .i64 n)) :
    ∃ out, execInstrsBy rc st (captured.flatMap Chunk.code) = .inr out ∧
      evalOperand out (.reg "v10_14") = .bits .i64 (expected.denote a n) ∧
      lookupReg out "v5_7" = lookupReg st "v5_7" ∧
      out.mem = st.mem ∧ out.globals = st.globals :=
  recover_ok rc (result := .reg "v10_14") (cs := captured) hs hw captured_step

theorem refused :
    readStep (captured.set 0 ⟨.add, "v5_7", .reg "v1_1", .reg "v6_8"⟩) = none ∧
    readStep (captured.set 1 ⟨.shl "v5_7", "t11", .reg "v7_9", .lit 3⟩) = none ∧
    readStep (captured.set 1 ⟨.shl "v7_9", "t11", .reg "v7_9", .lit 3⟩) = none ∧
    readStep (captured.set 1 ⟨.shl "t11", "t11", .reg "v7_9", .lit 3⟩) = none ∧
    readStep (captured.set 0 ⟨.add, "v7_9", .reg "t11", .reg "v6_8"⟩) = none ∧
    readStep (captured.set 2 ⟨.shl "t12", "t13", .reg "t11", .lit 3⟩) ≠ some expected := by
  decide +kernel

theorem order_and_mask :
    let cs : List Chunk :=
      [⟨.sub, "diff", .reg "a", .reg "b"⟩,
       ⟨.mul, "prod", .reg "diff", .lit 3⟩,
       ⟨.shl "mask", "out", .reg "prod", .lit 65⟩]
    let r := recover "a" "b" "q" cs (.reg "out")
    r = some (.shl (.mul (.sub .acc .pred) (.lit 3)) (.lit 65)) ∧
    r.map (WordExpr.denote 0 1) = some 0xfffffffffffffffa#64 := by decide +kernel

/-- A mask may read its previous value for the shift amount. The mask
register itself is unavailable to later arithmetic or as a result. -/
theorem mask_lifetime :
    let cs : List Chunk := [⟨.shl "b", "out", .reg "a", .reg "b"⟩]
    recover "a" "b" "q" cs (.reg "out") = some (.shl .acc .pred) ∧
    recover "a" "b" "q" cs (.reg "b") = none ∧
    recover "a" "b" "q" (cs ++ [⟨.add, "last", .reg "out", .reg "b"⟩]) (.reg "last") = none ∧
    recover "a" "b" "q" [] (.reg "missing") = none ∧
    recover "a" "b" "q" [] (.lit 42) = some (.lit 42) ∧
    recover "a" "b" "q" [] (.reg "a") = some .acc := by decide +kernel

end LeanNative.Countdown.Arithmetic.Tests
