import LeanNative.Backend.LLVMLower
import LeanNative.Transform.NatCountdownSpec

/-!
# Countdown latch `llvm.loop.unroll.disable`

Human Spec Card
- repo: this worktree, branch `ir15/wave13-no-unroll-countdown`
- covered: `LLVMLower.latchPreds` / `applyLatchMarks`, `PP.loopMDSuffix`, `Parse.parseBrNoUnrollSuffix`
- proved (kernel, via `ppModule_roundtrip`): a `brNoUnroll` prints as `br label %L, !llvm.loop !0`
  and parses back, and the module suffix is the self-referential distinct node
  `!0 = distinct !{!0, !1}` / `!1 = !{!"llvm.loop.unroll.disable"}` only when some latch is marked
- executable: only the recursive `.jmp 0 [6, _]` inside the fast arm of a
  `NatCountdownSpec.guarded` latch is `brNoUnroll`; the entry edge `jmp [3, 1]` stays a plain `br`.
  An acyclic jp that merely mentions var 6, a raw i64 join outside the guard, and a second
  countdown `.jp 0` in the fallback arm get no metadata on that fallback latch
- outside-scope: this removes the 8.3% Zen 5 unroll regression (steady-state `hybrid` to parity
  with `lake-llvm`'s 3-cycle bound, while the same unroll stays a win on narrower cores). It does
  not produce `ab_gain_permille >= 14`. A 3-cycle chain cannot beat another 3-cycle chain.
-/

namespace LeanNative.Tests.CountdownNoUnroll

open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Backend
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.LLVMAst
open LeanNative.Transform.NatCountdownSpec

def plainDecl : Decl := {
  name := "plain_ret"
  params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .ret 0
}

/-- Scalar countdown: entry edge carries the unboxed counter (var 3); the backedge carries var 6. -/
def countdownDecl : Decl := {
  name := "l_runLoop"
  params := params "n" "acc"
  retTy := .scalar .i64
  recursive := true
  body := guarded (.ret 1) (.letOp 7 (.scalar .i64) (.bxor .i64) [1, 6] (.jmp 0 [6, 7]))
}

/-- Join whose entry operand is var `v`, body `loop k`. Not a guarded countdown. -/
def probe (v : VarId) (k : Code) : Decl := {
  name := "probe"
  params := [{ id := v, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .jp 0 words (loop k) (.jmp 0 [v, v])
}

def noUnrollBlocks (m : LLVMModule) : List LLVMBlock :=
  m.fns.flatMap fun fn => fn.blocks.filter fun b =>
    match b.term with
    | .brNoUnroll _ => true
    | _ => false

def hasPlainBr (m : LLVMModule) (lbl : String) : Bool :=
  m.fns.any fun fn => fn.blocks.any fun b =>
    match b.term with
    | .br l => l == lbl
    | _ => false

def hasNoUnrollBr (m : LLVMModule) (lbl : String) : Bool :=
  m.fns.any fun fn => fn.blocks.any fun b =>
    match b.term with
    | .brNoUnroll l => l == lbl
    | _ => false

def plainJpPreds (m : LLVMModule) : List LLVMBlock :=
  m.fns.flatMap fun fn => fn.blocks.filter fun b =>
    match b.term with
    | .br l => l == "jp0"
    | _ => false

def latchPredBlocks (m : LLVMModule) : List LLVMBlock :=
  m.fns.flatMap fun fn => fn.blocks.filter fun b =>
    match b.term with
    | .brNoUnroll l => l == "jp0"
    | _ => false

def hasSub (b : LLVMBlock) : Bool :=
  b.body.any fun i =>
    match i with
    | .sub .. => true
    | _ => false

def callsSym (b : LLVMBlock) (sym : String) : Bool :=
  b.body.any fun i =>
    match i with
    | .call _ _ s _ .. => s == sym
    | _ => false

def noLatchMeta (d : Decl) : Bool :=
  match lowerDeclChecked d .x86_64 with
  | some m =>
    (noUnrollBlocks m).length == 0 &&
    parseModule (PP.ppModule m) == some m &&
    ((PP.ppModule m).splitOn "!llvm.loop").length == 1
  | none => false

#guard (match lowerDeclChecked countdownDecl .x86_64 with
  | some m =>
    match latchPredBlocks m, plainJpPreds m with
    | [lb], [pb] =>
      hasSub lb &&
      callsSym pb "lean_native_rt_unbox" &&
      lb.label != pb.label &&
      hasNoUnrollBr m "jp0" &&
      hasPlainBr m "jp0" &&
      parseModule (PP.ppModule m) == some m &&
      ((PP.ppModule m).splitOn "!llvm.loop").length == 2 &&
      ((PP.ppModule m).splitOn "llvm.loop.unroll.disable").length == 2 &&
      ((PP.ppModule m).splitOn "!0 = distinct !{!0, !1}").length == 2
    | _, _ => false
  | none => false)

#guard noLatchMeta (probe 6 (.ret 6))
#guard noLatchMeta (probe 3 (.jmp 0 [6, 1]))

/-- Guarded countdown whose fallback arm is itself a jp 0 countdown.
Only the fast-arm join is watched. -/
def fallbackProbe : Decl := {
  name := "fallback"
  params := params "n" "acc"
  retTy := .scalar .i64
  recursive := true
  body := guarded (.jp 0 words (loop (.jmp 0 [6, 1])) (.jmp 0 [1, 1])) (.jmp 0 [6, 1])
}

def blockTerm (m : LLVMModule) (lbl : String) : Option Terminator :=
  (m.fns.flatMap (·.blocks)).find? (·.label == lbl) |>.map (·.term)

#guard (match lowerDeclChecked fallbackProbe .x86_64 with
  | some m =>
    blockTerm m "b5" == some (.brNoUnroll "jp0") &&
    blockTerm m "b7" == some (.br "jp1") &&
    (noUnrollBlocks m).length == 1 &&
    parseModule (PP.ppModule m) == some m &&
    ((PP.ppModule m).splitOn "!llvm.loop").length == 2
  | none => false)

#guard (match lowerDeclChecked plainDecl .x86_64 with
  | some m =>
    (noUnrollBlocks m).length == 0 &&
    parseModule (PP.ppModule m) == some m &&
    ((PP.ppModule m).splitOn "!llvm.loop").length == 1 &&
    ((PP.ppModule m).splitOn "llvm.loop.unroll.disable").length == 1
  | none => false)

end LeanNative.Tests.CountdownNoUnroll
