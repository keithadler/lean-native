import LeanNative.Proofs.Dataflow.LowerProofs

namespace LeanNative.Dataflow
open IR IR.LNIR0 Semantics

private def paramLoop (b : VarId) : Code :=
  match squareBodyParam b 0 with
  | .jp _ _ body _ => body
  | c => c

private def params (b : VarId) : List Param :=
  [⟨b+1, "i", .scalar .i64, false⟩, ⟨b+2, "acc", .scalar .i64, false⟩]

private theorem clampWord (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem literalWord (x : UInt64) : evalLit (.word .i64 x.toBitVec) = word x := by
  simp [evalLit, word, clampWord]

private theorem addWord (x y : UInt64) :
    evalPrimOp (.add .i64) [word x, word y] {} = some (word (x+y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec + y.toBitVec))) = _
  rw [clampWord]; rfl

private theorem mulWord (x : UInt64) :
    evalPrimOp (.mul .i64) [word x, word x] {} = some (word (x*x)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec * x.toBitVec))) = _
  rw [clampWord]; rfl

private theorem fresh (b j : Nat) : (b + (j+1) == b) = false := by
  simp only [beq_eq_false_iff_ne]; omega

attribute [local simp] fresh

-- Every local is a distinct positive offset. In particular the captured bound
-- survives both parameter bindings and is read from the third environment slot.
private theorem loopParamSound (b : VarId) (n : UInt64) (i len : Nat) (z : UInt64)
    (bound : i + len = n.toNat) :
    OmniEval {} [(b+2,word z),(b+1,word (UInt64.ofNat i)),(b,word n)]
      [.mk 0 (params b) [(b,word n)] [] (paramLoop b)] {} (paramLoop b)
      (returns ((List.range' i len).foldl squareStep z)) := by
  induction len generalizing i z
  all_goals
    have small : i < UInt64.size := by have := n.toNat_lt_size; omega
    have test : evalGuard (.wordUlt .i64 (b+1) b)
        [(b+2,word z),(b+1,word (UInt64.ofNat i)),(b,word n)] {} =
        some (decide (i < n.toNat)) := by
      simp [evalGuard, VarEnv.lookup?, List.find?, word, clampWord, BitVec.ult]
      exact ⟨rfl, by rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 from small)]⟩
  case zero =>
    rw [show decide (i < n.toNat) = false by simp; omega] at test
    exact .guardFalse test (.ret (v := word z) (by simp [VarEnv.lookup?, List.find?]) rfl ⟨rfl,rfl⟩)
  case succ k ih =>
    rw [show decide (i < n.toNat) = true by simp; omega] at test
    refine .guardTrue test (.letOp ?_ (mulWord (UInt64.ofNat i))
      (.letOp ?_ (addWord z (UInt64.ofNat i * UInt64.ofNat i)) (.letLit ?_)))
    · simp [List.mapM_cons, VarEnv.lookup?, List.find?]
    · simp [List.mapM_cons, VarEnv.lookup?, VarEnv.bind, List.find?]
    rw [literalWord]
    refine .letOp ?_ (addWord (UInt64.ofNat i) 1) ?_
    · simp [List.mapM_cons, VarEnv.lookup?, VarEnv.bind, List.find?]
    rw [List.range'_succ, List.foldl_cons]
    have next := ih (i+1) (squareStep z i) (by omega)
    rw [UInt64.ofNat_add] at next
    refine .jmp (argVals := [word (UInt64.ofNat i + 1), word (squareStep z i)]) ?_ rfl ?_ next
    · simp [List.mapM_cons, VarEnv.lookup?, VarEnv.bind, List.find?, squareStep]
    · simp [bindParamList, params, VarEnv.bind]

theorem squareBodyParamSound (b : VarId) (n z : UInt64) :
    OmniEval {} [(b,word n)] [] {} (squareBodyParam b z)
      (returns ((List.range n.toNat).foldl squareStep z)) := by
  refine OmniEval.jp (.letLit (.letLit ?_))
  rw [literalWord, literalWord, List.range_eq_range']
  refine .jmp (argVals := [word 0, word z]) ?_ rfl ?_
    (loopParamSound b n 0 n.toNat z (Nat.zero_add _))
  · simp [List.mapM_cons, VarEnv.lookup?, VarEnv.bind, List.find?]
  · simp [bindParamList, VarEnv.bind, Nat.add_assoc]

end LeanNative.Dataflow
