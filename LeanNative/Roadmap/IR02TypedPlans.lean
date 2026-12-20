import LeanNative.Dataflow.Syntax
import LeanNative.Semantics.DataflowEval

namespace IR02TypedPlans

open LeanNative.Dataflow

abbrev Slice (α : Type) := List α

inductive SExp where
  | lit : UInt64 → SExp
  | fn1 : ScalarFn1 → SExp
  | bin : ReduceOp → SExp → SExp → SExp

def evalSExp : SExp → UInt64 → UInt64
  | .lit c, _ => c
  | .fn1 f, x => f.eval x
  | .bin op a b, x => op.eval (evalSExp a x) (evalSExp b x)

inductive TVal where
  | scalar : UInt64 → TVal
  | slice : Slice UInt64 → TVal
  | prod : TVal → TVal → TVal

inductive TypedPlan where
  | input
  | pure : SExp → TypedPlan
  | map : SExp → TypedPlan → TypedPlan
  | orderedFold : ReduceOp → UInt64 → TypedPlan → TypedPlan
  | scan : ReduceOp → UInt64 → TypedPlan → TypedPlan
  | let_ : TypedPlan → TypedPlan → TypedPlan

def sliceMap (e : SExp) (xs : Slice UInt64) : Slice UInt64 :=
  xs.map (evalSExp e)

def orderedFold (op : ReduceOp) (z : UInt64) (xs : Slice UInt64) : UInt64 :=
  xs.foldl op.eval z

def scan (op : ReduceOp) (z : UInt64) (xs : Slice UInt64) : Slice UInt64 :=
  xs.scanl op.eval z

def evalTyped : TypedPlan → TVal → TVal
  | .input, v => v
  | .pure e, .scalar x => .scalar (evalSExp e x)
  | .map e p, v =>
    match evalTyped p v with
    | .slice xs => .slice (sliceMap e xs)
    | other => other
  | .orderedFold op z p, v =>
    match evalTyped p v with
    | .slice xs => .scalar (orderedFold op z xs)
    | other => other
  | .scan op z p, v =>
    match evalTyped p v with
    | .slice xs => .slice (scan op z xs)
    | other => other
  | .let_ p q, v => evalTyped q (evalTyped p v)
  | .pure _, v => v

def inputRange (n : UInt64) : Slice UInt64 :=
  (List.range n.toNat).map UInt64.ofNat

def fromLegacy : DataflowPlan → Option TypedPlan
  | .rangeMap _ f => some (.map (.fn1 f) .input)
  | .rangeReduce _ z op => some (.orderedFold op z (.map (.fn1 .index) .input))
  | .fusedMapReduce _ z f op => some (.orderedFold op z (.map (.fn1 f) .input))
  | .zipMapReduce _ z l r zip op =>
    some (.orderedFold op z (.map (.bin zip (.fn1 l) (.fn1 r)) .input))
  | .prefixScan _ z op => some (.scan op z (.map (.fn1 .index) .input))
  | .taskPair _ _ => none
  | .seqLoopFallback _ _ _ => none

def resultOf : TVal → Option Result
  | .scalar x => some (.scalar x)
  | .slice xs => some (.vector xs)
  | .prod a b =>
    match resultOf a, resultOf b with
    | some ra, some rb => some (.pair ra rb)
    | _, _ => none

def planN : DataflowPlan → UInt64
  | .rangeMap n _ => n
  | .rangeReduce n _ _ => n
  | .fusedMapReduce n _ _ _ => n
  | .zipMapReduce n _ _ _ _ _ => n
  | .prefixScan n _ _ => n
  | .taskPair a _ => planN a
  | .seqLoopFallback n _ _ => n

theorem slice_append_map (e : SExp) (xs ys : Slice UInt64) :
    sliceMap e (xs ++ ys) = sliceMap e xs ++ sliceMap e ys := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    show evalSExp e _ :: sliceMap e (xs ++ ys) = _
    rw [ih]
    rfl

theorem slice_append_orderedFold (op : ReduceOp) (z : UInt64) (xs ys : Slice UInt64) :
    orderedFold op z (xs ++ ys) = orderedFold op (orderedFold op z xs) ys := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    show orderedFold op (op.eval z x) (xs ++ ys) = _
    rw [ih]
    rfl

private theorem map_index (xs : List Nat) :
    xs.map (ScalarFn1.index.eval ∘ UInt64.ofNat) = xs.map UInt64.ofNat := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ScalarFn1.eval, ih]

private theorem fold_comp (g : UInt64 → UInt64) (op : ReduceOp) (z : UInt64) (xs : List Nat) :
    orderedFold op z (xs.map (g ∘ UInt64.ofNat)) =
      xs.foldl (fun a i => op.eval a (g (UInt64.ofNat i))) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    show orderedFold op (op.eval z (g (UInt64.ofNat x))) (xs.map (g ∘ UInt64.ofNat)) = _
    rw [ih]
    rfl

private theorem eval_rangeMap (n : UInt64) (f : ScalarFn1) :
    evalTyped (.map (.fn1 f) .input) (.slice (inputRange n)) =
      .slice ((List.range n.toNat).map (f.eval ∘ UInt64.ofNat)) := by
  simp [evalTyped, inputRange, sliceMap, evalSExp]

private theorem eval_fold (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) :
    evalTyped (.orderedFold op z (.map (.fn1 f) .input)) (.slice (inputRange n)) =
      .scalar ((List.range n.toNat).foldl (fun a i => op.eval a (f.eval (UInt64.ofNat i))) z) := by
  simp [evalTyped, inputRange, sliceMap, evalSExp, fold_comp]

private theorem eval_zip (n z : UInt64) (l r : ScalarFn1) (zip op : ReduceOp) :
    evalTyped (.orderedFold op z (.map (.bin zip (.fn1 l) (.fn1 r)) .input))
        (.slice (inputRange n)) =
      .scalar ((List.range n.toNat).foldl (fun a i =>
        op.eval a (zip.eval (l.eval (UInt64.ofNat i)) (r.eval (UInt64.ofNat i)))) z) := by
  simp [evalTyped, inputRange, sliceMap, evalSExp, fold_comp]

private theorem eval_scan (n z : UInt64) (op : ReduceOp) :
    evalTyped (.scan op z (.map (.fn1 .index) .input)) (.slice (inputRange n)) =
      .slice (((List.range n.toNat).map UInt64.ofNat).scanl op.eval z) := by
  simp [evalTyped, inputRange, sliceMap, evalSExp, scan, map_index]

theorem fromLegacy_sound (p : DataflowPlan) (tp : TypedPlan)
    (h : fromLegacy p = some tp) :
    resultOf (evalTyped tp (.slice (inputRange (planN p)))) = some (evalPlan p) := by
  cases p with
  | rangeMap n f =>
    cases h
    simp [planN, eval_rangeMap, resultOf, evalPlan]
  | rangeReduce n z op =>
    cases h
    simp [planN, eval_fold, resultOf, evalPlan, fusedMapReduce, ScalarFn1.eval]
  | fusedMapReduce n z f op =>
    cases h
    simp [planN, eval_fold, resultOf, evalPlan, fusedMapReduce]
  | zipMapReduce n z l r zip op =>
    cases h
    simp [planN, eval_zip, resultOf, evalPlan]
  | prefixScan n z op =>
    cases h
    simp [planN, eval_scan, resultOf, evalPlan]
  | taskPair _ _ => simp [fromLegacy] at h
  | seqLoopFallback _ _ _ => simp [fromLegacy] at h

theorem scan_last_eq_orderedFold (op : ReduceOp) (z : UInt64) (xs : Slice UInt64)
    (hne : xs ≠ []) :
    (scan op z xs).getLast (by
      cases xs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [scan, List.scanl]) = orderedFold op z xs := by
  induction xs generalizing z with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa [scan, orderedFold, List.scanl, List.foldl] using ih (op.eval z x) (by simp)

def u64s (n : Nat) : Slice UInt64 := (List.range n).map UInt64.ofNat

theorem slice_append_map_lengths (e : SExp) :
    sliceMap e (u64s 0 ++ u64s 3) = sliceMap e (u64s 0) ++ sliceMap e (u64s 3) ∧
    sliceMap e (u64s 1 ++ u64s 4) = sliceMap e (u64s 1) ++ sliceMap e (u64s 4) ∧
    sliceMap e (u64s 2 ++ u64s 5) = sliceMap e (u64s 2) ++ sliceMap e (u64s 5) ∧
    sliceMap e (u64s 7 ++ u64s 10) = sliceMap e (u64s 7) ++ sliceMap e (u64s 10) ∧
    sliceMap e (u64s 13 ++ u64s 16) = sliceMap e (u64s 13) ++ sliceMap e (u64s 16) :=
  ⟨slice_append_map _ _ _, slice_append_map _ _ _, slice_append_map _ _ _,
    slice_append_map _ _ _, slice_append_map _ _ _⟩

theorem slice_append_orderedFold_lengths (op : ReduceOp) (z : UInt64) :
    orderedFold op z (u64s 0 ++ u64s 3) = orderedFold op (orderedFold op z (u64s 0)) (u64s 3) ∧
    orderedFold op z (u64s 1 ++ u64s 4) = orderedFold op (orderedFold op z (u64s 1)) (u64s 4) ∧
    orderedFold op z (u64s 2 ++ u64s 5) = orderedFold op (orderedFold op z (u64s 2)) (u64s 5) ∧
    orderedFold op z (u64s 7 ++ u64s 10) = orderedFold op (orderedFold op z (u64s 7)) (u64s 10) ∧
    orderedFold op z (u64s 13 ++ u64s 16) =
      orderedFold op (orderedFold op z (u64s 13)) (u64s 16) :=
  ⟨slice_append_orderedFold _ _ _ _, slice_append_orderedFold _ _ _ _,
    slice_append_orderedFold _ _ _ _, slice_append_orderedFold _ _ _ _,
    slice_append_orderedFold _ _ _ _⟩

def unsupported : DataflowPlan := .seqLoopFallback 3 0 (fun a i => a + i)

theorem fromLegacy_unsupported : fromLegacy unsupported = none := rfl

#print axioms fromLegacy_sound
#print axioms scan_last_eq_orderedFold
#print axioms slice_append_map
#print axioms slice_append_orderedFold
#print axioms slice_append_map_lengths
#print axioms slice_append_orderedFold_lengths
#print axioms fromLegacy_unsupported
end IR02TypedPlans
