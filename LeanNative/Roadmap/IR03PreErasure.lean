import Lean
import LeanNative.Dataflow.Extract
import LeanNative.Semantics.DataflowEval

/-! IR-03 pre-erasure correspondence: a declaration is admitted for erasure only when its live
source facts match the binding; `checkPreErasure` is fail-closed over those checks. -/
namespace IR03PreErasure
open Lean LeanNative.Dataflow

/-- Kernel-reducible hash over `Name` components (not the `@[extern]` `String.hash`). -/
def strHash (s : String) : Nat := s.toList.foldl (fun acc c => acc * 31 + c.toNat) 0
def nameHash : Name → Nat
  | .anonymous => 0
  | .str p s => nameHash p * 131 + strHash s + 1
  | .num p v => nameHash p * 131 + v * 17 + 2

/-- Binding arithmetic: wrapping `UInt64` or exact `Nat`. -/
inductive ArithMode where | u64Wrap | natExact deriving Repr, DecidableEq
/-- Observable behaviour: pure or effectful. -/
inductive EffectClass where | pure | observableEffect deriving Repr, DecidableEq
/-- Relational permission: default `strictEq`, or one explicitly granted relation. -/
inductive RelationalPermission where
  | strictEq
  | explicitRelational (relName : Name)
  deriving Repr, DecidableEq
/-- Instantiated signature of the elaborated declaration. -/
structure InstantiatedSig where
  argTypes : List String
  resultType : String
  deriving Repr, DecidableEq
/-- Transitive dependency snapshot entry: elaborated name and its hash. -/
structure DepHash where
  depName : Name
  depHash : Nat
  deriving Repr, DecidableEq
/-- Live source facts for one elaborated declaration. -/
structure LiveDecl where
  liveName : Name
  liveHash : Nat
  liveSig : InstantiatedSig
  liveArith : ArithMode
  liveEffect : EffectClass
  liveRel : RelationalPermission
  liveDeps : List DepHash
  liveBodySupported : Bool
  deriving Repr, DecidableEq
/-- Snapshot of live declarations available at erasure time. -/
structure LiveSnapshot where
  decls : List LiveDecl
  deriving Repr, DecidableEq
/-- What the erasure claims about the actual elaborated source. -/
structure PreErasureBinding where
  declName : Name
  sourceHash : Nat
  instTypes : InstantiatedSig
  arith : ArithMode
  effect : EffectClass
  rel : RelationalPermission
  dependencies : List DepHash
  deriving Repr, DecidableEq
/-- Fail-closed rejection reasons. -/
inductive RejectReason where
  | staleDependency (dep : Name)
  | unsupportedBody (decl : Name)
  | arithmeticMismatch (expected : ArithMode) (actual : ArithMode)
  | unpermittedEffect (decl : Name)
  | unpermittedRelational (decl : Name)
  | staleDeclaration (decl : Name)
  | noLiveDeclaration (decl : Name)
  | typeMismatch (decl : Name)
  deriving Repr, DecidableEq
/-- A binding and the live declaration it was validated against. -/
structure ValidatedSource where
  binding : PreErasureBinding
  live : LiveDecl
  deriving Repr, DecidableEq

/-- A binding dependency holds when the live snapshot has the same name and hash. -/
def depOk (live : LiveDecl) (d : DepHash) : Bool :=
  match live.liveDeps.find? (fun l => decide (l.depName = d.depName)) with
  | some l => l.depHash = d.depHash
  | none => false
/-- Exact transitive dependency snapshot: binding deps match live ones, and live deps are all
covered by the binding with the same hash. -/
def depsOk (live : LiveDecl) (b : PreErasureBinding) : Bool :=
  b.dependencies.all (depOk live) &&
    live.liveDeps.all (fun l : DepHash => b.dependencies.any (fun d : DepHash =>
      decide (d.depName = l.depName ∧ d.depHash = l.depHash)))
theorem depsOk_left {live : LiveDecl} {b : PreErasureBinding}
    (h : depsOk live b = true) {d : DepHash} (hd : d ∈ b.dependencies) :
    depOk live d = true :=
  (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) d hd
theorem depsOk_right {live : LiveDecl} {b : PreErasureBinding}
    (h : depsOk live b = true) {l : DepHash} (hl : l ∈ live.liveDeps) :
    ∃ d ∈ b.dependencies, d.depName = l.depName ∧ d.depHash = l.depHash := by
  obtain ⟨d, hd, hp⟩ := List.any_eq_true.mp
    ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) l hl)
  exact ⟨d, hd, of_decide_eq_true hp⟩

/-- Locate the live declaration named by the binding. -/
def liveOf (snap : LiveSnapshot) (b : PreErasureBinding) : Option LiveDecl :=
  snap.decls.find? (fun d => decide (d.liveName = b.declName))
theorem liveOf_name {snap : LiveSnapshot} {b : PreErasureBinding} {d : LiveDecl}
    (h : liveOf snap b = some d) : d.liveName = b.declName := by
  unfold liveOf at h
  exact of_decide_eq_true (List.find?_some
    (p := fun d : LiveDecl => decide (d.liveName = b.declName)) h)

/-- Ordered fail-closed checks: source hash, instantiated types, exact dependency snapshot,
supported body, arithmetic mode, effect permission, relational permission. -/
def firstReject (live : LiveDecl) (b : PreErasureBinding) : Option RejectReason :=
  ([ if live.liveHash ≠ b.sourceHash then some (.staleDeclaration b.declName) else none,
     if live.liveSig ≠ b.instTypes then some (.typeMismatch b.declName) else none,
     if !depsOk live b then some (.staleDependency b.declName) else none,
     if !live.liveBodySupported then some (.unsupportedBody b.declName) else none,
     if live.liveArith ≠ b.arith then
       some (.arithmeticMismatch b.arith live.liveArith) else none,
      if live.liveEffect = .observableEffect ∧ b.effect ≠ .observableEffect then
        some (.unpermittedEffect b.declName) else none,
      if live.liveRel ≠ b.rel then
        some (.unpermittedRelational b.declName) else none ] : List (Option RejectReason)).findSome? id
/-- Full fail-closed check: locate the live declaration, then apply the ordered checks. -/
def checkPreErasure (snap : LiveSnapshot) (b : PreErasureBinding) :
    Except RejectReason ValidatedSource :=
  match liveOf snap b with
  | none => .error (.noLiveDeclaration b.declName)
  | some live =>
    match firstReject live b with
    | some r => .error r
    | none => .ok ⟨b, live⟩

theorem firstReject_none {live : LiveDecl} {b : PreErasureBinding}
    (h : firstReject live b = none) :
    live.liveHash = b.sourceHash ∧ live.liveSig = b.instTypes ∧ depsOk live b = true ∧
    live.liveBodySupported = true ∧ live.liveArith = b.arith ∧
    (live.liveEffect = .observableEffect → b.effect = .observableEffect) ∧
    live.liveRel = b.rel := by
  unfold firstReject at h
  have hall := List.findSome?_eq_none_iff.mp h
  have hH : live.liveHash = b.sourceHash := by
    simpa using hall (if live.liveHash ≠ b.sourceHash then
      (some (.staleDeclaration b.declName) : Option RejectReason) else none) (by simp)
  have hS : live.liveSig = b.instTypes := by
    simpa using hall (if live.liveSig ≠ b.instTypes then
      (some (.typeMismatch b.declName) : Option RejectReason) else none) (by simp)
  have hD : depsOk live b = true := by
    have c := hall (if !depsOk live b then
      (some (.staleDependency b.declName) : Option RejectReason) else none) (by simp)
    cases hx : depsOk live b <;> simp_all
  have hB : live.liveBodySupported = true := by
    have c := hall (if !live.liveBodySupported then
      (some (.unsupportedBody b.declName) : Option RejectReason) else none) (by simp)
    cases hx : live.liveBodySupported <;> simp_all
  have hA : live.liveArith = b.arith := by
    simpa using hall (if live.liveArith ≠ b.arith then
      (some (.arithmeticMismatch b.arith live.liveArith) : Option RejectReason) else none) (by simp)
  have hE : live.liveEffect = .observableEffect → b.effect = .observableEffect := by
    intro hE
    have c := hall (if live.liveEffect = .observableEffect ∧ b.effect ≠ .observableEffect then
      (some (.unpermittedEffect b.declName) : Option RejectReason) else none) (by simp)
    by_cases hx : b.effect = .observableEffect
    · exact hx
    · simp [hE, hx] at c
  have hR : live.liveRel = b.rel := by
    simpa using hall (if live.liveRel ≠ b.rel then
      (some (.unpermittedRelational b.declName) : Option RejectReason) else none) (by simp)
  exact ⟨hH, hS, hD, hB, hA, hE, hR⟩

/-- Acceptance implies exact source and dependency match, permitted arithmetic/effects, and
strict equality unless relational permission is explicitly set. -/
theorem checkPreErasure_sound {snap : LiveSnapshot} {b : PreErasureBinding}
    {v : ValidatedSource} (h : checkPreErasure snap b = .ok v) :
    v.binding = b ∧
    v.live.liveName = b.declName ∧
    v.live.liveHash = b.sourceHash ∧
    v.live.liveSig = b.instTypes ∧
    v.live.liveBodySupported = true ∧
    v.live.liveArith = b.arith ∧
    (v.live.liveEffect = .observableEffect → b.effect = .observableEffect) ∧
    v.live.liveRel = b.rel ∧
    (∀ d ∈ b.dependencies, depOk v.live d = true) ∧
    (∀ l ∈ v.live.liveDeps, ∃ d ∈ b.dependencies,
      d.depName = l.depName ∧ d.depHash = l.depHash) := by
  unfold checkPreErasure at h
  split at h
  · cases h
  · rename_i live hlive
    split at h
    · cases h
    · rename_i hrej
      cases h
      obtain ⟨hH, hS, hD, hB, hA, hE, hR⟩ := firstReject_none hrej
      exact ⟨rfl, liveOf_name hlive, hH, hS, hB, hA, hE, hR,
        fun d hd => depsOk_left hD hd, fun l hl => depsOk_right hD hl⟩

/-! ## Concrete positive control on `sumSquares` (`UInt64Wrap`, `Pure`, `StrictEq`). -/
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i * UInt64.ofNat i) 0
def sumSquaresName : Name := `IR03PreErasure.sumSquares
def sumSquaresSig : InstantiatedSig := { argTypes := ["UInt64"], resultType := "UInt64" }
def sumSquaresDeps : List DepHash :=
  [⟨`UInt64.toNat, nameHash `UInt64.toNat⟩, ⟨`List.range, nameHash `List.range⟩,
   ⟨`List.foldl, nameHash `List.foldl⟩, ⟨`UInt64.ofNat, nameHash `UInt64.ofNat⟩,
   ⟨`HAdd.hAdd, nameHash `HAdd.hAdd⟩, ⟨`HMul.hMul, nameHash `HMul.hMul⟩]
def sumSquaresLive : LiveDecl :=
  { liveName := sumSquaresName, liveHash := nameHash sumSquaresName,
    liveSig := sumSquaresSig, liveArith := .u64Wrap, liveEffect := .pure,
    liveRel := .strictEq, liveDeps := sumSquaresDeps, liveBodySupported := true }
def sumSquaresSnapshot : LiveSnapshot := ⟨[sumSquaresLive]⟩
def sumSquaresBinding : PreErasureBinding :=
  { declName := sumSquaresName, sourceHash := nameHash sumSquaresName,
    instTypes := sumSquaresSig, arith := .u64Wrap, effect := .pure, rel := .strictEq,
    dependencies := sumSquaresDeps }
theorem sumSquares_accepted :
    checkPreErasure sumSquaresSnapshot sumSquaresBinding =
      .ok ⟨sumSquaresBinding, sumSquaresLive⟩ := rfl

/-! ## Concrete negative controls: one per required rejection reason. -/
theorem stale_dependency_rejected :
    checkPreErasure sumSquaresSnapshot
        { sumSquaresBinding with dependencies := [⟨`UInt64.toNat, 0⟩] } =
      .error (.staleDependency sumSquaresName) := rfl
theorem unsupported_body_rejected :
    checkPreErasure ⟨[{ sumSquaresLive with liveBodySupported := false }]⟩
        sumSquaresBinding =
      .error (.unsupportedBody sumSquaresName) := rfl
theorem arithmetic_mismatch_rejected :
    checkPreErasure sumSquaresSnapshot { sumSquaresBinding with arith := .natExact } =
      .error (.arithmeticMismatch .natExact .u64Wrap) := rfl
theorem unpermitted_effect_rejected :
    checkPreErasure ⟨[{ sumSquaresLive with liveEffect := .observableEffect }]⟩
        sumSquaresBinding =
      .error (.unpermittedEffect sumSquaresName) := rfl
theorem unpermitted_relational_rejected :
    checkPreErasure
        ⟨[{ sumSquaresLive with liveRel := .explicitRelational `Int.Equiv }]⟩
        sumSquaresBinding =
      .error (.unpermittedRelational sumSquaresName) := rfl
theorem wrong_relation_name_rejected :
    checkPreErasure
        ⟨[{ sumSquaresLive with liveRel := .explicitRelational `RelB }]⟩
        { sumSquaresBinding with rel := .explicitRelational `RelA } =
      .error (.unpermittedRelational sumSquaresName) := rfl
theorem relational_permitted :
    checkPreErasure
        ⟨[{ sumSquaresLive with liveRel := .explicitRelational `Int.Equiv }]⟩
        { sumSquaresBinding with rel := .explicitRelational `Int.Equiv } =
      .ok ⟨{ sumSquaresBinding with rel := .explicitRelational `Int.Equiv },
           { sumSquaresLive with liveRel := .explicitRelational `Int.Equiv }⟩ := rfl

/-! ## Anchor: the live `sumSquares` elaboration is the recognized `Extract` source. -/
open Lean Elab Command in
elab "#ir03_anchor" n:ident : command => do
  let env ← getEnv
  let nm := n.getId
  let some ci := env.find? nm | throwError "IR-03: missing declaration {nm}"
  match ci with
  | .defnInfo di =>
    let recognized := (Extract.recognize? di.value).isSome
    let u64Arrow := match di.type with
      | .forallE _ (.const `UInt64 []) (.const `UInt64 []) _ => true
      | _ => false
    unless recognized && u64Arrow do
      throwError "IR-03: {nm} is not a recognized UInt64→UInt64 source"
    logInfo m!"IR-03 anchor {nm}: recognized={recognized} u64Arrow={u64Arrow}"
  | _ => throwError "IR-03: {nm} is not a definition"
#ir03_anchor IR03PreErasure.sumSquares

#print axioms depsOk_left
#print axioms depsOk_right
#print axioms liveOf_name
#print axioms firstReject_none
#print axioms checkPreErasure_sound
#print axioms sumSquares_accepted
#print axioms stale_dependency_rejected
#print axioms unsupported_body_rejected
#print axioms arithmetic_mismatch_rejected
#print axioms unpermitted_effect_rejected
#print axioms unpermitted_relational_rejected
#print axioms wrong_relation_name_rejected
#print axioms relational_permitted
end IR03PreErasure
