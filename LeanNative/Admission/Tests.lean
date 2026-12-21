import LeanNative.Admission.Contract
import LeanNative.Admission.Adler32Bridge
import LeanNative.Admission.IR11Bridge

namespace LeanNative.Admission

/-- info: 'LeanNative.Admission.admitCandidate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admitCandidate_sound

/-- info: 'LeanNative.Admission.dispatchChecked_reject_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatchChecked_reject_counts
/-- info: 'LeanNative.Admission.dispatchChecked_accept_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatchChecked_accept_counts

/-- info: 'LeanNative.Admission.dispatchChecked_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dispatchChecked_accept_iff
/-- info: 'LeanNative.Admission.countdown_admit_dispatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms countdown_admit_dispatch_eq
/-- info: 'LeanNative.Admission.sumSquares_admit_dispatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumSquares_admit_dispatch_eq
/-- info: 'LeanNative.Admission.adler32_admit_dispatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adler32_admit_dispatch_eq
/-- info: 'LeanNative.Admission.adler32Client_eq_ir06_adler32Ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms adler32Client_eq_ir06_adler32Ref
/-- info: 'LeanNative.Admission.adler32Client_eq_ir06_summarize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adler32Client_eq_ir06_summarize
/-- info: 'LeanNative.Admission.adler32Client_eq_ir06_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adler32Client_eq_ir06_join

/-- info: 'LeanNative.Admission.maxSegmentSum_admit_dispatch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxSegmentSum_admit_dispatch_eq

/-- info: 'LeanNative.Admission.maxSegmentSumClient_eq_ir11_summarize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxSegmentSumClient_eq_ir11_summarize

/-- info: 'LeanNative.Admission.maxSegmentSumClient_eq_ir11_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxSegmentSumClient_eq_ir11_ref

/-- info: 'LeanNative.Admission.maxSegmentSumClient_eq_ir11_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxSegmentSumClient_eq_ir11_join

/-- info: 'LeanNative.Admission.maxSegmentSumClient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms maxSegmentSumClient_exact

namespace Controls

example (ctx : LiveContext) (c : Candidate) (bad : c.manifest.proposition ≠ ctx.expected.proposition) :
    ¬ Nonempty (CheckedProof (ClientLegalUnder ctx.opt) ctx c) := by
  rintro ⟨cp⟩
  exact bad (cp.hLegal rfl).1

/--
error: Application type mismatch: The argument
  True.intro
has type
  True
but is expected to have type
  ClientLegal ctx x✝
in the application
  { proofId := ctx.expected.proofId, hLegal := True.intro }
-/
#guard_msgs in
example : Verifier ClientLegal := fun ctx _ => .ok ⟨ctx.expected.proofId, True.intro⟩

def pins : ModulePins := ⟨"list", "uint"⟩

#guard allowlist pins .runLoop == []
#guard allowlist pins .maxSegmentSum == []
#guard !Guard.validFor .bytes .maxSegmentSum
#guard !Guard.validFor .scalar .maxSegmentSum
#guard !Guard.validFor .ints .adler32
#guard allowlist pins .adler32 == []
#guard Guard.validFor .scalar .adler32 == false
#guard allowlist pins .sumSquares == [
  ⟨`List.map, .csimp, `List.mapTR, some (`Init.Data.List.Basic, "list")⟩,
  ⟨`UInt64.ofNat, .externAttr, `lean_uint64_of_nat, some (`Init.Data.UInt.BasicAux, "uint")⟩,
  ⟨`UInt64.toNat, .externAttr, `lean_uint64_to_nat, some (`Init.Data.UInt.BasicAux, "uint")⟩]
#guard blake3Hex ByteArray.empty == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard digest blake3Hex "body" "body".toUTF8 == blake3Str "ln-admission-v1:4:body4:body"

def fixture (id : ClientId) : Candidate :=
  let linked := if id == .runLoop then some "image".toUTF8 else none
  let part := if id == .sumSquares then some "p".toUTF8 else none
  let body := "body".toUTF8
  let m : Identity := {
    schema := 1, checker := 1, client := id, source := "src", elaborated := "decl", wholeModule := "mod"
    deps := [⟨`helper, some "pin"⟩], attrs := allowlist pins id
    toolchain := "v4.36.0", clang := "c", lld := "l", shim := "s", resolution := "r"
    lto := "off", flags := "O2", triple := "x", features := "f"
    plan := "plan".toUTF8, schedule := "seq".toUTF8, domain := "domain".toUTF8
    ranges := part, seed := part, epoch := 2, proposition := "prop", proofId := "proof"
    abi := "abi", entry := "entry", route := "route"
    guard := match id with
      | .runLoop => .immediate
      | .sumSquares => .scalar
      | .adler32 => .bytes
      | .maxSegmentSum => .ints
    bodyHash := digest blake3Hex "body" body, linkedHash := linked.map (digest blake3Hex "linked") }
  ⟨m, none, "cert".toUTF8, ⟨body, linked, linked⟩⟩

-- Reference semantics intentionally work for every byte string: malformed
-- artifacts must reach postReplay rather than fail synthetic certificate replay.
def reference : Semantics
  | _, .countdown n acc => runLoop n acc
  | _, .scalar n => sumSquares n
  | _, .ints xs => maxSegmentSumClient xs
  | _, .bytes bs => adler32Client bs

def replay : Verifier (ClientLegalUnder reference) := fun ctx c =>
  if h : c.manifest.proposition = ctx.expected.proposition then
    if c.certificate == "cert".toUTF8 then .ok ⟨c.manifest.proofId, by
      intro he
      refine ⟨h, ?_⟩
      rw [he]
      cases ctx.expected.client with
      | runLoop => simp [reference]
      | sumSquares => simp [reference]
      | maxSegmentSum => intro xs _; simp [reference]
      | adler32 => intro bs _; simp [reference]⟩
    else .error (.proofInvalid .replayFailed)
  else .error (.proofInvalid .propositionMismatch)

def enter (id : ClientId) (verify : Verifier (ClientLegalUnder reference)) (c : Candidate) :=
  let e := (fixture id).manifest
  if id == .runLoop then admitCountdown e pins reference verify c
  else if id == .maxSegmentSum then admitMaxSegmentSum e pins reference verify c
  else if id == .adler32 then admitAdler32 e pins reference verify c
  else admitSumSquares e pins reference verify c

def check (id : ClientId) (c : Candidate) : Option Reject :=
  match enter id replay c with
  | .error r => some r
  | .ok _ => none

def wrongId : Verifier (ClientLegalUnder reference) := fun ctx c => do
  let cp ← replay ctx c
  return {cp with proofId := "wrong"}

def verifierControls (id : ClientId) : Bool :=
  let rejects := fun verify reason =>
    match enter id verify (fixture id) with
    | .error r => decide (r = .proofInvalid reason)
    | .ok _ => false
  rejects wrongId .proofIdentityMismatch &&
  rejects (fun _ _ => .error (.staleSource .sourceHash)) .replayFailed &&
  rejects (fun _ _ => .error (.proofInvalid .replayFailed)) .replayFailed &&
  rejects (fun _ _ => .error (.proofInvalid .propositionMismatch)) .propositionMismatch

#guard verifierControls .runLoop
#guard verifierControls .sumSquares
#guard verifierControls .adler32
#guard verifierControls .maxSegmentSum

open Reject in
def mutants (id : ClientId) : Bool := Id.run do
  let c := fixture id
  let m := c.manifest
  let a := c.artifact
  let bad := "bad".toUTF8
  let reject := fun (b : Identity) (r : Reject) => decide (check id {c with manifest := b} = some r)
  let localMap : Override := ⟨`List.map, .csimp, `other, none⟩
  let foreign : Override := ⟨`List.map, .csimp, `List.mapTR, some (`Init.Data.List.Basic, "bad")⟩
  let tests : List (Identity × Reject) := [
    ({m with schema := 0, checker := 0}, schemaOrCheckerVersionMismatch .schemaVersion),
    ({m with plan := bad, epoch := 1}, planBindingMismatch .canonicalPlan),
    ({m with abi := "", entry := ""}, abiOrResourceMismatch .abiSignature),
    ({m with schema := 0}, schemaOrCheckerVersionMismatch .schemaVersion),
    ({m with checker := 0}, schemaOrCheckerVersionMismatch .checkerVersion),
    ({m with source := ""}, staleSource .sourceHash),
    ({m with elaborated := ""}, staleSource .elaboratedDeclHash),
    ({m with wholeModule := ""}, staleSource .wholeModuleHash),
    ({m with deps := []}, unresolvedDependency `helper),
    ({m with deps := [⟨`helper, some "other"⟩]}, depHashMismatch `helper),
    ({m with attrs := localMap :: m.attrs}, localAttrOverride `List.map .csimp),
    ({m with attrs := foreign :: m.attrs}, importedAttrOverride `List.map .csimp),
    ({m with toolchain := ""}, envPinMismatch .leanToolchain),
    ({m with clang := ""}, envPinMismatch .clangVersion),
    ({m with lld := ""}, envPinMismatch .lldVersion),
    ({m with shim := ""}, envPinMismatch .runtimeShimHash),
    ({m with resolution := ""}, envPinMismatch .runtimeResolution),
    ({m with lto := ""}, envPinMismatch .ltoMode),
    ({m with flags := ""}, envPinMismatch .optFlags),
    ({m with triple := ""}, envPinMismatch .targetTriple),
    ({m with features := ""}, envPinMismatch .targetFeatures),
    ({m with plan := bad}, planBindingMismatch .canonicalPlan),
    ({m with schedule := bad}, planBindingMismatch .schedule),
    ({m with domain := bad}, planBindingMismatch .domainGuard),
    ({m with epoch := 1}, rollbackStaleBundle 1 2),
    ({m with proposition := ""}, proofInvalid .propositionMismatch),
    ({m with proofId := ""}, proofInvalid .proofIdentityMismatch),
    ({m with abi := ""}, abiOrResourceMismatch .abiSignature),
    ({m with entry := ""}, abiOrResourceMismatch .entrySymbol),
    ({m with route := ""}, abiOrResourceMismatch .domainRoute),
    ({m with guard := .heap}, abiOrResourceMismatch .staticGuardMalformed)]
  for (b,r) in tests do
    if !reject b r then return false
  for k in [AttrKind.csimp, .implementedBy, .externAttr] do
    if !reject {m with attrs := {localMap with kind := k} :: m.attrs}
        (localAttrOverride `List.map k) then return false
    if !reject {m with attrs := {foreign with kind := k} :: m.attrs}
        (importedAttrOverride `List.map k) then return false
  for s in [ReservedState.privateReversible, .committedIrreversible, .unexercisedEffectOrBufferField] do
    if check id {c with reserved := some s} ≠ some (reservedUnsupportedState s) then return false
  let other := if id == .runLoop then ClientId.sumSquares else .runLoop
  if check id {c with manifest := {m with client := other}, reserved := some .privateReversible} ≠
      some (crossClientSwap id other) then return false
  if !reject {m with client := other} (crossClientSwap id other) then return false
  if check id (fixture other) ≠ some (crossClientSwap id other) then return false
  if check id {c with certificate := bad} ≠ some (proofInvalid .replayFailed) then return false
  let changed := {c with artifact := {a with body := bad}}
  let newHash := digest blake3Hex "body" bad
  if check id changed ≠ some (emittedBodyMismatch m.bodyHash newHash) then return false
  if check id {changed with manifest := {m with bodyHash := newHash}} ≠
      some (proofInvalid .propositionMismatch) then return false
  if id == .sumSquares then
    return reject {m with ranges := some bad} (planBindingMismatch .partitionRanges) &&
      reject {m with seed := some bad} (planBindingMismatch .seedPlacement)
  if id == .adler32 || id == .maxSegmentSum then
    -- Wrong client id and body-digest mismatch are checked above.
    -- `.scalar` is not a legal static guard, and `trace` rejects an invalid input.
    -- The second call sets the same illegal guard on both manifests, so the reject
    -- is `validFor`, not a guard-field mismatch.
    let badGuard := {m with guard := .scalar}
    let aligned := match admitClient badGuard pins reference replay {c with manifest := badGuard} id with
      | .error r => decide (r = abiOrResourceMismatch .staticGuardMalformed)
      | .ok _ => false
    return reject badGuard (abiOrResourceMismatch .staticGuardMalformed) && aligned
  let expected := m.linkedHash.getD ""
  let actual := digest blake3Hex "linked" bad
  return decide (check id {c with artifact := {a with linked := some bad}} =
      some (linkedBytesMismatch expected actual)) &&
    decide (check id {c with artifact := {a with postWrite := some bad}} =
      some (toctouPostWriteMismatch expected actual))

#guard mutants .runLoop
#guard mutants .sumSquares
#guard mutants .adler32
#guard mutants .maxSegmentSum

def trace (id : ClientId) (good bad : Input) (expected : UInt64) : Bool := Id.run do
  let c := fixture id
  let ctx := productionContext c.manifest pins reference
  let .ok w := enter id replay c | return false
  let b := c.artifact.executable
  let changed := b.push 0
  let stock := fun (_ : Input) => expected -- deliberately identical output
  let once := fun (s : InvocationCounts) => decide (s = ⟨1,0⟩)
  let call := invoke ctx stock (.stock bad)
  let twice : StateM InvocationCounts Output := do
    let _ ← call
    call
  let zero : StateM InvocationCounts Output := pure (stock bad)
  if once (zero ⟨0,0⟩).2 || !once (call ⟨0,0⟩).2 || once (twice ⟨0,0⟩).2 then return false
  if dispatchReject? w b good ≠ none then return false
  if dispatchReject? w b bad ≠ some .dynamicGuardUnsatisfied then return false
  if dispatchReject? w changed good ≠ some .artifactDigestMismatchAtDispatch then return false
  if dispatchReject? w changed bad ≠ some .artifactDigestMismatchAtDispatch then return false
  return once (dispatchChecked w b bad stock).2 && once (dispatchChecked w changed good stock).2 &&
    decide (dispatchChecked w b good stock = (expected, ⟨0,1⟩))

#guard trace .runLoop (.countdown 1 7) (.countdown (2^63) 7) 231
#guard trace .sumSquares (.scalar 8) (.countdown 8 0) 140
#guard trace .maxSegmentSum (.ints [-2, 4, -1, 3, -8]) (.ints [2^32]) 6
#guard trace .maxSegmentSum (.ints [-7, -1]) (.bytes []) 0
#guard Guard.ints.satisfied (.ints [-(2^32-1), 2^32-1])
#guard !Guard.ints.satisfied (.ints [0, -(2^32)])
#guard maxSegmentSumClient [] == 0
#guard trace .adler32 (.bytes [87, 105, 107, 105, 112, 101, 100, 105, 97]) (.scalar 0) 300286872
#guard adler32Client [] = 1
#guard adler32Client [0] = 65537
#guard adler32Client [255] = 16777472
-- Exercise the last immediate through dispatch selection without running the loop.
#guard match enter .runLoop replay (fixture .runLoop) with
  | .error _ => false
  | .ok w => (dispatchReject? w "image".toUTF8 (.countdown (2^63-1) 7)).isNone
#guard Guard.immediate.satisfied (.countdown (2^63-1) 7)
#guard Guard.heap.satisfied (.countdown (2^63) 0)
#guard !Guard.heap.satisfied (.countdown (2^63-1) 0)
end Controls
end LeanNative.Admission
