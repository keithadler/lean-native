import Init

/-!
Human Spec Card | lean-native 6ccff766cbccf1fdb06207bfda3254640f4ae0a3
LeanNative/Admission/{Contract,Tests,Adler32Bridge,IR11Bridge}.lean, promoted from ContractSpec a5a32b24.
Proved: static binding and replay, abstract invocation counts, exact dispatch bytes,
and guarded client results under the supplied executable semantics,
including adler32 over Input.bytes and the fourth client maxSegmentSum over Input.ints.
IR11Bridge proves agreement with exhaustive search and ordered chunk joins (empty
segments allowed). The ints guard bounds length and magnitudes by 2^32 - 1.
Tests exercise success paths and first-error controls with synthetic pins and certificates.
Reachable trace: [-2, 4, -1, 3, -8] dispatches to 6 under the ints guard.
Trusted: kernel, live pins, complete dependency and attribute extraction, canonical
encodings and the interpretation of immutable bytes. No digest injectivity assumed.
Outside scope: native loader, real certificate replay, linked execution of any client, IO and activation.
-/
namespace LeanNative.Admission
open Lean (Name)

-- Inlined from LeanNative/Driver/ArtifactCache.lean:51-220 to keep this Init-only.

/-! ## 1. Pure Total BLAKE3 (RFC / Official Reference Port) -/

namespace Blake3

def iv : Array UInt32 :=
  #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def msgPerm : Array Nat :=
  #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def flagChunkStart : UInt32 := 1
def flagChunkEnd   : UInt32 := 2
def flagParent     : UInt32 := 4
def flagRoot       : UInt32 := 8

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def mixG (s : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 :=
  let sa1 := s.getD a 0 + s.getD b 0 + mx
  let sd1 := rotr32 (s.getD d 0 ^^^ sa1) 16
  let sc1 := s.getD c 0 + sd1
  let sb1 := rotr32 (s.getD b 0 ^^^ sc1) 12
  let sa2 := sa1 + sb1 + my
  let sd2 := rotr32 (sd1 ^^^ sa2) 8
  let sc2 := sc1 + sd2
  let sb2 := rotr32 (sb1 ^^^ sc2) 7
  (((s.set! a sa2).set! b sb2).set! c sc2).set! d sd2

private def permuteWords (m : Array UInt32) : Array UInt32 :=
  msgPerm.map fun idx => m.getD idx 0

private def roundFn (s m : Array UInt32) : Array UInt32 :=
  let s := mixG s 0 4 8  12 (m.getD 0 0)  (m.getD 1 0)
  let s := mixG s 1 5 9  13 (m.getD 2 0)  (m.getD 3 0)
  let s := mixG s 2 6 10 14 (m.getD 4 0)  (m.getD 5 0)
  let s := mixG s 3 7 11 15 (m.getD 6 0)  (m.getD 7 0)
  let s := mixG s 0 5 10 15 (m.getD 8 0)  (m.getD 9 0)
  let s := mixG s 1 6 11 12 (m.getD 10 0) (m.getD 11 0)
  let s := mixG s 2 7 8  13 (m.getD 12 0) (m.getD 13 0)
  mixG s 3 4 9 14 (m.getD 14 0) (m.getD 15 0)

def compressCV (cv m : Array UInt32) (counter : UInt64) (blockLen flags : UInt32) : Array UInt32 := Id.run do
  let mut s : Array UInt32 := #[
    cv.getD 0 0, cv.getD 1 0, cv.getD 2 0, cv.getD 3 0,
    cv.getD 4 0, cv.getD 5 0, cv.getD 6 0, cv.getD 7 0,
    iv.getD 0 0, iv.getD 1 0, iv.getD 2 0, iv.getD 3 0,
    counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags
  ]
  let mut w := m
  for r in [0:7] do
    s := roundFn s w
    if r < 6 then
      w := permuteWords w
  let mut out : Array UInt32 := Array.mkEmpty 8
  for i in [0:8] do
    out := out.push (s.getD i 0 ^^^ s.getD (i + 8) 0)
  return out

private def blockWordsAt (data : ByteArray) (offset len : Nat) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := Array.mkEmpty 16
  for i in [0:16] do
    let base := offset + 4 * i
    let b0 : UInt32 := if 4 * i < len then (data.get! base).toUInt32 else 0
    let b1 : UInt32 := if 4 * i + 1 < len then (data.get! (base + 1)).toUInt32 else 0
    let b2 : UInt32 := if 4 * i + 2 < len then (data.get! (base + 2)).toUInt32 else 0
    let b3 : UInt32 := if 4 * i + 3 < len then (data.get! (base + 3)).toUInt32 else 0
    out := out.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return out

private def mergeEvenStack : Nat → Nat → List (Array UInt32) → Array UInt32 →
    List (Array UInt32) × Array UInt32
  | 0, _, stack, cv => (stack, cv)
  | fuel + 1, total, left :: rest, cv =>
    if total % 2 == 0 then
      let merged := compressCV iv (left ++ cv) 0 64 flagParent
      mergeEvenStack fuel (total / 2) rest merged
    else (left :: rest, cv)
  | _ + 1, _, [], cv => ([], cv)

private def finalizeStack : List (Array UInt32) → Array UInt32 → Array UInt32
  | [], cv => cv
  | [left], cv => compressCV iv (left ++ cv) 0 64 (flagParent ||| flagRoot)
  | left :: rest, cv =>
    finalizeStack rest (compressCV iv (left ++ cv) 0 64 flagParent)

private def cvToBytes (cv : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:8] do
    let w := cv.getD i 0
    out := out.push w.toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 24).toUInt8
  return out

/-- Total 32-byte BLAKE3 digest of `data` across arbitrary single-chunk and multi-chunk inputs. -/
def hash (data : ByteArray) : ByteArray := Id.run do
  let totalLen := data.size
  let fullPrefixChunks := if totalLen ≤ 1024 then 0 else (totalLen - 1) / 1024
  let mut stack : List (Array UInt32) := []
  for ci in [0:fullPrefixChunks] do
    let chunkOff := ci * 1024
    let mut cv := iv
    for bi in [0:16] do
      let fl :=
        (if bi == 0 then flagChunkStart else 0) |||
        (if bi == 15 then flagChunkEnd else 0)
      cv := compressCV cv (blockWordsAt data (chunkOff + 64 * bi) 64) ci.toUInt64 64 fl
    let (stackNext, cvMerged) := mergeEvenStack 64 (ci + 1) stack cv
    stack := cvMerged :: stackNext
  let remOff := fullPrefixChunks * 1024
  let remLen := totalLen - remOff
  let nb := max 1 ((remLen + 63) / 64)
  let mut cv := iv
  for bi in [0:nb - 1] do
    let blkOff := remOff + 64 * bi
    let blkLen := min 64 (totalLen - blkOff)
    let fl := if bi == 0 then flagChunkStart else 0
    cv := compressCV cv (blockWordsAt data blkOff blkLen) fullPrefixChunks.toUInt64 blkLen.toUInt32 fl
  let lastOff := remOff + 64 * (nb - 1)
  let lastLen := totalLen - lastOff
  let lastFl := (if nb == 1 then flagChunkStart else 0) ||| flagChunkEnd
  match stack with
  | [] =>
    let outCv := compressCV cv (blockWordsAt data lastOff lastLen) fullPrefixChunks.toUInt64
      lastLen.toUInt32 (lastFl ||| flagRoot)
    return cvToBytes outCv
  | _ =>
    let lastCv := compressCV cv (blockWordsAt data lastOff lastLen) fullPrefixChunks.toUInt64
      lastLen.toUInt32 lastFl
    return cvToBytes (finalizeStack stack lastCv)

end Blake3

private def lowerHexNibble (n : UInt8) : Char :=
  let v := (n &&& 0x0F).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

def bytesToLowerHex (bs : ByteArray) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [0:bs.size] do
    let b := bs.get! i
    cs := cs.push (lowerHexNibble (b >>> 4))
    cs := cs.push (lowerHexNibble b)
  return String.ofList cs.toList

private def hexCharVal? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat).toUInt8
  else none

def hexToBytes? (hex : String) : Option ByteArray := do
  let cs := hex.toList.toArray
  if cs.size % 2 != 0 then none
  else
    let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
    for i in [0:cs.size / 2] do
      let hi ← hexCharVal? cs[2 * i]!
      let lo ← hexCharVal? cs[2 * i + 1]!
      out := out.push ((hi <<< 4) ||| lo)
    some out

def blake3Hex (data : ByteArray) : String :=
  bytesToLowerHex (Blake3.hash data)

def blake3Str (s : String) : String :=
  blake3Hex s.toUTF8

inductive ClientId where | runLoop | sumSquares | adler32 | maxSegmentSum deriving DecidableEq, BEq
inductive VersionField where | schemaVersion | checkerVersion deriving DecidableEq
inductive ReservedState where
  | privateReversible | committedIrreversible | unexercisedEffectOrBufferField
  deriving DecidableEq
inductive SourceLocus where | sourceHash | elaboratedDeclHash | wholeModuleHash deriving DecidableEq
inductive AttrKind where | csimp | implementedBy | externAttr deriving DecidableEq, BEq
inductive EnvField where
  | leanToolchain | clangVersion | lldVersion | runtimeShimHash | runtimeResolution
  | ltoMode | optFlags | targetTriple | targetFeatures
  deriving DecidableEq
inductive PlanField where
  | canonicalPlan | schedule | domainGuard | partitionRanges | seedPlacement
  deriving DecidableEq
inductive ProofRejectReason where
  | propositionMismatch | proofIdentityMismatch | replayFailed deriving DecidableEq
inductive AbiField where
  | abiSignature | entrySymbol | domainRoute | staticGuardMalformed deriving DecidableEq

inductive Reject where
  | schemaOrCheckerVersionMismatch (field : VersionField)
  | crossClientSwap (expectedClient actualClient : ClientId)
  | reservedUnsupportedState (state : ReservedState)
  | staleSource (locus : SourceLocus)
  | unresolvedDependency (decl : Name)
  | depHashMismatch (decl : Name)
  | localAttrOverride (decl : Name) (kind : AttrKind)
  | importedAttrOverride (decl : Name) (kind : AttrKind)
  | envPinMismatch (field : EnvField)
  | planBindingMismatch (field : PlanField)
  | rollbackStaleBundle (bundleEpoch liveEpoch : Nat)
  | proofInvalid (reason : ProofRejectReason)
  | abiOrResourceMismatch (field : AbiField)
  | emittedBodyMismatch (expectedHash actualHash : String)
  | linkedBytesMismatch (expectedHash actualHash : String)
  | toctouPostWriteMismatch (expectedHash actualHash : String)
  deriving DecidableEq

inductive DispatchReject where
  | artifactDigestMismatchAtDispatch | dynamicGuardUnsatisfied deriving DecidableEq

inductive Input where
  | countdown (n : Nat) (acc : UInt64)
  | scalar (n : UInt64)
  | bytes (bs : List UInt8)
  | ints (xs : List Int)
abbrev Output := UInt64
inductive Guard where | immediate | heap | scalar | bytes | ints deriving DecidableEq, BEq

def Guard.validFor : Guard → ClientId → Bool
  | .immediate, .runLoop | .heap, .runLoop | .scalar, .sumSquares => true
  | .bytes, .adler32 | .ints, .maxSegmentSum => true
  | _, _ => false

def Guard.satisfied : Guard → Input → Bool
  | .immediate, .countdown n _ => decide (n < 2^63)
  | .heap, .countdown n _ => decide (2^63 ≤ n)
  | .scalar, .scalar _ => true
  | .ints, .ints xs => decide (xs.length < 2^32) && xs.all (fun x => decide (x.natAbs < 2^32))
  | .bytes, .bytes bs => decide (bs.length <= 4294967295)
  | _, _ => false

structure ModulePins where
  listBasic : String
  uintBasicAux : String

structure Override where
  decl : Name
  kind : AttrKind
  target : Name
  -- none denotes a locally installed attribute, even on an imported decl.
  origin : Option (Name × String)
  deriving DecidableEq, BEq

def allowlist (pins : ModulePins) : ClientId → List Override
  | .runLoop | .adler32 | .maxSegmentSum => []
  | .sumSquares =>
    [⟨`List.map, .csimp, `List.mapTR, some (`Init.Data.List.Basic, pins.listBasic)⟩,
     ⟨`UInt64.ofNat, .externAttr, `lean_uint64_of_nat,
       some (`Init.Data.UInt.BasicAux, pins.uintBasicAux)⟩,
     ⟨`UInt64.toNat, .externAttr, `lean_uint64_to_nat,
       some (`Init.Data.UInt.BasicAux, pins.uintBasicAux)⟩]

structure Dependency where
  decl : Name
  -- Includes the defining import's pinned olean for an imported leaf.
  resolvedHash : Option String
  deriving DecidableEq, BEq

/- Canonical, ordered, lossless snapshots. Values are framed canonical bytes,
   including custom plan payloads, never Expr.hash. Only Client 2 has partitions. -/
structure Identity where
  schema : Nat
  checker : Nat
  client : ClientId
  source : String
  elaborated : String
  wholeModule : String
  deps : List Dependency
  attrs : List Override
  toolchain : String
  clang : String
  lld : String
  shim : String
  resolution : String
  lto : String
  flags : String
  triple : String
  features : String
  plan : ByteArray
  schedule : ByteArray
  domain : ByteArray
  ranges : Option ByteArray
  seed : Option ByteArray
  epoch : Nat
  proposition : String
  proofId : String
  abi : String
  entry : String
  route : String
  guard : Guard
  bodyHash : String
  linkedHash : Option String
  deriving DecidableEq

structure Artifact where
  body : ByteArray
  linked : Option ByteArray
  postWrite : Option ByteArray

def Artifact.executable (a : Artifact) := a.postWrite.getD a.body

structure LiveContext where
  expected : Identity
  pins : ModulePins
  hashFn : ByteArray → String
  opt : ByteArray → Input → Output

structure Candidate where
  manifest : Identity
  reserved : Option ReservedState
  certificate : ByteArray
  artifact : Artifact

def frame (b : ByteArray) : ByteArray := (toString b.size ++ ":").toUTF8 ++ b

def digest (hashFn : ByteArray → String) (role : String) (b : ByteArray) : String :=
  hashFn ("ln-admission-v1:".toUTF8 ++ frame role.toUTF8 ++ frame b)

def measure (ctx : LiveContext) (a : Artifact) : String :=
  digest ctx.hashFn (if a.linked.isSome then "linked" else "body") a.executable

structure Provenance where
  identity : Identity
  proofId : String
  artifactDigest : String

abbrev ArtifactCorresponds (ctx : LiveContext) (p : Provenance) (a : Artifact) : Prop :=
  digest ctx.hashFn "body" a.body = p.identity.bodyHash ∧
  a.linked.map (digest ctx.hashFn "linked") = p.identity.linkedHash ∧
  a.postWrite = a.linked ∧
  p.artifactDigest = measure ctx a ∧
  p.artifactDigest = p.identity.linkedHash.getD p.identity.bodyHash

abbrev StaticGuardWellFormed (ctx : LiveContext) (cand : Candidate) (g : Guard) : Prop :=
  g = ctx.expected.guard ∧ g = cand.manifest.guard ∧ g.validFor ctx.expected.client = true

abbrev AuthoritativeBinding (ctx : LiveContext) (cand : Candidate) (p : Provenance) : Prop :=
  cand.manifest = ctx.expected ∧ p.identity = ctx.expected ∧ cand.reserved = none ∧
  p.proofId = ctx.expected.proofId ∧ p.proofId = cand.manifest.proofId

structure CheckedProof (LegalProp : LiveContext → Candidate → Prop)
    (ctx : LiveContext) (cand : Candidate) where
  proofId : String
  hLegal : LegalProp ctx cand

structure AcceptedWitness (LegalProp : LiveContext → Candidate → Prop)
    (ctx : LiveContext) (cand : Candidate) where
  provenance : Provenance
  guard : Guard
  checked : CheckedProof LegalProp ctx cand
  replayId : checked.proofId = provenance.proofId
  binding : AuthoritativeBinding ctx cand provenance
  corresponds : ArtifactCorresponds ctx provenance cand.artifact
  wellFormed : StaticGuardWellFormed ctx cand guard

def depError (live bundle : List Dependency) : Option Reject := Id.run do
  for d in live ++ bundle do
    let matchesDecl := fun (x : Dependency) => x.decl == d.decl
    if d.resolvedHash.isNone || live.countP matchesDecl != 1 || bundle.countP matchesDecl != 1 then
      return some (.unresolvedDependency d.decl)
  for (x,y) in live.zip bundle do
    if x != y then return some (.depHashMismatch x.decl)
  return none

def attrError (pins : ModulePins) (live bundle : Identity) : Option Reject := Id.run do
  let all := live.attrs ++ bundle.attrs
  for a in all do
    if a.origin.isNone then return some (.localAttrOverride a.decl a.kind)
  for a in all do
    if !(allowlist pins live.client).contains a then return some (.importedAttrOverride a.decl a.kind)
  -- Also reject omission, duplication or reordering of an effective substitution.
  if live.attrs != bundle.attrs then
    for (x,y) in live.attrs.zip bundle.attrs do
      if x != y then return some (.importedAttrOverride y.decl y.kind)
    let n := min live.attrs.length bundle.attrs.length
    if let some a := live.attrs[n]? <|> bundle.attrs[n]? then
      return some (.importedAttrOverride a.decl a.kind)
  return none

open Reject in
def preReplay (ctx : LiveContext) (c : Candidate) : Option Reject := Id.run do
  let e := ctx.expected
  let b := c.manifest
  if b.schema != e.schema then return some (schemaOrCheckerVersionMismatch .schemaVersion)
  if b.checker != e.checker then return some (schemaOrCheckerVersionMismatch .checkerVersion)
  if b.client != e.client then return some (crossClientSwap e.client b.client)
  if let some s := c.reserved then return some (reservedUnsupportedState s)
  if b.source != e.source then return some (staleSource .sourceHash)
  if b.elaborated != e.elaborated then return some (staleSource .elaboratedDeclHash)
  if b.wholeModule != e.wholeModule then return some (staleSource .wholeModuleHash)
  if let some r := depError e.deps b.deps then return some r
  if let some r := attrError ctx.pins e b then return some r
  if b.toolchain != e.toolchain then return some (envPinMismatch .leanToolchain)
  if b.clang != e.clang then return some (envPinMismatch .clangVersion)
  if b.lld != e.lld then return some (envPinMismatch .lldVersion)
  if b.shim != e.shim then return some (envPinMismatch .runtimeShimHash)
  if b.resolution != e.resolution then return some (envPinMismatch .runtimeResolution)
  if b.lto != e.lto then return some (envPinMismatch .ltoMode)
  if b.flags != e.flags then return some (envPinMismatch .optFlags)
  if b.triple != e.triple then return some (envPinMismatch .targetTriple)
  if b.features != e.features then return some (envPinMismatch .targetFeatures)
  if b.plan != e.plan then return some (planBindingMismatch .canonicalPlan)
  if b.schedule != e.schedule then return some (planBindingMismatch .schedule)
  if b.domain != e.domain then return some (planBindingMismatch .domainGuard)
  if b.ranges != e.ranges || b.ranges.isSome != (e.client == .sumSquares) then
    return some (planBindingMismatch .partitionRanges)
  if b.seed != e.seed || b.seed.isSome != (e.client == .sumSquares) then
    return some (planBindingMismatch .seedPlacement)
  if b.epoch != e.epoch then return some (rollbackStaleBundle b.epoch e.epoch)
  if b.proposition != e.proposition || b.bodyHash != e.bodyHash || b.linkedHash != e.linkedHash then
    return some (proofInvalid .propositionMismatch)
  if b.proofId != e.proofId then return some (proofInvalid .proofIdentityMismatch)
  return none

open Reject in
def postReplay (ctx : LiveContext) (c : Candidate) : Option Reject := Id.run do
  let e := ctx.expected
  let b := c.manifest
  if b.abi != e.abi then return some (abiOrResourceMismatch .abiSignature)
  if b.entry != e.entry then return some (abiOrResourceMismatch .entrySymbol)
  if b.route != e.route then return some (abiOrResourceMismatch .domainRoute)
  if b.guard != e.guard || !b.guard.validFor e.client then
    return some (abiOrResourceMismatch .staticGuardMalformed)
  let a := c.artifact
  let body := digest ctx.hashFn "body" a.body
  if body != e.bodyHash then return some (emittedBodyMismatch e.bodyHash body)
  let linked := a.linked.map (digest ctx.hashFn "linked")
  if linked != e.linkedHash || linked.isSome != (e.client == .runLoop) then
    return some (linkedBytesMismatch (e.linkedHash.getD "missing") (linked.getD "missing"))
  if a.postWrite != a.linked then
    return some (toctouPostWriteMismatch (linked.getD "missing")
      ((a.postWrite.map (digest ctx.hashFn "linked")).getD "missing"))
  return none

abbrev Verifier (P : LiveContext → Candidate → Prop) :=
  (ctx : LiveContext) → (cand : Candidate) → Except Reject (CheckedProof P ctx cand)

def admitCandidate (LegalProp : LiveContext → Candidate → Prop) (verify : Verifier LegalProp)
    (ctx : LiveContext) (cand : Candidate) : Except Reject (AcceptedWitness LegalProp ctx cand) :=
  match preReplay ctx cand with
  | some r => .error r
  | none => match verify ctx cand with
    | .error (.proofInvalid reason) => .error (.proofInvalid reason)
    | .error _ => .error (.proofInvalid .replayFailed)
    | .ok cp =>
      if cp.proofId = ctx.expected.proofId then
        match postReplay ctx cand with
        | some r => .error r
        | none =>
          let p : Provenance := ⟨ctx.expected, cp.proofId, measure ctx cand.artifact⟩
          let g := cand.manifest.guard
          -- Recheck the full invariant independently of first-error diagnostics.
          if h : AuthoritativeBinding ctx cand p ∧ ArtifactCorresponds ctx p cand.artifact ∧
              StaticGuardWellFormed ctx cand g then
            .ok ⟨p, g, cp, rfl, h.1, h.2.1, h.2.2⟩
          else .error (.proofInvalid .propositionMismatch)
      else .error (.proofInvalid .proofIdentityMismatch)

theorem admitCandidate_sound (LegalProp : LiveContext → Candidate → Prop) (verify : Verifier LegalProp)
    (ctx : LiveContext) (cand : Candidate) (w : AcceptedWitness LegalProp ctx cand) :
    admitCandidate LegalProp verify ctx cand = .ok w →
      LegalProp ctx cand ∧ ArtifactCorresponds ctx w.provenance cand.artifact ∧
      AuthoritativeBinding ctx cand w.provenance ∧ w.checked.proofId = ctx.expected.proofId ∧
      StaticGuardWellFormed ctx cand w.guard ∧ verify ctx cand = .ok w.checked ∧
      preReplay ctx cand = none ∧ postReplay ctx cand = none := by
  intro h
  refine ⟨w.checked.hLegal, w.corresponds, w.binding, w.replayId.trans w.binding.2.2.2.1,
    w.wellFormed, ?_⟩
  unfold admitCandidate at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption, by assumption, by assumption⟩


structure InvocationCounts where
  stockCount : Nat
  optCount : Nat
  deriving DecidableEq

inductive Invocation where
  | stock (input : Input)
  | opt (executable : ByteArray) (input : Input)

-- The interpreter owns both callbacks. Each call event advances the incoming state.
def invoke (ctx : LiveContext) (stock : Input → Output) : Invocation → StateM InvocationCounts Output
  | .stock input => fun s => (stock input, {s with stockCount := s.stockCount + 1})
  | .opt bytes input => fun s => (ctx.opt bytes input, {s with optCount := s.optCount + 1})

section Dispatch
variable {P : LiveContext → Candidate → Prop} {ctx : LiveContext} {cand : Candidate}
  (w : AcceptedWitness P ctx cand) (bytes : ByteArray) (input : Input) (stock : Input → Output)

def dispatchReject? : Option DispatchReject :=
  let role := if cand.artifact.linked.isSome then "linked" else "body"
  if digest ctx.hashFn role bytes != w.provenance.artifactDigest || bytes != cand.artifact.executable
    then some .artifactDigestMismatchAtDispatch
  else if !w.guard.satisfied input then some .dynamicGuardUnsatisfied
  else none

def dispatchChecked : Output × InvocationCounts :=
  let call := match dispatchReject? w bytes input with
    | some _ => Invocation.stock input
    | none => Invocation.opt bytes input
  invoke ctx stock call ⟨0, 0⟩

theorem dispatchChecked_reject_counts (reason : DispatchReject)
    (h : dispatchReject? w bytes input = some reason) :
    let result := dispatchChecked w bytes input stock
    result.2.stockCount = 1 ∧ result.2.optCount = 0 ∧ result.1 = stock input := by
  unfold dispatchChecked
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem dispatchChecked_accept_counts (h : dispatchReject? w bytes input = none) :
    let result := dispatchChecked w bytes input stock
    result.2.optCount = 1 ∧ result.2.stockCount = 0 ∧ result.1 = ctx.opt bytes input := by
  unfold dispatchChecked
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem dispatchChecked_accept_iff : dispatchReject? w bytes input = none ↔
    bytes = cand.artifact.executable ∧ w.guard.satisfied input = true := by
  by_cases hb : bytes = cand.artifact.executable
  · cases hg : w.guard.satisfied input <;>
      simp [dispatchReject?, hb, hg, w.corresponds.2.2.2.1, measure]
  · simp [dispatchReject?, hb]

end Dispatch

/- Client adapters must instantiate LegalProp with actual semantics. In particular
   the executable is interpreted by the very same live executor used by dispatch. -/
def runLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc =>
    let x := acc + n.toUInt64
    let k : UInt64 := 0x9E3779B97F4A7C15
    let s := (((x * 8 + 0) ^^^ k) ^^^ k)
    runLoop n (acc ^^^ (s * 4 + (x - x)))

def sumSquares (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map fun i => let x := UInt64.ofNat i; x * x).foldl (· + ·) 0

/-- Single-modulus Adler-32. The `b` update adds the pre-modulus `a`, unlike `IR06.step`. -/
def adler32Client (bs : List UInt8) : UInt64 :=
  let p := bs.foldl (fun (a, b) x => ((a + x.toNat) % 65521, (b + a + x.toNat) % 65521)) (1, 0)
  (UInt32.ofNat (p.2 * 65536 + p.1)).toUInt64

/-- Best prefix and best contiguous segment, both allowing the empty segment. -/
def segmentMaxima (xs : List Int) : Int × Int :=
  xs.foldr (fun x (pref, best) =>
    let next := max 0 (x + pref)
    (next, max next best)) (0, 0)

def maxSegmentSumClient (xs : List Int) : UInt64 :=
  (segmentMaxima xs).2.toNat.toUInt64

def ClientLegal (ctx : LiveContext) (c : Candidate) : Prop :=
  c.manifest.proposition = ctx.expected.proposition ∧
  match ctx.expected.client with
  | .runLoop => ∀ n acc, ctx.expected.guard.satisfied (.countdown n acc) = true →
      ctx.opt c.artifact.executable (.countdown n acc) = runLoop n acc
  | .sumSquares => ∀ n, ctx.opt c.artifact.executable (.scalar n) = sumSquares n
  | .adler32 => ∀ bs, ctx.expected.guard.satisfied (.bytes bs) = true →
      ctx.opt c.artifact.executable (.bytes bs) = adler32Client bs
  | .maxSegmentSum => ∀ xs, ctx.expected.guard.satisfied (.ints xs) = true →
      ctx.opt c.artifact.executable (.ints xs) = maxSegmentSumClient xs

abbrev Semantics := ByteArray → Input → Output

def ClientLegalUnder (sem : Semantics) (ctx : LiveContext) (c : Candidate) : Prop :=
  ctx.opt = sem → ClientLegal ctx c

-- The verifier need not decide equality of functions. The entry points below
-- construct the live context so that the premise is discharged by reflexivity.
def productionContext (expected : Identity) (pins : ModulePins) (sem : Semantics) : LiveContext :=
  ⟨expected, pins, blake3Hex, sem⟩

section Clients
variable (expected : Identity) (pins : ModulePins) (sem : Semantics)
  (verify : Verifier (ClientLegalUnder sem)) (c : Candidate)

def admitClient (id : ClientId) :=
  if expected.client = id then
    admitCandidate (ClientLegalUnder sem) verify (productionContext expected pins sem) c
  else .error (.crossClientSwap id expected.client)

-- Explicit arguments keep the verifier indexed by the same executor as dispatch.
def admitCountdown := admitClient expected pins sem verify c .runLoop
def admitSumSquares := admitClient expected pins sem verify c .sumSquares
def admitAdler32 := admitClient expected pins sem verify c .adler32
def admitMaxSegmentSum := admitClient expected pins sem verify c .maxSegmentSum

variable (w : AcceptedWitness (ClientLegalUnder sem) (productionContext expected pins sem) c)
  (bytes : ByteArray) (stock : Input → Output)

private theorem acceptedClient (id : ClientId) (input : Input)
    (ha : admitClient expected pins sem verify c id = .ok w)
    (hd : dispatchReject? w bytes input = none) :
    expected.client = id ∧ ClientLegal (productionContext expected pins sem) c ∧
    expected.guard.satisfied input = true ∧
    (dispatchChecked w bytes input stock).1 = sem c.artifact.executable input := by
  unfold admitClient at ha
  split at ha <;> try contradiction
  have hs := admitCandidate_sound _ verify _ c w ha
  obtain ⟨hb, hg⟩ := (dispatchChecked_accept_iff w bytes input).mp hd
  rw [hs.2.2.2.2.1.1] at hg
  subst bytes
  exact ⟨by assumption, hs.1 rfl, hg, (dispatchChecked_accept_counts w _ input stock hd).2.2⟩

theorem countdown_admit_dispatch_eq (n : Nat) (acc : UInt64)
    (ha : admitCountdown expected pins sem verify c = .ok w)
    (hd : dispatchReject? w bytes (.countdown n acc) = none) :
    (dispatchChecked w bytes (.countdown n acc) stock).1 = runLoop n acc := by
  obtain ⟨hid, ⟨_, legal⟩, hg, result⟩ :=
    acceptedClient expected pins sem verify c w bytes stock .runLoop _ ha hd
  simp only [productionContext, hid] at legal
  exact result.trans (legal n acc hg)

theorem sumSquares_admit_dispatch_eq (n : UInt64)
    (ha : admitSumSquares expected pins sem verify c = .ok w)
    (hd : dispatchReject? w bytes (.scalar n) = none) :
    (dispatchChecked w bytes (.scalar n) stock).1 = sumSquares n := by
  obtain ⟨hid, ⟨_, legal⟩, _, result⟩ :=
    acceptedClient expected pins sem verify c w bytes stock .sumSquares _ ha hd
  simp only [productionContext, hid] at legal
  exact result.trans (legal n)

theorem adler32_admit_dispatch_eq (bs : List UInt8)
    (ha : admitAdler32 expected pins sem verify c = .ok w)
    (hd : dispatchReject? w bytes (.bytes bs) = none) :
    (dispatchChecked w bytes (.bytes bs) stock).1 = adler32Client bs := by
  obtain ⟨hid, ⟨_, legal⟩, hg, result⟩ :=
    acceptedClient expected pins sem verify c w bytes stock .adler32 _ ha hd
  simp only [productionContext, hid] at legal
  exact result.trans (legal bs hg)

theorem maxSegmentSum_admit_dispatch_eq (xs : List Int)
    (ha : admitMaxSegmentSum expected pins sem verify c = .ok w)
    (hd : dispatchReject? w bytes (.ints xs) = none) :
    (dispatchChecked w bytes (.ints xs) stock).1 = maxSegmentSumClient xs := by
  obtain ⟨hid, ⟨_, legal⟩, hg, result⟩ :=
    acceptedClient expected pins sem verify c w bytes stock .maxSegmentSum _ ha hd
  simp only [productionContext, hid] at legal
  exact result.trans (legal xs hg)

end Clients
end LeanNative.Admission
