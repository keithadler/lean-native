import Init
import Std

/-!
IR-04: region dependencies, versions, footprints and algebraic permissions derived
from a typed plan. Representation size is independent of input length `n`.
`checkFlowLegal` is fail-closed on conflicting writes, aliasing, and
unsupported reordering. Standard axioms only.
-/

namespace IR04RegionDeps

abbrev BufId := Nat
abbrev Handle := Nat
abbrev Version := Nat

structure SymSlice where
  origin : Nat
  lenParam : Bool
  lenConst : Nat
  deriving DecidableEq, Repr

def SymSlice.eval (s : SymSlice) (n : Nat) : Nat × Nat :=
  (s.origin, if s.lenParam then n else s.lenConst)

inductive Access where
  | read
  | write
  deriving DecidableEq, Repr

inductive AlgebraicPerm where
  | orderedOnly
  | associative
  | commutativeAssociative
  deriving DecidableEq, Repr

def AlgebraicPerm.allowsReorder : AlgebraicPerm → Bool
  | .orderedOnly => false
  | .associative => false
  | .commutativeAssociative => true

structure RegionFootprint where
  handle : Handle
  buf : BufId
  slice : SymSlice
  stride : Nat
  access : Access
  deriving DecidableEq, Repr

structure VersionedRegion where
  fp : RegionFootprint
  version : Version
  deriving DecidableEq, Repr

inductive DepKind where
  | version
  | carried
  deriving DecidableEq, Repr

structure DepEdge where
  src : Nat
  dst : Nat
  kind : DepKind
  deriving DecidableEq, Repr

structure OpDef where
  name : String
  perm : AlgebraicPerm
  reads : List Handle
  write : Option Handle
  deriving DecidableEq, Repr

inductive PlanKind where
  | map
  | orderedFold
  | scan
  | compose
  deriving DecidableEq, Repr

structure TypedStep where
  kind : PlanKind
  op : OpDef
  reorder : Bool
  slice : SymSlice
  deriving DecidableEq, Repr

structure FlowGraph where
  regions : List VersionedRegion
  edges : List DepEdge
  deriving DecidableEq, Repr

def wholeSlice : SymSlice := { origin := 0, lenParam := true, lenConst := 0 }

def regionOf (i : Nat) (s : TypedStep) : VersionedRegion where
  fp := {
    handle := i + 1
    buf := match s.op.write with | some b => b | none => i + 1
    slice := s.slice
    stride := 1
    access := match s.op.write with | some _ => .write | none => .read }
  version := i

def edgesOf (i : Nat) (reads : List Handle) : List DepEdge :=
  reads.filterMap fun r =>
    if r ≤ i then some ({ src := r, dst := i + 1, kind := .version } : DepEdge) else none

def deriveAux (i : Nat) : List TypedStep → FlowGraph
  | [] => { regions := [], edges := [] }
  | s :: ss =>
    let g := deriveAux (i + 1) ss
    { regions := regionOf i s :: g.regions, edges := edgesOf i s.op.reads ++ g.edges }

/-- One region per plan step. Input length is discarded, so size ignores `n`. -/
def deriveFlow (n : Nat) (steps : List TypedStep) : FlowGraph :=
  let _ := n
  deriveAux 0 steps

def depGraphSize (g : FlowGraph) : Nat := g.regions.length + g.edges.length

theorem depGraphSize_indep_n (n₁ n₂ : Nat) (p : List TypedStep) :
    depGraphSize (deriveFlow n₁ p) = depGraphSize (deriveFlow n₂ p) := rfl

inductive Reject where
  | conflictingWrite
  | aliasConflict
  | unsupportedReorder
  deriving DecidableEq, Repr

def concreteOverlap (a b : SymSlice) : Bool :=
  !a.lenParam && !b.lenParam &&
    a.origin < b.origin + b.lenConst && b.origin < a.origin + a.lenConst

def hazard : Access → Access → Bool
  | .read, .read => false
  | _, _ => true

def hasVersionEdge : List DepEdge → Nat → Nat → Bool
  | [], _, _ => false
  | e :: es, src, dst =>
    (e.src == src && e.dst == dst && e.kind == .version) || hasVersionEdge es src dst

/-- WAW / WAR / RAW on a concrete overlap with no version edge either way. -/
def conflictPair (es : List DepEdge) (a b : VersionedRegion) : Bool :=
  a.fp.buf == b.fp.buf && a.fp.handle != b.fp.handle &&
    concreteOverlap a.fp.slice b.fp.slice && hazard a.fp.access b.fp.access &&
    !hasVersionEdge es a.fp.handle b.fp.handle &&
    !hasVersionEdge es b.fp.handle a.fp.handle

def conflictingWrites (g : FlowGraph) : Bool :=
  g.regions.any fun a => g.regions.any fun b =>
    a.fp.handle < b.fp.handle && conflictPair g.edges a b

/-- Distinct handles, same base, a write, symbolic (unproved) footprint, no version edge. -/
def aliasPair (es : List DepEdge) (a b : VersionedRegion) : Bool :=
  a.fp.handle < b.fp.handle && a.fp.buf == b.fp.buf &&
    (a.fp.access == .write || b.fp.access == .write) &&
    (a.fp.slice.lenParam || b.fp.slice.lenParam) &&
    !hasVersionEdge es a.fp.handle b.fp.handle

def aliasConflict (g : FlowGraph) : Bool :=
  g.regions.any fun a => g.regions.any fun b => aliasPair g.edges a b

def badReorder (s : TypedStep) : Bool :=
  s.kind == .orderedFold && s.reorder && !s.op.perm.allowsReorder

def unsupportedReorder (steps : List TypedStep) : Bool :=
  steps.any badReorder

def checkFlowLegal (n : Nat) (steps : List TypedStep) : Option Reject :=
  if unsupportedReorder steps then some .unsupportedReorder
  else if conflictingWrites (deriveFlow n steps) then some .conflictingWrite
  else if aliasConflict (deriveFlow n steps) then some .aliasConflict
  else none

structure FlowOk (n : Nat) (steps : List TypedStep) : Prop where
  noReorder : unsupportedReorder steps = false
  noConflict : conflictingWrites (deriveFlow n steps) = false
  noAlias : aliasConflict (deriveFlow n steps) = false

theorem checkFlowLegal_sound (n : Nat) (steps : List TypedStep)
    (h : checkFlowLegal n steps = none) : FlowOk n steps := by
  unfold checkFlowLegal at h
  split at h
  · cases h
  · next hR =>
    split at h
    · cases h
    · next hC =>
      split at h
      · cases h
      · next hA =>
        exact ⟨Bool.eq_false_of_ne_true hR, Bool.eq_false_of_ne_true hC,
          Bool.eq_false_of_ne_true hA⟩

def roMapReduce : List TypedStep :=
  [ { kind := .map, reorder := false, slice := wholeSlice
      op := { name := "map", perm := .orderedOnly, reads := [], write := none } }
  , { kind := .orderedFold, reorder := false, slice := wholeSlice
      op := { name := "sum", perm := .commutativeAssociative, reads := [1], write := none } } ]

def orderedAdler : List TypedStep :=
  [ { kind := .orderedFold, reorder := false, slice := wholeSlice
      op := { name := "adler32", perm := .associative, reads := [], write := none } } ]

def tile : SymSlice := { origin := 0, lenParam := false, lenConst := 8 }

def wawPlan : List TypedStep :=
  [ { kind := .map, reorder := false, slice := tile
      op := { name := "w0", perm := .orderedOnly, reads := [], write := some 0 } }
  , { kind := .map, reorder := false, slice := tile
      op := { name := "w1", perm := .orderedOnly, reads := [], write := some 0 } } ]

def aliasPlan : List TypedStep :=
  [ { kind := .map, reorder := false, slice := wholeSlice
      op := { name := "r", perm := .orderedOnly, reads := [], write := none } }
  , { kind := .map, reorder := false, slice := wholeSlice
      op := { name := "w", perm := .orderedOnly, reads := [], write := some 1 } } ]

def subPlan : List TypedStep :=
  [ { kind := .orderedFold, reorder := true, slice := wholeSlice
      op := { name := "sub", perm := .orderedOnly, reads := [], write := none } } ]

def adlerReorder : List TypedStep :=
  [ { kind := .orderedFold, reorder := true, slice := wholeSlice
      op := { name := "adler32", perm := .associative, reads := [], write := none } } ]

theorem positive_mapReduce (n : Nat) : checkFlowLegal n roMapReduce = none := rfl
theorem positive_adler (n : Nat) : checkFlowLegal n orderedAdler = none := rfl
theorem reject_conflictingWrite (n : Nat) :
    checkFlowLegal n wawPlan = some .conflictingWrite := rfl
theorem reject_aliasConflict (n : Nat) :
    checkFlowLegal n aliasPlan = some .aliasConflict := rfl
theorem reject_sub_reorder (n : Nat) :
    checkFlowLegal n subPlan = some .unsupportedReorder := rfl
theorem reject_adler_reorder (n : Nat) :
    checkFlowLegal n adlerReorder = some .unsupportedReorder := rfl

end IR04RegionDeps

/-- info: 'IR04RegionDeps.depGraphSize_indep_n' does not depend on any axioms -/
#guard_msgs in
#print axioms IR04RegionDeps.depGraphSize_indep_n

/-- info: 'IR04RegionDeps.checkFlowLegal_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.checkFlowLegal_sound

/-- info: 'IR04RegionDeps.positive_mapReduce' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.positive_mapReduce

/-- info: 'IR04RegionDeps.positive_adler' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.positive_adler

/-- info: 'IR04RegionDeps.reject_conflictingWrite' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.reject_conflictingWrite

/-- info: 'IR04RegionDeps.reject_aliasConflict' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.reject_aliasConflict

/-- info: 'IR04RegionDeps.reject_sub_reorder' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.reject_sub_reorder

/-- info: 'IR04RegionDeps.reject_adler_reorder' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IR04RegionDeps.reject_adler_reorder
