import LeanNative.Roadmap.Loop.WrapKernel
import LeanNative.Roadmap.Loop.ParWitness

/-!
# The assumptions about the runtime can be met

`withRt A` adds a model of the three runtime functions to an allocator `A` that works like `bump`:

* a new object is a block of `calloc` with the header of a Lean object;
* the reference count is the number in the first four bytes. Giving a reference back does nothing at 0
  (a persistent object), forgets the block at 1, and else writes the count less one.

`Refs m ps`: every object in `ps` is a live block of at least 24 bytes, whose count is 0 or not less than
the number of times it is in `ps`. So other references to it may exist.
This shows that the premises are consistent. It is no proof about the C code of the runtime.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-! ## The model -/

def word8 (n : Nat) : List MemByte := ByteMem.initBytes (ByteMem.natToLEBytes 8 n)
def word4 (n : Nat) : List MemByte := ByteMem.initBytes (ByteMem.natToLEBytes 4 n)

/-- The first word of an object with count 1. -/
def firstWord (tag elem : Nat) : List MemByte :=
  [.init 1, .init 0, .init 0, .init 0, .init 0, .init 0, .init (BitVec.ofNat 8 elem),
    .init (BitVec.ofNat 8 tag)]

def putHead (m : ByteMem) (p tag elem cap : Nat) : ByteMem :=
  (m.writeBytesAt p (firstWord tag elem)).writeBytesAt (p + 16) (word8 cap)

def makeObj (stride tag elem : Nat) (args : List LLVMVal) (m : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr c] =>
    match bumpOracle "calloc" [.bits .i64 (BitVec.ofNat 64 (24 + stride * (c.toNat / 2))), .bits .i64 1#64] m with
    | some ⟨some (.ptr p), m'⟩ => some ⟨some (.ptr p), putHead m' p.toNat tag elem (c.toNat / 2)⟩
    | _ => none
  | _ => none

def refCount (m : ByteMem) (p : Nat) : Option Nat := ByteMem.bytesToNat? (m.readBytesAt p 4)

def decObj (args : List LLVMVal) (m : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr p] => (refCount m p.toNat).map fun
    | 0 => ⟨none, m⟩
    | 1 => ⟨none, dropBlock m p.toNat⟩
    | c + 2 => ⟨none, m.writeBytesAt p.toNat (word4 (c + 1))⟩
  | _ => none

def rtOracle (O : Oracle) : Oracle := fun f args m =>
  if f = mkArray then makeObj 8 246 0 args m
  else if f = mkBytes then makeObj 1 248 1 args m
  else if f = decRef then decObj args m
  else O f args m

theorem rt_other (O : Oracle) {f : GlobalSym} (h : [mkArray, mkBytes, decRef].contains f = false) :
    rtOracle O f = O f := by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at h
  funext args m
  simp only [rtOracle, h.1, h.2.1, h.2.2, ite_false]

/-- `A` with the runtime functions. -/
def withRt (A : Allocator) : Allocator where
  oracle := rtOracle A.oracle
  Room := A.Room
  Heap := A.Heap
  room_mono := A.room_mono
  room_cells := A.room_cells
  calloc := by rw [rt_other _ (by decide)]; exact A.calloc
  free := by rw [rt_other _ (by decide)]; exact A.free

/-! ## New objects -/

theorem putHead_cells (m : ByteMem) (p t e c : Nat) :
    (putHead m p t e c).allocs = m.allocs ∧ (putHead m p t e c).nextAlloc = m.nextAlloc :=
  ⟨(writeBytes_allocs _ _ _).1.trans (writeBytes_allocs _ _ _).1,
    (writeBytes_allocs _ _ _).2.trans (writeBytes_allocs _ _ _).2⟩

theorem word_length (n x : Nat) : (ByteMem.initBytes (ByteMem.natToLEBytes n x)).length = n := by
  rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _

theorem putHead_outside (m : ByteMem) (p t e c a : Nat) (h : a < p ∨ p + 24 ≤ a) :
    (putHead m p t e c).readByte a = m.readByte a := by
  refine (readByte_writeBytes_outside _ _ _ _ ?_).trans (readByte_writeBytes_outside _ _ _ _ ?_)
  · rw [word8, word_length]; omega
  · show _ ∨ p + 8 ≤ a; omega

theorem firstWord_reads (m : ByteMem) (p t e : Nat) : ∀ i, i < 8 →
    (m.writeBytesAt p (firstWord t e)).readByte (p + i) = (firstWord t e)[i]! := by
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [firstWord, ByteMem.writeBytesAt, readByte_writeAt, Nat.add_assoc]

theorem putHead_head (m : ByteMem) (p t e c : Nat) (hc : c < 2 ^ 64) : Head (putHead m p t e c) p t e c := by
  have h : ∀ i, i < 8 → (putHead m p t e c).readByte (p + i) = (firstWord t e)[i]! := fun i hi =>
    (readByte_writeBytes_outside _ _ _ _ (by omega)).trans (firstWord_reads m p t e i hi)
  refine ⟨?_, h 6 (by decide), h 7 (by decide), read_count _ _ _ hc⟩
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have : (putHead m p t e c).readBytesAt p 4 = [.init 1, .init 0, .init 0, .init 0] := by
    show [(putHead m p t e c).readByte (p + 0), (putHead m p t e c).readByte (p + 1),
      (putHead m p t e c).readByte (p + 2), (putHead m p t e c).readByte (p + 3)] = _
    rw [h0, h1, h2, h3]; rfl
  rw [this]; decide

theorem makes_model {A : Allocator} (hR : A.Room = BumpRoom) {g : GlobalSym} {stride tag elem : Nat}
    (hs : 0 < stride) (hg : ∀ args m, (withRt A).oracle g args m = makeObj stride tag elem args m) :
    Makes (withRt A) g stride tag elem where
  make := by
    intro m c r hw hc hr
    have hc' : c < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left c hs) hc
    have hr : BumpRoom (r + allocCost (24 + stride * c)) m := by rw [← hR]; exact hr
    have e1 : (BitVec.ofNat 64 (2 * c + 1)).toNat / 2 = c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have e2 : (BitVec.ofNat 64 (24 + stride * c)).toNat = 24 + stride * c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨k, m', h1, _, h3, h4, h5, h6, h7, _, h9, h10⟩ :=
      bump_calloc_any m (BitVec.ofNat 64 (24 + stride * c)) r (by rw [e2]; exact hr)
    rw [e2] at h5
    have hb : k.base < 2 ^ 64 := by have := h3.1; have := h3.2.2; omega
    have ek : (BitVec.ofNat 64 k.base).toNat = k.base := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    obtain ⟨a1, a2⟩ := putHead_cells m' k.base tag elem c
    refine ⟨k, putHead m' k.base tag elem c, ?_, h3, ?_, h4, h5, h6, a1.trans h7,
      putHead_head _ _ _ _ _ (by omega), fun k' hk' _ a ha => ?_, ?_⟩
    · rw [hg]; simp only [makeObj, e1, h1, ek]
    · have := bump_base hb h1; omega
    · refine (putHead_outside _ _ _ _ _ _ ?_).trans (h9 k' hk' trivial a ha)
      have := h6 k' hk'
      unfold Apart at this; unfold In at ha; omega
    · show A.Room r _
      rw [hR]; exact ⟨by rw [a1, a2]; exact h10.1, by rw [a2]; exact h10.2⟩

/-! ## Giving back -/

theorem refCount_congr {m m' : ByteMem} {p : Nat} (h : ∀ a, p ≤ a → a < p + 4 → m'.readByte a = m.readByte a) :
    refCount m' p = refCount m p := by
  unfold refCount; rw [readBytes_congr h]

theorem refCount_put (m : ByteMem) (p c : Nat) (hc : c < 2 ^ 32) :
    refCount (m.writeBytesAt p (word4 c)) p = some c := by
  have := ByteMem.readBytesAt_writeBytesAt_same m p (word4 c)
  rw [word4, word_length] at this
  unfold refCount word4
  rw [this, ByteMem.bytesToNat?_initBytes, ByteMem.natFromLEBytes_natToLEBytes_general, Nat.mod_eq_of_lt hc]

/-- Each object is live, and its count is 0 or covers the references in `ps`. -/
def CountRefs (m : ByteMem) (ps : List Ptr) : Prop :=
  ∀ p ∈ ps, (∃ k ∈ m.allocs, k.base = p.toNat ∧ 24 ≤ k.size) ∧
    ∃ c, refCount m p.toNat = some c ∧ c < 2 ^ 32 ∧ (c = 0 ∨ ps.count p ≤ c)

theorem CountRefs.keep {m m' : ByteMem} {ps : List Ptr} (h : CountRefs m ps)
    (h1 : ∀ k ∈ m.allocs, k ∈ m'.allocs) (h2 : Keeps (fun _ => True) m m') : CountRefs m' ps :=
  fun p hp => by
    obtain ⟨⟨k, a1, a2, a3⟩, c, b1, b2⟩ := h p hp
    refine ⟨⟨k, h1 k a1, a2, a3⟩, c, ?_, b2⟩
    exact (refCount_congr fun a x y => h2 k a1 trivial a ⟨by omega, by omega⟩).trans b1

theorem base_unique {m : ByteMem} (hm : WF m) {k k' : AllocBlock} (h : k ∈ m.allocs) (h' : k' ∈ m.allocs)
    (hn : k.base ≠ k'.base) : Apart k k' := by
  have h1 := (hm.sane k h).1
  have h2 := (hm.sane k' h').1
  apply Classical.byContradiction
  intro ha
  unfold Apart at ha
  have : ∃ a, In a k ∧ In a k' := ⟨max k.base k'.base, by unfold In; omega, by unfold In; omega⟩
  obtain ⟨a, a1, a2⟩ := this
  exact hn (congrArg AllocBlock.base (hm.eq_of_in h h' a1 a2))

theorem decObj_ok {m : ByteMem} {p : Ptr} {ps : List Ptr} (hm : WF m) (h : CountRefs m (p :: ps)) :
    ∃ m', decObj [.ptr p] m = some ⟨none, m'⟩ ∧ CountRefs m' ps ∧ m'.allocs.Sublist m.allocs ∧
    (∀ k ∈ m.allocs, k.base ≠ p.toNat → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) ∧
    (∀ k ∈ m.allocs, k.base = p.toNat → p ∈ ps →
      k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m'.readByte a = m.readByte a) := by
  obtain ⟨⟨k, k1, k2, k3⟩, c, c1, c2, c3⟩ := h p (List.mem_cons_self ..)
  rw [List.count_cons_self] at c3
  have hrest : ∀ q ∈ ps, (∃ k ∈ m.allocs, k.base = q.toNat ∧ 24 ≤ k.size) ∧
      ∃ c, refCount m q.toNat = some c ∧ c < 2 ^ 32 ∧ (c = 0 ∨ ps.count q ≤ c) := fun q hq => by
    obtain ⟨a, c, b1, b2, b3⟩ := h q (List.mem_cons_of_mem _ hq)
    refine ⟨a, c, b1, b2, b3.imp id fun h => ?_⟩
    rw [List.count_cons] at h; omega
  match c, c1, c2, c3 with
  | 0, c1, _, _ =>
    exact ⟨m, by simp only [decObj, c1, Option.map_some], hrest, .refl _, fun k hk _ => ⟨hk, fun _ _ => rfl⟩,
      fun k hk _ _ => ⟨hk, fun _ _ _ => rfl⟩⟩
  | 1, c1, _, c3 =>
    have hn : p ∉ ps := by
      rcases c3 with c3 | c3
      · omega
      · exact List.count_eq_zero.mp (by omega)
    refine ⟨dropBlock m p.toNat, by simp only [decObj, c1, Option.map_some], fun q hq => ?_,
      List.filter_sublist, fun k hk hb => ⟨List.mem_filter.mpr ⟨hk, by simpa using hb⟩, fun _ _ => rfl⟩,
      fun _ _ _ hp => (hn hp).elim⟩
    obtain ⟨⟨k, a1, a2, a3⟩, b⟩ := hrest q hq
    refine ⟨⟨k, List.mem_filter.mpr ⟨a1, ?_⟩, a2, a3⟩, b⟩
    have : k.base ≠ p.toNat := fun e => hn (BitVec.eq_of_toNat_eq (a2.symm.trans e) ▸ hq)
    simpa using this
  | c + 2, c1, c2, c3 =>
    have out : ∀ a, a < p.toNat ∨ p.toNat + 4 ≤ a →
        (m.writeBytesAt p.toNat (word4 (c + 1))).readByte a = m.readByte a := fun a ha =>
      readByte_writeBytes_outside _ _ _ _ (by rw [word4, word_length]; exact ha)
    have al := (writeBytes_allocs m p.toNat (word4 (c + 1))).1
    refine ⟨m.writeBytesAt p.toNat (word4 (c + 1)), by simp only [decObj, c1, Option.map_some],
      fun q hq => ?_, by rw [al]; exact .refl _, fun k' hk' hb => ⟨by rw [al]; exact hk', fun a ha => out a ?_⟩,
      fun k' hk' hb _ => ⟨by rw [al]; exact hk', fun a _ ha => out a (by omega)⟩⟩
    · obtain ⟨⟨k', a1, a2, a3⟩, b⟩ := hrest q hq
      refine ⟨⟨k', by rw [al]; exact a1, a2, a3⟩, ?_⟩
      by_cases e : q = p
      · subst e
        exact ⟨c + 1, refCount_put _ _ _ (by omega), by omega, .inr (by omega)⟩
      · obtain ⟨c', b1, b2⟩ := b
        have hne : k'.base ≠ k.base := fun h => e (BitVec.eq_of_toNat_eq (by omega))
        have := base_unique hm a1 k1 hne
        unfold Apart at this
        exact ⟨c', (refCount_congr fun a x y => out a (by omega)).trans b1, b2⟩
    · have := base_unique hm hk' k1 (by omega)
      unfold Apart at this; unfold In at ha; omega

/-- **The assumptions can be met**, together with any allocator that counts room like `bump`. -/
def runtimeModel (A : Allocator) (hR : A.Room = BumpRoom) : Runtime (withRt A) where
  array := makes_model hR (by decide) fun _ _ => rfl
  bytes := makes_model hR (by decide) fun _ _ => rfl
  refs := {
    Refs := CountRefs
    keep := fun h h1 h2 => h.keep h1 h2
    drop := fun hm h => decObj_ok hm h }

end LeanNative.Loop
