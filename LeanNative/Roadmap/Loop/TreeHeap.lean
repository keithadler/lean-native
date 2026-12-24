import LeanNative.Roadmap.Loop.TreeWalkTwo
import LeanNative.Roadmap.Loop.WrapRuntime

/-!
# Tree objects with reference counts

`Heap m O H`: the memory `m` holds the objects `O`, and `H` lists the references to them from elsewhere, one entry for
each reference: those of the running code and those of the rest of the program. A positive count is the number of
references, counted in `H` and in the fields of `O`. Nothing is said of the other counts: 0 marks a persistent object,
and a negative one an object that other threads may use.

`Den n O t p`: the reference `p` stands for the tree `t`; with `n = true` no count on the way is negative.

This file has no code in it. It shows what the three things the code does (rewrite an object with one owner, add new
objects, give back one reference) do to the trees of all other references: nothing.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

abbrev LeafC (m : ByteMem) (p : Ptr) (c : BitVec 32) (v : BitVec 32) : Prop :=
  Obj m p 16 [(0, .int .i32, .bits .i32 c), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 v)]
abbrev NodeC (m : ByteMem) (p : Ptr) (c : BitVec 32) (k : BitVec 8) (a b : Ptr) : Prop :=
  Obj m p 24 [(0, .int .i32, .bits .i32 c), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr a), (16, ptrTy, .ptr b)]

/-- What is in an object, besides its count. -/
inductive Cont where
  | leaf (v : BitVec 32)
  | node (k : BitVec 8) (a b : Ptr)

def Cont.kids : Cont → List Ptr
  | .leaf _ => []
  | .node _ a b => [a, b]

structure Slot where
  ptr : Ptr
  count : BitVec 32
  cont : Cont

/-- The object is in memory. -/
def Slot.Is (m : ByteMem) (e : Slot) : Prop :=
  match e.cont with
  | .leaf v => LeafC m e.ptr e.count v
  | .node k a b => NodeC m e.ptr e.count k a b

def keys (O : List Slot) : List Ptr := O.map (·.ptr)
def kids (O : List Slot) : List Ptr := O.flatMap (·.cont.kids)

/-- The number of references to `p`. -/
def refs (O : List Slot) (H : List Ptr) (p : Ptr) : Nat := (H ++ kids O).count p

/-- A live block begins at `p`. -/
def Live (m : ByteMem) (p : Ptr) : Prop := ∃ k ∈ m.allocs, k.base = p.toNat

/-- The count of an object that belongs to one thread, or 0. -/
def nonneg (c : BitVec 32) : Bool := c.ult 0x80000000#32

structure Heap (m : ByteMem) (O : List Slot) (H : List Ptr) : Prop where
  wf : WF m
  dist : (keys O).Nodup
  is : ∀ e ∈ O, e.Is m
  count : ∀ e ∈ O, nonneg e.count = true → e.count ≠ 0#32 → e.count.toNat = refs O H e.ptr
  live : ∀ p ∈ H ++ kids O, Live m p

inductive Den (n : Bool) (O : List Slot) : Tree → Ptr → Prop where
  | leaf {p c v} (h : ⟨p, c, .leaf v⟩ ∈ O) (hc : n = true → nonneg c = true) : Den n O (.leaf v) p
  | node {k l r p c a b} (h : ⟨p, c, .node k a b⟩ ∈ O) (hc : n = true → nonneg c = true) (hk : k ≠ 0#8)
      (hl : Den n O l a) (hr : Den n O r b) : Den n O (.node k l r) p

def size : Tree → Nat
  | .leaf _ => 1
  | .node _ l r => size l + size r + 1

/-! ## Lists -/

theorem kids_perm {O O' : List Slot} (h : O.Perm O') : (kids O).Perm (kids O') := h.flatMap_right _

theorem refs_perm {O O' : List Slot} {H H' : List Ptr} (h : O.Perm O') (h' : H.Perm H') (p : Ptr) : refs O H p = refs O' H' p :=
  (h'.append (kids_perm h)).count_eq p

theorem refs_cons (e : Slot) (O : List Slot) (H : List Ptr) (p : Ptr) : refs (e :: O) H p = refs O (e.cont.kids ++ H) p := by
  simp only [refs, kids, List.flatMap_cons, List.count_append]; omega

theorem refs_ref (O : List Slot) (q : Ptr) (H : List Ptr) (p : Ptr) :
    refs O (q :: H) p = refs O H p + if q == p then 1 else 0 := by
  simp only [refs, List.cons_append, List.count_cons]

theorem perm_of_mem {α : Type} {x : α} {l : List α} (h : x ∈ l) : ∃ l', l.Perm (x :: l') := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t, List.perm_middle⟩

theorem mem_keys {O : List Slot} {e : Slot} (h : e ∈ O) : e.ptr ∈ keys O := List.mem_map_of_mem h

theorem slot_eq {O : List Slot} (h : (keys O).Nodup) {e e' : Slot} (h1 : e ∈ O) (h2 : e' ∈ O) (hp : e.ptr = e'.ptr) : e = e' := by
  induction O with
  | nil => cases h1
  | cons x O ih =>
    have h : x.ptr ∉ keys O ∧ (keys O).Nodup := List.nodup_cons.mp h
    rcases List.mem_cons.mp h1 with rfl | h3 <;> rcases List.mem_cons.mp h2 with rfl | h4
    · rfl
    · exact absurd (hp ▸ mem_keys h4) h.1
    · exact absurd (hp ▸ mem_keys h3) h.1
    · exact ih h.2 h3 h4

/-! ## Trees -/

/-- Objects may change their counts, and there may be more of them. -/
theorem Den.mono {n : Bool} {O O' : List Slot}
    (h : ∀ e ∈ O, ∃ c, ⟨e.ptr, c, e.cont⟩ ∈ O' ∧ (nonneg e.count = true → nonneg c = true)) {t p} (d : Den n O t p) : Den n O' t p := by
  induction d with
  | leaf h1 hc => obtain ⟨c, h2, h3⟩ := h _ h1; exact .leaf h2 fun hn => h3 (hc hn)
  | node h1 hc hk _ _ il ir => obtain ⟨c, h2, h3⟩ := h _ h1; exact .node h2 (fun hn => h3 (hc hn)) hk il ir

theorem Den.sub {n : Bool} {O O' : List Slot} (h : ∀ e ∈ O, e ∈ O') {t p} (d : Den n O t p) : Den n O' t p :=
  d.mono fun e he => ⟨e.count, h e he, id⟩

/-- An object to which nothing refers is not on the way. -/
theorem Den.drop {n : Bool} {O O' : List Slot} {e : Slot} (hp : O.Perm (e :: O')) (hk : ∀ x ∈ kids O', x ≠ e.ptr) {t p}
    (d : Den n O t p) (h : p ≠ e.ptr) : Den n O' t p := by
  have go : ∀ {s : Slot}, s ∈ O → s.ptr ≠ e.ptr → s ∈ O' := fun h1 h2 => by
    rcases List.mem_cons.mp (hp.subset h1) with rfl | h3
    · exact absurd rfl h2
    · exact h3
  have kid : ∀ {s : Slot}, s ∈ O' → ∀ x ∈ s.cont.kids, x ≠ e.ptr := fun h1 x hx => hk x (List.mem_flatMap.mpr ⟨_, h1, hx⟩)
  induction d with
  | leaf h1 hc => exact .leaf (go h1 h) hc
  | node h1 hc hk' _ _ il ir =>
    have h2 := go h1 h
    exact .node h2 hc hk' (il (kid h2 _ (by simp [Cont.kids]))) (ir (kid h2 _ (by simp [Cont.kids])))

theorem Den.any {n : Bool} {O t p} (d : Den n O t p) : Den false O t p := by
  induction d with
  | leaf h _ => exact .leaf h nofun
  | node h _ hk _ _ il ir => exact .node h nofun hk il ir

/-! ## Memory -/

theorem Slot.Is.obj {m : ByteMem} {e : Slot} (h : e.Is m) : ∃ sz fs, Obj m e.ptr sz fs ∧ (0, .int .i32, .bits .i32 e.count) ∈ fs := by
  obtain ⟨p, c, x⟩ := e
  cases x with
  | leaf v => exact ⟨_, _, h, .head _⟩
  | node k a b => exact ⟨_, _, h, .head _⟩

theorem Slot.Is.live {m : ByteMem} {e : Slot} (h : e.Is m) : Live m e.ptr := by
  obtain ⟨_, _, o, _⟩ := h.obj
  obtain ⟨k, k1, k2, _⟩ := o.live
  exact ⟨k, k1, k2⟩

theorem Slot.Is.congr {m m' : ByteMem} {e : Slot} (hm : WF m) (h : e.Is m) {X : List Ptr} (ht : Touch X m m') (hp : e.ptr ∉ X) :
    e.Is m' := by
  obtain ⟨p, c, x⟩ := e
  cases x with
  | leaf v => exact Obj.congr hm h ht hp
  | node k a b => exact Obj.congr hm h ht hp

theorem Live.touch {m m' : ByteMem} {X : List Ptr} {p : Ptr} (h : Live m p) (ht : Touch X m m') : Live m' p := by
  obtain ⟨k, k1, k2⟩ := h
  exact ⟨k, ht.1 k k1, k2⟩

theorem Heap.move {m m' : ByteMem} {O H} (h : Heap m O H) {X : List Ptr} (ht : Touch X m m') (hm : WF m') (hx : ∀ x ∈ X, x ∉ keys O) :
    Heap m' O H :=
  ⟨hm, h.dist, fun e he => (h.is e he).congr h.wf ht fun hq => hx _ hq (mem_keys he), h.count, fun p hp => (h.live p hp).touch ht⟩

theorem Heap.perm {m : ByteMem} {O O' H H'} (h : Heap m O H) (hO : O.Perm O') (hH : H.Perm H') : Heap m O' H' :=
  ⟨h.wf, (hO.map _).nodup_iff.mp h.dist, fun e he => h.is e (hO.symm.subset he),
    fun e he h1 h2 => (h.count e (hO.symm.subset he) h1 h2).trans (refs_perm hO hH _),
    fun p hp => h.live p ((hH.append (kids_perm hO)).symm.subset hp)⟩

/-- **Take out an object with one owner**: nothing else refers to it. -/
theorem Heap.take {m : ByteMem} {O : List Slot} {q : Ptr} {x : Cont} {H : List Ptr} (h : Heap m O (q :: H)) (hq : ⟨q, 1#32, x⟩ ∈ O) :
    ∃ O', O.Perm (⟨q, 1#32, x⟩ :: O') ∧ Heap m O' (x.kids ++ H) ∧ q ∉ keys O' ∧ refs O' (x.kids ++ H) q = 0 := by
  obtain ⟨O', hO⟩ := perm_of_mem hq
  have h' := h.perm hO (.refl _)
  have hd : q ∉ keys O' ∧ (keys O').Nodup := List.nodup_cons.mp h'.dist
  have h0 : refs O' (x.kids ++ H) q = 0 := by
    have := h'.count _ (List.mem_cons_self ..) (show nonneg 1#32 = true by decide) (show 1#32 ≠ 0#32 by decide)
    rw [refs_ref, refs_cons] at this
    simp at this
    exact this
  refine ⟨O', hO, ⟨h.wf, hd.2, fun e he => h'.is e (List.mem_cons_of_mem _ he), fun e he h1 h2 => ?_, fun p hp => h'.live p ?_⟩, hd.1, h0⟩
  · rw [h'.count e (List.mem_cons_of_mem _ he) h1 h2, refs_ref, refs_cons]
    have : q ≠ e.ptr := fun e' => hd.1 (e' ▸ mem_keys he)
    simp [this]
  · simp only [kids, List.flatMap_cons, List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with (hp | hp) | hp <;> simp [hp]

/-- **Add an object with one owner.** -/
theorem Heap.add {m : ByteMem} {O : List Slot} {q : Ptr} {x : Cont} {H : List Ptr} (h : Heap m O (x.kids ++ H)) (hq : q ∉ keys O)
    (h0 : refs O (x.kids ++ H) q = 0) (hi : (⟨q, 1#32, x⟩ : Slot).Is m) : Heap m (⟨q, 1#32, x⟩ :: O) (q :: H) := by
  refine ⟨h.wf, List.nodup_cons.mpr ⟨hq, h.dist⟩, fun e he => ?_, fun e he h1 h2 => ?_, fun p hp => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact hi
    · exact h.is e he
  · rw [refs_ref, refs_cons]
    rcases List.mem_cons.mp he with rfl | he
    · simp [h0]
    · have : q ≠ e.ptr := fun e' => hq (e' ▸ mem_keys he)
      simp [this, h.count e he h1 h2]
  · simp only [kids, List.flatMap_cons, List.mem_append, List.mem_cons] at hp
    rcases hp with (rfl | hp) | hp | hp
    · exact hi.live
    · exact h.live p (by simp [hp])
    · exact h.live p (by simp [hp])
    · exact h.live p (List.mem_append_right _ hp)

theorem refs_new {m : ByteMem} {O H} (h : Heap m O H) {q : Ptr} (hq : ¬ Live m q) : refs O H q = 0 :=
  List.count_eq_zero.mpr fun h1 => hq (h.live q h1)

theorem keys_live {m : ByteMem} {O H} (h : Heap m O H) {q : Ptr} (hq : q ∈ keys O) : Live m q := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact (h.is e he).live

theorem not_kid {O : List Slot} {H : List Ptr} {q : Ptr} (h : refs O H q = 0) : (∀ x ∈ kids O, x ≠ q) ∧ ∀ x ∈ H, x ≠ q := by
  have := List.count_eq_zero.mp h
  exact ⟨fun x hx e => this (List.mem_append_right _ (e ▸ hx)), fun x hx e => this (List.mem_append_left _ (e ▸ hx))⟩

/-- **Give back one reference** to an object that is persistent or has more. -/
theorem Heap.less {m m' : ByteMem} {O : List Slot} {p : Ptr} {c c' : BitVec 32} {x : Cont} {H : List Ptr} (h : Heap m (⟨p, c, x⟩ :: O) (p :: H))
    (hc : nonneg c = true) (h' : c = 0#32 ∧ c' = 0#32 ∨ c ≠ 0#32 ∧ c' = c - 1#32) (ht : Touch [p] m m') (hm : WF m')
    (hi : (⟨p, c', x⟩ : Slot).Is m') : Heap m' (⟨p, c', x⟩ :: O) H := by
  have hd : p ∉ keys O ∧ (keys O).Nodup := List.nodup_cons.mp h.dist
  refine ⟨hm, h.dist, fun e he => ?_, fun e he h1 h2 => ?_, fun q hq => (h.live q ?_).touch ht⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact hi
    · exact (h.is e (List.mem_cons_of_mem _ he)).congr h.wf ht fun h1 => hd.1 (List.mem_singleton.mp h1 ▸ mem_keys he)
  · rcases List.mem_cons.mp he with rfl | he
    · rcases h' with ⟨_, rfl⟩ | ⟨h3, rfl⟩
      · exact absurd rfl h2
      · have := h.count _ (List.mem_cons_self ..) hc h3
        rw [refs_ref, refs_cons] at this
        rw [refs_cons]
        simp only [beq_self_eq_true, ite_true] at this
        show (c - 1#32).toNat = refs O (x.kids ++ H) p
        have h4 : c.toNat < 2 ^ 32 := c.isLt
        rw [BitVec.toNat_sub]
        change c.toNat = refs O (x.kids ++ H) p + 1 at this
        simp; omega
    · have := h.count e (List.mem_cons_of_mem _ he) h1 h2
      have hn : p ≠ e.ptr := fun e' => hd.1 (e' ▸ mem_keys he)
      rw [refs_ref, refs_cons] at this
      rw [refs_cons, this]
      simp [hn]
  · simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with hq | hq
    · exact .inl (.inr hq)
    · exact .inr hq

/-! ## The size in the header

Bytes 4 and 5 of an object hold its size (`m_cs_sz` of `lean.h`). The code never reads them, but the runtime does
(`lean_object_byte_size`), so a new object must have them right. For the objects of the caller nothing is assumed: the walk
leaves bytes 4 to 7 of every object as they are (`Hdr`). -/

/-- Live blocks stay live and keep their bytes 4 to 7. -/
def Hdr (m m' : ByteMem) : Prop :=
  ∀ k ∈ m.allocs, k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 4 ≤ a → a < k.base + 8 → m'.readByte a = m.readByte a

theorem Hdr.refl (m : ByteMem) : Hdr m m := fun _ h => ⟨h, fun _ _ _ _ => rfl⟩

theorem Hdr.trans {a b c : ByteMem} (h : Hdr a b) (h' : Hdr b c) : Hdr a c := fun k hk =>
  ⟨(h' k (h k hk).1).1, fun x h1 h2 h3 => ((h' k (h k hk).1).2 x h1 h2 h3).trans ((h k hk).2 x h1 h2 h3)⟩

theorem Touch.hdr {m m' : ByteMem} (h : Touch [] m m') : Hdr m m' := fun k hk => ⟨h.1 k hk, fun a ha _ _ => h.2 k hk nofun a ha⟩

/-- A write outside bytes 4 to 7. -/
theorem _root_.LeanNative.Loop.Tree.Two.Obj.hdr {m p sz fs} (hm : WF m) (h : Obj m p sz fs) {i : Nat} {t : LLVMType} {u : LLVMVal} (hu : Fit t u)
    (h0 : 0 < t.byteSize) (hi : i + t.byteSize ≤ sz) (hd : i + t.byteSize ≤ 4 ∨ 8 ≤ i) : Hdr m (storeTypedVal m (offset p i) t u) := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  have o := h.off hm (i := i) (by omega)
  refine fun k' hk' => ⟨by rw [(store_allocs ..).1]; exact hk', fun a ha h1 h2 => read_outside hu ?_⟩
  rw [o]
  by_cases e : k'.base = k.base
  · omega
  · have := base_unique hm hk' k1 e
    unfold Apart at this; unfold In at ha
    omega

/-- The header of the object at `p` has the size that belongs to its number of fields: 16 for a leaf, 24 for a node. -/
def Sized (m : ByteMem) (p : Ptr) : Prop :=
  Obj m p 16 [(4, .int .i16, .bits .i16 16#16), (6, .int .i8, .bits .i8 0#8)] ∨
  Obj m p 24 [(4, .int .i16, .bits .i16 24#16), (6, .int .i8, .bits .i8 2#8)]

theorem Sized.leaf {m p c v} (h : Sized m p) (o : LeafC m p c v) : loadVal m (offset p 4) (.int .i16) = .bits .i16 16#16 := by
  rcases h with h | h
  · exact (h.fld _ (.head _)).2.2
  · have h1 := (h.fld (6, .int .i8, .bits .i8 2#8) (by simp)).2.2
    rw [(o.fld (6, .int .i8, .bits .i8 0#8) (by simp)).2.2] at h1
    cases h1

theorem Sized.node {m p c k a b} (h : Sized m p) (o : NodeC m p c k a b) : loadVal m (offset p 4) (.int .i16) = .bits .i16 24#16 := by
  rcases h with h | h
  · have h1 := (h.fld (6, .int .i8, .bits .i8 0#8) (by simp)).2.2
    rw [(o.fld (6, .int .i8, .bits .i8 2#8) (by simp)).2.2] at h1
    cases h1
  · exact (h.fld _ (.head _)).2.2

theorem Sized.live {m p} (h : Sized m p) : Live m p := by
  rcases h with h | h <;> (obtain ⟨k, k1, k2, _⟩ := h.live; exact ⟨k, k1, k2⟩)

theorem Sized.congr {m m' : ByteMem} {p : Ptr} (hm : WF m) (h : Sized m p) {X : List Ptr} (ht : Touch X m m') (hp : p ∉ X) : Sized m' p :=
  h.imp (·.congr hm ht hp) (·.congr hm ht hp)

theorem _root_.LeanNative.Loop.Tree.Two.Obj.keep {m m' : ByteMem} {p sz fs} (hm : WF m) (h : Obj m p sz fs) (ht : Hdr m m') (hf : ∀ f ∈ fs, 4 ≤ f.1 ∧ f.1 + f.2.1.byteSize ≤ 8) :
    Obj m' p sz fs := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  refine ⟨⟨k, (ht k k1).1, k2, k3, k4⟩, fun f hf' => ?_⟩
  obtain ⟨f1, f2, f3⟩ := h.fld f hf'
  have := hf f hf'
  have o := h.off hm (i := f.1) (by omega)
  exact ⟨f1, f2, (loadVal_congr fun a h1 h2 => (ht k k1).2 a ⟨by omega, by omega⟩ (by omega) (by omega)).trans f3⟩

theorem Sized.keep {m m' : ByteMem} {p : Ptr} (hm : WF m) (h : Sized m p) (ht : Hdr m m') : Sized m' p :=
  h.imp (·.keep hm ht (by simp [LLVMType.byteSize, IntWidth.byteSize])) (·.keep hm ht (by simp [LLVMType.byteSize, IntWidth.byteSize]))

/-! ## The result of the walk -/

/-- One reference to `p` has been turned into one to `r`, which stands for the tree `t`; all other references stand for
the trees they stood for, and nothing outside the objects `O` has changed. No header of an old object has changed but for
the count, and the header of each new object has the right size. -/
structure Done (A : Allocator) (m : ByteMem) (O : List Slot) (H : List Ptr) (p : Ptr) (t : Tree) (R : Nat)
    (m' : ByteMem) (O' : List Slot) (r : Ptr) : Prop where
  heap : Heap m' O' (r :: H)
  den : Den true O' t r
  keep : ∀ y ∈ H, ∀ n t', Den n O t' y → Den n O' t' y
  touch : Touch (keys O) m m'
  kept : ∀ x ∈ keys O, x ∈ keys O'
  new : ∀ x ∈ keys O', x ∈ keys O ∨ ¬ Live m x
  same : ∀ x, Live m x → x ∉ keys O → refs O' (r :: H) x = refs O (p :: H) x
  room : A.Room R m'
  hdr : Hdr m m'
  size : ∀ x ∈ keys O', x ∈ keys O ∨ Sized m' x

/-- New objects `N` hold the tree `t`; the old ones are as before. -/
structure Copied (A : Allocator) (m : ByteMem) (O : List Slot) (H : List Ptr) (t : Tree) (R : Nat)
    (m' : ByteMem) (N : List Slot) (r : Ptr) : Prop where
  heap : Heap m' (N ++ O) (r :: H)
  den : Den true N t r
  touch : Touch [] m m'
  new : ∀ x ∈ keys N, ¬ Live m x
  same : ∀ x, Live m x → refs (N ++ O) (r :: H) x = refs O H x
  room : A.Room R m'
  size : ∀ x ∈ keys N, Sized m' x

theorem keys_append (O O' : List Slot) : keys (O ++ O') = keys O ++ keys O' := List.map_append

variable {A : Allocator}

/-- One new object. -/
theorem Copied.one {m m' : ByteMem} {O H} {q : Ptr} {v : BitVec 32} {R : Nat} (h : Heap m O H) (hq : ¬ Live m q) (ht : Touch [q] m m')
    (hm : WF m') (hi : (⟨q, 1#32, .leaf v⟩ : Slot).Is m') (hz : Sized m' q) (hr : A.Room R m') : Copied A m O H (.leaf v) R m' [⟨q, 1#32, .leaf v⟩] q := by
  have hk : q ∉ keys O := fun h1 => hq (keys_live h h1)
  have h1 := h.move ht hm fun x hx => List.mem_singleton.mp hx ▸ hk
  refine ⟨Heap.add (x := .leaf v) h1 hk (refs_new h hq) hi, .leaf (List.mem_singleton.mpr rfl) fun _ => by show nonneg 1#32 = true; decide,
    ⟨ht.1, fun k hk _ => ht.2 k hk fun x hx e => hq ⟨k, hk, List.mem_singleton.mp hx ▸ e⟩⟩,
    fun x hx => List.mem_singleton.mp hx ▸ hq, fun x hx => ?_, hr, fun x hx => List.mem_singleton.mp hx ▸ hz⟩
  have : q ≠ x := fun e => hq (e ▸ hx)
  show refs (⟨q, 1#32, .leaf v⟩ :: O) (q :: H) x = _
  rw [refs_ref, refs_cons]
  simp [this, Cont.kids]

theorem Copied.node {m m1 m2 m3 : ByteMem} {O H} {l r : Tree} {a b q : Ptr} {N N' : List Slot} {k : BitVec 8} {R R' R'' : Nat}
    (h : Copied A m O H l R m1 N a) (h' : Copied A m1 (N ++ O) (a :: H) r R' m2 N' b)
    (hk : k ≠ 0#8) (hq : ¬ Live m2 q) (ht : Touch [q] m2 m3) (hm : WF m3)
    (hi : (⟨q, 1#32, .node k a b⟩ : Slot).Is m3) (hz : Sized m3 q) (hr : A.Room R'' m3) :
    Copied A m O H (.node k l r) R'' m3 (⟨q, 1#32, .node k a b⟩ :: (N' ++ N)) q := by
  have hkq : q ∉ keys (N' ++ (N ++ O)) := fun h1 => hq (keys_live h'.heap h1)
  have h1 := h'.heap.move ht hm fun x hx => List.mem_singleton.mp hx ▸ hkq
  have ht2 : Touch [] m m2 := h.touch.trans h'.touch nofun nofun
  have h2 := h1.perm (H' := (Cont.node k a b).kids ++ H) (.refl _) (.swap ..)
  have r2 := (refs_perm (.refl _) (.swap a b H) q).symm.trans (refs_new h'.heap hq)
  refine ⟨?_, .node (List.mem_cons_self ..) (fun _ => by show nonneg 1#32 = true; decide) hk (h.den.sub (by simp +contextual)) (h'.den.sub (by simp +contextual)),
    ⟨fun k hk => ht.1 k (ht2.1 k hk), fun k hk hx a ha => (ht.2 k (ht2.1 k hk) (fun x hx e => hq ⟨k, ht2.1 k hk, List.mem_singleton.mp hx ▸ e⟩) a ha).trans (ht2.2 k hk hx a ha)⟩,
    fun x hx => ?_, fun x hx => ?_, hr, fun x hx => ?_⟩
  · have := h2.add (x := .node k a b) hkq r2 hi
    rwa [← List.append_assoc] at this
  · simp only [keys, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact fun hl => hq (hl.touch ht2)
    · exact fun hl => h'.new x hx (hl.touch h.touch)
    · exact h.new x hx
  · have : q ≠ x := fun e => hq ((e ▸ hx).touch ht2)
    have e2 := h'.same x (hx.touch h.touch)
    rw [h.same x hx] at e2
    rw [← e2, List.cons_append, refs_ref, refs_cons, List.append_assoc]
    simp only [beq_eq_false_iff_ne.mpr this]
    exact refs_perm (.refl _) (.swap ..) x
  · simp only [keys, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hx
    have up : ∀ {y}, Sized m2 y → Sized m3 y := fun {y} hy =>
      hy.congr h'.heap.wf ht fun e => hq (List.mem_singleton.mp e ▸ hy.live)
    rcases hx with rfl | hx | hx
    · exact hz
    · exact up (h'.size x hx)
    · exact up ((h.size x hx).congr h.heap.wf h'.touch nofun)

/-- After the copy of a shared object, one reference to it is given back. -/
theorem Copied.done {m m1 m2 : ByteMem} {O H} {p r : Ptr} {t : Tree} {N : List Slot} {R : Nat} (h : Copied A m O (p :: H) t R m1 N r)
    {c c' : BitVec 32} {x : Cont} (hO : ⟨p, c, x⟩ ∈ O)
    (hc : nonneg c = true) (h' : c = 0#32 ∧ c' = 0#32 ∨ c ≠ 0#32 ∧ c' = c - 1#32) (ht : Touch [p] m1 m2) (hh : Hdr m1 m2) (hm : WF m2)
    (hi : (⟨p, c', x⟩ : Slot).Is m2) (hr : A.Room R m2) : ∃ O', Done A m O H p t R m2 O' r := by
  obtain ⟨O1, hp⟩ := perm_of_mem hO
  have pN : (N ++ O).Perm (⟨p, c, x⟩ :: (N ++ O1)) := (hp.append_left N).trans List.perm_middle
  have h1 := (h.heap.perm pN (.swap p r H)).less hc h' ht hm hi
  have hc' : nonneg c' = true := by
    rcases h' with ⟨_, rfl⟩ | ⟨h3, rfl⟩
    · decide
    · unfold nonneg at *; rw [BitVec.ult, decide_eq_true_eq] at *
      have : c.toNat ≠ 0 := fun e => h3 (BitVec.eq_of_toNat_eq e)
      rw [BitVec.toNat_sub]; simp at *; omega
  have sub : ∀ e ∈ N ++ O, ∃ c1, ⟨e.ptr, c1, e.cont⟩ ∈ (⟨p, c', x⟩ :: (N ++ O1) : List Slot) ∧ (nonneg e.count = true → nonneg c1 = true) := by
    intro e he
    rcases List.mem_cons.mp (pN.subset he) with rfl | he
    · exact ⟨c', List.mem_cons_self .., fun _ => hc'⟩
    · exact ⟨e.count, List.mem_cons_of_mem _ he, id⟩
  have ke : ∀ y, y ∈ keys (⟨p, c', x⟩ :: (N ++ O1)) ↔ y ∈ keys (N ++ O) := fun y => (show y ∈ keys (⟨p, c, x⟩ :: (N ++ O1)) ↔ _ from ((pN.map Slot.ptr).mem_iff (a := y)).symm)
  refine ⟨_, h1, (h.den.sub (by simp +contextual)).mono sub, fun y _ n t' d => (d.sub (by simp +contextual)).mono sub,
    h.touch.trans ht nofun fun q hq => List.mem_singleton.mp hq ▸ mem_keys hO, fun y hy => ?_, fun y hy => ?_, fun y hy hn => ?_, hr, (Touch.hdr h.touch).trans hh, fun y hy => ?_⟩
  · rw [ke, keys_append]; exact List.mem_append_right _ hy
  · rw [ke, keys_append] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact .inr (h.new y hy)
    · exact .inl hy
  · have hpy : p ≠ y := fun e => hn (e ▸ mem_keys hO)
    rw [← h.same y hy, refs_perm pN (.refl _), refs_ref, refs_ref, refs_ref, refs_cons, refs_cons]
    simp [hpy]
  · rw [ke, keys_append] at hy
    exact (List.mem_append.mp hy).symm.imp id fun hy => (h.size y hy).keep h.heap.wf hh

/-- A leaf with one owner, rewritten in place. -/
theorem Done.leaf {m m' : ByteMem} {O H} {p : Ptr} {v v' : BitVec 32} {R : Nat} (h : Heap m O (p :: H)) (hO : ⟨p, 1#32, .leaf v⟩ ∈ O)
    (ht : Touch [p] m m') (hh : Hdr m m') (hm : WF m') (hi : (⟨p, 1#32, .leaf v'⟩ : Slot).Is m') (hr : A.Room R m') :
    ∃ O', Done A m O H p (.leaf v') R m' O' p := by
  obtain ⟨O1, hp, h1, h2, h3⟩ := h.take hO
  have nk := not_kid h3
  have ke : ∀ y, y ∈ keys (⟨p, 1#32, .leaf v'⟩ :: O1) ↔ y ∈ keys O := fun y => (show y ∈ keys (⟨p, 1#32, .leaf v⟩ :: O1) ↔ _ from ((hp.map Slot.ptr).mem_iff (a := y)).symm)
  refine ⟨_, Heap.add (x := .leaf v') (h1.move ht hm fun x hx => List.mem_singleton.mp hx ▸ h2) h2 h3 hi,
    .leaf (List.mem_cons_self ..) fun _ => by show nonneg 1#32 = true; decide,
    fun y hy n t' d => (d.drop hp nk.1 (nk.2 y hy)).sub fun e he => List.mem_cons_of_mem _ he,
    ⟨ht.1, fun k hk hx => ht.2 k hk fun q hq => hx q (List.mem_singleton.mp hq ▸ mem_keys hO)⟩,
    fun y hy => (ke y).mpr hy, fun y hy => .inl ((ke y).mp hy), fun y _ _ => ?_, hr, hh, fun y hy => .inl ((ke y).mp hy)⟩
  rw [refs_perm hp (.refl _), refs_ref, refs_ref, refs_cons, refs_cons]; rfl

/-- A node with one owner: its first child, then its last one. -/
theorem Done.node {m m1 m1' m2 m2' : ByteMem} {O O1 O2 O3 : List Slot} {H : List Ptr} {q a b a' b' : Ptr} {k : BitVec 8} {l r : Tree} {R R' R'' : Nat}
    (hO : ⟨q, 1#32, .node k a b⟩ ∈ O) (hp : O.Perm (⟨q, 1#32, .node k a b⟩ :: O1)) (hq : q ∉ keys O1)
    (h0 : refs O1 (a :: b :: H) q = 0) (hk : k ≠ 0#8)
    (h1 : Done A m O1 (b :: H) a l R m1 O2 a') (t1 : Touch [q] m1 m1') (z1 : Hdr m1 m1') (w1 : WF m1')
    (h2 : Done A m1' O2 (a' :: H) b r R' m2 O3 b') (t2 : Touch [q] m2 m2') (z2 : Hdr m2 m2') (w2 : WF m2')
    (hi : (⟨q, 1#32, .node k a' b'⟩ : Slot).Is m2') (hr : A.Room R'' m2') (hl : Live m q) :
    Done A m O H q (.node k l r) R'' m2' (⟨q, 1#32, .node k a' b'⟩ :: O3) q := by
  have nk := not_kid h0
  have hq2 : q ∉ keys O2 := fun h => (h1.new q h).elim hq fun h => h hl
  have l1 : ∀ x, Live m x → Live m1' x := fun x h => (h.touch h1.touch).touch t1
  have hq3 : q ∉ keys O3 := fun h => (h2.new q h).elim hq2 fun h => h (l1 q hl)
  have go : ∀ x, Live m x → x ∉ keys O1 → refs O3 (a' :: b' :: H) x = refs O1 (a :: b :: H) x := fun x hx hn => by
    have hn2 : x ∉ keys O2 := fun h => (h1.new x h).elim hn fun h => h hx
    rw [← h1.same x hx hn, refs_perm (.refl _) (.swap b' a' H), h2.same x (l1 x hx) hn2]
    exact refs_perm (.refl _) (.swap ..) x
  have ko : ∀ x, x ∈ keys O ↔ x = q ∨ x ∈ keys O1 := fun x => ((hp.map Slot.ptr).mem_iff (a := x)).trans List.mem_cons
  have ti : ∀ x ∈ keys O2, x ∈ keys O1 ∨ ¬ Live m x := h1.new
  refine ⟨?_, .node (List.mem_cons_self ..) (fun _ => by show nonneg 1#32 = true; decide) hk
      ((h2.keep a' (List.mem_cons_self ..) _ _ h1.den).sub fun e he => List.mem_cons_of_mem _ he)
      (h2.den.sub fun e he => List.mem_cons_of_mem _ he), fun y hy n t' d => ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hn => ?_, hr,
      ((h1.hdr.trans z1).trans h2.hdr).trans z2, fun x hx => ?_⟩
  · exact Heap.add (x := .node k a' b') ((h2.heap.move t2 w2 fun x hx => List.mem_singleton.mp hx ▸ hq3).perm (.refl _) (.swap ..)) hq3
      ((go q hl hq).trans h0) hi
  · have d1 := d.drop hp nk.1 (nk.2 y (by simp [hy]))
    exact (h2.keep y (List.mem_cons_of_mem _ hy) _ _ (h1.keep y (List.mem_cons_of_mem _ hy) _ _ d1)).sub fun e he => List.mem_cons_of_mem _ he
  · refine ⟨fun k hk => t2.1 k (h2.touch.1 k (t1.1 k (h1.touch.1 k hk))), fun k hk hx a ha => ?_⟩
    have k1 := h1.touch.1 k hk
    have k2 := t1.1 k k1
    have k3 := h2.touch.1 k k2
    have nq : ∀ x ∈ [q], k.base ≠ x.toNat := fun x hx' => List.mem_singleton.mp hx' ▸ hx q ((ko q).mpr (.inl rfl))
    refine (t2.2 k k3 nq a ha).trans ((h2.touch.2 k k2 (fun x hx' e => ?_) a ha).trans ((t1.2 k k1 nq a ha).trans
      (h1.touch.2 k hk (fun x hx' => hx x ((ko x).mpr (.inr hx'))) a ha)))
    rcases ti x hx' with h | h
    · exact hx x ((ko x).mpr (.inr h)) e
    · exact h ⟨k, hk, e⟩
  · rcases (ko x).mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h2.kept x (h1.kept x hx))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ((ko _).mpr (.inl rfl))
    · rcases h2.new x hx with h | h
      · exact (ti x h).imp (fun h => (ko x).mpr (.inr h)) id
      · exact .inr fun h' => h (l1 x h')
  · have hn : x ≠ q ∧ x ∉ keys O1 := by simpa [ko] using hn
    rw [refs_perm hp (.refl _), refs_ref, refs_ref, refs_cons, refs_cons]
    exact congrArg (· + _) (go x hx hn.2)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ((ko _).mpr (.inl rfl))
    · rcases h2.size x hx with h | h
      · exact (h1.size x h).imp (fun h => (ko x).mpr (.inr h)) fun h => ((h.keep h1.heap.wf z1).keep w1 h2.hdr).keep h2.heap.wf z2
      · exact .inr (h.keep h2.heap.wf z2)

end LeanNative.Loop.Tree.Two.Checked
