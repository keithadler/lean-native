import LeanNative.Roadmap.Loop.WrapView
import LeanNative.Roadmap.Loop.WrapWitness

/-!
# The assumption about records can be met

`withRec A` is `withRt A` with a second case in the model of `lean_native_rt_dec_ref`: an object whose tag
is 0 (the first constructor of a type) is a record with two pointers. When its count is 1, the block is
forgotten and both fields lose one reference. All other objects are treated as in `withRt`.
As before this shows that the premises are consistent, not that the C code of the runtime meets them.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- The tag of an object is its eighth byte. -/
def tagOf (m : ByteMem) (p : Ptr) : MemByte := m.readByte (p.toNat + 7)

def decAny (args : List LLVMVal) (m : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr p] =>
    if tagOf m p = .init 0 then
      (refCount m p.toNat).bind fun
      | 0 => some ⟨none, m⟩
      | 1 => (decObj [loadVal m (offset p 8) ptrTy] (dropBlock m p.toNat)).bind fun r =>
          decObj [loadVal m (offset p 16) ptrTy] r.2
      | c + 2 => some ⟨none, m.writeBytesAt p.toNat (word4 (c + 1))⟩
    else decObj [.ptr p] m
  | _ => none

def recOracle (O : Oracle) : Oracle := fun f args m =>
  if f = decRef then decAny args m else rtOracle O f args m

theorem rec_other (O : Oracle) {f : GlobalSym} (h : f ≠ decRef) : recOracle O f = rtOracle O f := by
  funext args m; simp only [recOracle, h, ite_false]

theorem rec_dec (O : Oracle) (args : List LLVMVal) (m : ByteMem) : recOracle O decRef args m = decAny args m := by
  simp only [recOracle, ite_true]

/-- `withRt A`, where giving back the last reference to a record gives back its fields. -/
def withRec (A : Allocator) : Allocator where
  oracle := recOracle A.oracle
  Room := A.Room
  Heap := A.Heap
  room_mono := A.room_mono
  room_cells := A.room_cells
  calloc := by rw [rec_other _ (by decide)]; exact (withRt A).calloc
  free := by rw [rec_other _ (by decide)]; exact (withRt A).free

theorem withRec_oracle (A : Allocator) : (withRec A).oracle = recOracle A.oracle := rfl

/-! ## Objects without pointers -/

/-- `CountRefs`, for objects that are not records. -/
def PlainRefs (m : ByteMem) (ps : List Ptr) : Prop := CountRefs m ps ∧ ∀ p ∈ ps, tagOf m p ≠ .init 0

theorem CountRefs.tail {m : ByteMem} {p : Ptr} {ps : List Ptr} (h : CountRefs m (p :: ps)) :
    CountRefs m ps := fun q hq => by
  obtain ⟨a, c, b1, b2, b3⟩ := h q (List.mem_cons_of_mem _ hq)
  refine ⟨a, c, b1, b2, b3.imp id fun h => ?_⟩
  rw [List.count_cons] at h; omega

theorem PlainRefs.tail {m : ByteMem} {p : Ptr} {ps : List Ptr} (h : PlainRefs m (p :: ps)) :
    PlainRefs m ps := ⟨h.1.tail, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

/-- Giving back writes at most the count. -/
theorem decObj_outside {m m' : ByteMem} {p : Ptr} {r : Option LLVMVal} (h : decObj [.ptr p] m = some ⟨r, m'⟩)
    {a : Nat} (ha : a < p.toNat ∨ p.toNat + 4 ≤ a) : m'.readByte a = m.readByte a := by
  simp only [decObj, Option.map_eq_some_iff] at h
  obtain ⟨c, _, h⟩ := h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; exact readByte_writeBytes_outside _ _ _ _ (by rw [word4, word_length]; exact ha)

/-- The tags of other objects stay. -/
theorem tag_stays {m m' : ByteMem} {p q : Ptr} (hm : WF m) (hp : ∃ k ∈ m.allocs, k.base = p.toNat ∧ 24 ≤ k.size)
    (hq : ∃ k ∈ m.allocs, k.base = q.toNat ∧ 24 ≤ k.size)
    (h : ∀ a, a < p.toNat ∨ p.toNat + 4 ≤ a → m'.readByte a = m.readByte a) : tagOf m' q = tagOf m q := by
  obtain ⟨k, a1, a2, a3⟩ := hp
  obtain ⟨k', b1, b2, b3⟩ := hq
  refine h _ ?_
  by_cases e : k.base = k'.base
  · omega
  · have := base_unique hm a1 b1 e
    unfold Apart at this; omega

theorem PlainRefs.drop {m : ByteMem} {p : Ptr} {ps : List Ptr} (hm : WF m) (h : PlainRefs m (p :: ps)) :
    ∃ m', decObj [.ptr p] m = some ⟨none, m'⟩ ∧ PlainRefs m' ps ∧ m'.allocs.Sublist m.allocs ∧
    (∀ k ∈ m.allocs, k.base ≠ p.toNat → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) ∧
    (∀ k ∈ m.allocs, k.base = p.toNat → p ∈ ps →
      k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m'.readByte a = m.readByte a) := by
  obtain ⟨m', h1, h2, h3⟩ := decObj_ok hm h.1
  refine ⟨m', h1, ⟨h2, fun q hq => ?_⟩, h3⟩
  rw [tag_stays hm (h.1 p (List.mem_cons_self ..)).1 (h.1 q (List.mem_cons_of_mem _ hq)).1
    fun a ha => decObj_outside h1 ha]
  exact h.2 q (List.mem_cons_of_mem _ hq)

/-- The three assumptions of `Runtime` for the new model. -/
def recordModel (A : Allocator) (hR : A.Room = BumpRoom) : Runtime (withRec A) where
  array := ⟨by
    have := (runtimeModel A hR).array.make
    rw [withRec_oracle, rec_other (f := mkArray) _ (by decide)]
    exact this⟩
  bytes := ⟨by
    have := (runtimeModel A hR).bytes.make
    rw [withRec_oracle, rec_other (f := mkBytes) _ (by decide)]
    exact this⟩
  refs := {
    Refs := PlainRefs
    keep := fun h h1 h2 => ⟨h.1.keep h1 h2, fun p hp => by
      obtain ⟨⟨k, a1, a2, a3⟩, _⟩ := h.1 p hp
      rw [tagOf, h2 k a1 trivial _ ⟨by omega, by omega⟩]; exact h.2 p hp⟩
    drop := fun {m p ps} hm h => by
      obtain ⟨m', h1, h2⟩ := h.drop hm
      refine ⟨m', ?_, h2⟩
      rw [withRec_oracle, rec_dec, decAny, ite_eq_right (h.2 p (List.mem_cons_self ..))]; exact h1 }

/-! ## Records -/

/-- `x` is a live record with the fields `k` and `q`; its count is 0 or covers `more + 1` references. The
references of the record to its fields count like those in `rest`. -/
structure RecRefs (m : ByteMem) (x : Ptr) (fs : List Ptr) (more : Nat) (rest : List Ptr) : Prop where
  fields : ∃ k q, fs = [k, q] ∧ loadVal m (offset x 8) ptrTy = .ptr k ∧ loadVal m (offset x 16) ptrTy = .ptr q
  plain : PlainRefs m (fs ++ rest)
  live : ∃ b ∈ m.allocs, b.base = x.toNat ∧ 24 ≤ b.size ∧ b.base + b.size < 2 ^ 64
  tag : tagOf m x = .init 0
  count : ∃ c, refCount m x.toNat = some c ∧ c < 2 ^ 32 ∧ (c = 0 ∨ more + 1 ≤ c)

theorem RecRefs.congr {m m' : ByteMem} {x : Ptr} {fs rest : List Ptr} {more more' : Nat}
    (h : RecRefs m x fs more rest) (hp : PlainRefs m' (fs ++ rest))
    (hl : ∀ k ∈ m.allocs, k.base = x.toNat → k ∈ m'.allocs)
    (hb : ∀ a, x.toNat + 4 ≤ a → a < x.toNat + 24 → m'.readByte a = m.readByte a)
    (hc : ∃ c, refCount m' x.toNat = some c ∧ c < 2 ^ 32 ∧ (c = 0 ∨ more' + 1 ≤ c)) :
    RecRefs m' x fs more' rest := by
  obtain ⟨⟨k, q, rfl, e1, e2⟩, _, ⟨b, b1, b2, b3, hs⟩, t, _⟩ := h
  have o1 : (offset x 8).toNat = x.toNat + 8 := by
    rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have o2 : (offset x 16).toNat = x.toNat + 16 := by
    rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have pz : (ptrTy : LLVMType).byteSize = 8 := rfl
  refine ⟨⟨k, q, rfl, ?_, ?_⟩, hp, ⟨b, hl b b1 b2, b2, b3, hs⟩, ?_, hc⟩
  · exact (loadVal_congr fun a h1 h2 => hb a (by omega) (by omega)).trans e1
  · exact (loadVal_congr fun a h1 h2 => hb a (by omega) (by omega)).trans e2
  · exact (hb _ (by omega) (by omega)).trans t

theorem RecRefs.drop {m : ByteMem} {x : Ptr} {fs rest : List Ptr} {more : Nat} (hm : WF m)
    (h : RecRefs m x fs more rest) : ∃ m', decAny [.ptr x] m = some ⟨none, m'⟩ ∧
      m'.allocs.Sublist m.allocs ∧ PlainRefs m' rest ∧ (∀ n, more = n + 1 → RecRefs m' x fs n rest) ∧
      KeptRecord m m' x fs more rest := by
  obtain ⟨⟨k, q, rfl, e1, e2⟩, hp, ⟨b, b1, b2, b3, _⟩, t, c, c1, c2, c3⟩ := id h
  have hne : ∀ p ∈ [k, q] ++ rest, p ≠ x := fun p hp' e => hp.2 p hp' (e ▸ t)
  have hnb : ∀ p ∈ [k, q] ++ rest, p.toNat ≠ x.toNat := fun p hp' e => hne p hp' (BitVec.eq_of_toNat_eq e)
  have hrest : PlainRefs m rest := PlainRefs.tail (PlainRefs.tail hp)
  have hdec : decAny [.ptr x] m = (refCount m x.toNat).bind _ := ite_eq_left t
  rw [c1] at hdec
  match c, c1, c2, c3, hdec with
  | 0, c1, _, _, hdec =>
    exact ⟨m, hdec, .refl _, hrest, fun n _ => h.congr hp (fun _ h _ => h) (fun _ _ _ => rfl)
      ⟨0, c1, by decide, .inl rfl⟩, fun k hk => ⟨fun _ => ⟨hk, fun _ _ => rfl⟩, fun _ => ⟨hk, fun _ _ _ => rfl⟩⟩⟩
  | 1, c1, _, c3, hdec =>
    have hmore : more = 0 := by omega
    have sub : (dropBlock m x.toNat).allocs.Sublist m.allocs := List.filter_sublist
    have stay : ∀ b ∈ m.allocs, b.base ≠ x.toNat → b ∈ (dropBlock m x.toNat).allocs := fun b hb h =>
      List.mem_filter.mpr ⟨hb, by simpa using h⟩
    have p1 : PlainRefs (dropBlock m x.toNat) (k :: q :: rest) := by
      refine ⟨fun p hp' => ?_, hp.2⟩
      obtain ⟨⟨b, a1, a2, a3⟩, r⟩ := hp.1 p hp'
      exact ⟨⟨b, stay b a1 (a2 ▸ hnb p hp'), a2, a3⟩, r⟩
    have w1 := hm.sub sub
    obtain ⟨m2, d1, p2, s2, a2, b2⟩ := p1.drop w1
    obtain ⟨m3, d2, p3, s3, a3, b3⟩ := p2.drop (w1.sub s2)
    refine ⟨m3, ?_, (s3.trans s2).trans sub, p3, fun n hn => by omega, fun b hb => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · rw [hdec]
      show (decObj [loadVal m (offset x 8) ptrTy] _).bind _ = _
      rw [e1, e2, d1]; exact d2
    · have n0 := hq x (by simp)
      have n1 := hq k (by simp)
      have n2 := hq q (by simp)
      obtain ⟨u1, u2⟩ := a2 b (stay b hb (Ne.symm n0)) (Ne.symm n1)
      obtain ⟨v1, v2⟩ := a3 b u1 (Ne.symm n2)
      exact ⟨v1, fun a ha => (v2 a ha).trans (u2 a ha)⟩
    · rcases hq with ⟨h0, _⟩ | ⟨p, hp', e⟩
      · exact (h0 hmore).elim
      · have n0 : b.base ≠ x.toNat := e ▸ hnb p (by simp [hp'])
        have u : b ∈ m2.allocs ∧ ∀ a, In a b → b.base + 8 ≤ a → m2.readByte a = m.readByte a := by
          by_cases h : b.base = k.toNat
          · obtain rfl : p = k := BitVec.eq_of_toNat_eq (e.trans h)
            exact b2 b (stay b hb n0) h (List.mem_cons_of_mem _ hp')
          · obtain ⟨u1, u2⟩ := a2 b (stay b hb n0) h
            exact ⟨u1, fun a ha _ => u2 a ha⟩
        have v : b ∈ m3.allocs ∧ ∀ a, In a b → b.base + 8 ≤ a → m3.readByte a = m2.readByte a := by
          by_cases h : b.base = q.toNat
          · obtain rfl : p = q := BitVec.eq_of_toNat_eq (e.trans h)
            exact b3 b u.1 h hp'
          · obtain ⟨u1, u2⟩ := a3 b u.1 h
            exact ⟨u1, fun a ha _ => u2 a ha⟩
        exact ⟨v.1, fun a h1 h2 => (v.2 a h1 h2).trans (u.2 a h1 h2)⟩
  | c + 2, c1, c2, c3, hdec =>
    have out : ∀ a, a < x.toNat ∨ x.toNat + 4 ≤ a →
        (m.writeBytesAt x.toNat (word4 (c + 1))).readByte a = m.readByte a := fun a ha =>
      readByte_writeBytes_outside _ _ _ _ (by rw [word4, word_length]; exact ha)
    have al := (writeBytes_allocs m x.toNat (word4 (c + 1))).1
    have other : ∀ b' ∈ m.allocs, b'.base ≠ x.toNat → ∀ a, In a b' →
        (m.writeBytesAt x.toNat (word4 (c + 1))).readByte a = m.readByte a := fun b' hb' h a ha => out a (by
      have := base_unique hm hb' b1 (by omega)
      unfold Apart at this; unfold In at ha; omega)
    have p1 : PlainRefs (m.writeBytesAt x.toNat (word4 (c + 1))) ([k, q] ++ rest) := by
      refine ⟨fun p hp' => ?_, fun p hp' => ?_⟩
      · obtain ⟨⟨b', a1, a2, a3⟩, c', r1, r2⟩ := hp.1 p hp'
        refine ⟨⟨b', by rw [al]; exact a1, a2, a3⟩, c', ?_, r2⟩
        exact (refCount_congr fun a h1 h2 => other b' a1 (a2 ▸ hnb p hp') a ⟨by omega, by omega⟩).trans r1
      · obtain ⟨⟨b', a1, a2, a3⟩, _⟩ := hp.1 p hp'
        rw [tagOf, other b' a1 (a2 ▸ hnb p hp') _ ⟨by omega, by omega⟩]; exact hp.2 p hp'
    refine ⟨_, hdec, by rw [al]; exact .refl _, PlainRefs.tail (PlainRefs.tail p1), fun n hn => ?_, fun b' hb' => ⟨fun hq => ?_, fun _ => ?_⟩⟩
    · exact h.congr p1 (fun _ h _ => by rw [al]; exact h) (fun a h1 _ => out a (.inr h1))
        ⟨c + 1, refCount_put _ _ _ (by omega), by omega, .inr (by omega)⟩
    · exact ⟨by rw [al]; exact hb', other b' hb' (Ne.symm (hq x (by simp)))⟩
    · refine ⟨by rw [al]; exact hb', fun a h1 h2 => ?_⟩
      by_cases e : b'.base = x.toNat
      · exact out a (by omega)
      · exact other b' hb' e a h1

/-- **The assumption about records can be met.** -/
def recordDrops (A : Allocator) (hR : A.Room = BumpRoom) : DropsRecord (withRec A) (recordModel A hR).refs where
  Refs := RecRefs
  plain := fun h => by
    obtain ⟨⟨k, q, rfl, _⟩, hp, _⟩ := h
    exact PlainRefs.tail (PlainRefs.tail hp)
  keep := fun h h1 h2 => by
    obtain ⟨b, b1, b2, b3, _⟩ := h.live
    have hb : ∀ a, _ := fun a (x : _ ≤ a) y => h2 b b1 trivial a ⟨x, y⟩
    obtain ⟨c, c1, c2⟩ := h.count
    exact h.congr ((recordModel A hR).refs.keep h.plain h1 h2) (fun k hk _ => h1 k hk)
      (fun a h3 h4 => hb a (by omega) (by omega))
      ⟨c, (refCount_congr fun a h3 h4 => hb a (by omega) (by omega)).trans c1, c2⟩
  drop := fun hm h => by
    obtain ⟨m', d1, d2⟩ := h.drop hm
    refine ⟨m', ?_, d2⟩
    rw [withRec_oracle, rec_dec]; exact d1

end LeanNative.Loop
