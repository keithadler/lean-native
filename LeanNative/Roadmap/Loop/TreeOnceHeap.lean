import LeanNative.Roadmap.Loop.TreeWalkAll

/-!
# The objects during a walk that can go back

The walk `try_` of `TreeOnceDesc.lean` rewrites leaves and changes nothing else, so the memory during the walk is
described by the objects at its start and the list of the leaves visited so far: `mark g ps O`.

* `Sees O p b ps`: the walk below `p` visits the leaves `ps` in this order and answers `b`. It does not depend on the data
  (`Sees.mark`), so the way back visits the same leaves.
* `mark_back`: with the inverse on the same leaves the objects are those from before.
* `Sees.den`: if the answer is yes, `p` stands for the rewritten tree, and the other references for the trees they stood for.

There is no code in this file.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

abbrev Fn := BitVec 32 → BitVec 32

/-! ## Rewritten leaves -/

def iter (g : Fn) : Nat → Fn
  | 0, v => v
  | n + 1, v => iter g n (g v)

theorem iter_add (g : Fn) (n k : Nat) : ∀ v, iter g (n + k) v = iter g k (iter g n v) := by
  induction n with
  | zero => intro v; rw [Nat.zero_add]; rfl
  | succ n ih => intro v; rw [Nat.succ_add]; exact ih (g v)

theorem iter_last (g : Fn) (n : Nat) (v) : iter g (n + 1) v = g (iter g n v) := iter_add g n 1 v

theorem iter_back {g h : Fn} (hg : ∀ v, h (g v) = v) (n : Nat) : ∀ v, iter h n (iter g n v) = v := by
  induction n with
  | zero => intro v; rfl
  | succ n ih => intro v; rw [iter_last g, iter, hg]; exact ih v

def Cont.act (g : Fn) (n : Nat) : Cont → Cont
  | .leaf v => .leaf (iter g n v)
  | .node k a b => .node k a b

theorem Cont.act_kids (g : Fn) (n : Nat) (x : Cont) : (x.act g n).kids = x.kids := by cases x <;> rfl
theorem Cont.act_act (g : Fn) (n k : Nat) (x : Cont) : (x.act g n).act g k = x.act g (n + k) := by
  cases x with
  | leaf v => exact congrArg Cont.leaf (iter_add g n k v).symm
  | node => rfl
theorem Cont.act_zero (g : Fn) (x : Cont) : x.act g 0 = x := by cases x <;> rfl

def Slot.act (g : Fn) (ps : List Ptr) (e : Slot) : Slot := ⟨e.ptr, e.count, e.cont.act g (ps.count e.ptr)⟩

/-- The objects after `g` was applied to the leaves `ps`, once for each entry. -/
def mark (g : Fn) (ps : List Ptr) (O : List Slot) : List Slot := O.map (Slot.act g ps)

variable {g : Fn} {ps qs : List Ptr} {O : List Slot}

theorem mark_nil (g : Fn) (O : List Slot) : mark g [] O = O := by
  refine (List.map_congr_left fun e _ => ?_).trans (List.map_id O)
  show (⟨e.ptr, e.count, e.cont.act g 0⟩ : Slot) = e
  rw [Cont.act_zero]

theorem mark_mark (g : Fn) (ps qs : List Ptr) (O : List Slot) : mark g qs (mark g ps O) = mark g (ps ++ qs) O := by
  unfold mark
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp, Slot.act, Cont.act_act, List.count_append]

/-- **The way back.** -/
theorem mark_back {g h : Fn} (hg : ∀ v, h (g v) = v) (ps : List Ptr) (O : List Slot) : mark h ps (mark g ps O) = O := by
  unfold mark
  rw [List.map_map]
  refine (List.map_congr_left fun e _ => ?_).trans (List.map_id O)
  obtain ⟨p, c, x⟩ := e
  cases x with
  | leaf v => exact congrArg (fun v => (⟨p, c, .leaf v⟩ : Slot)) (iter_back hg _ v)
  | node => rfl

theorem keys_mark (g : Fn) (ps : List Ptr) (O : List Slot) : keys (mark g ps O) = keys O := by
  unfold keys mark; rw [List.map_map]; rfl

theorem kids_mark (g : Fn) (ps : List Ptr) (O : List Slot) : kids (mark g ps O) = kids O := by
  unfold kids mark
  induction O with
  | nil => rfl
  | cons e O ih => simp only [List.map_cons, List.flatMap_cons, ih]; rw [show (e.act g ps).cont.kids = e.cont.kids from Cont.act_kids ..]

theorem refs_mark (g : Fn) (ps : List Ptr) (O : List Slot) (H : List Ptr) (p : Ptr) : refs (mark g ps O) H p = refs O H p := by
  unfold refs; rw [kids_mark]

theorem mem_mark {e : Slot} (h : e ∈ O) : e.act g ps ∈ mark g ps O := List.mem_map_of_mem h

theorem of_mark {e : Slot} (h : e ∈ mark g ps O) : ∃ x, ⟨e.ptr, e.count, x⟩ ∈ O ∧ e.cont = x.act g (ps.count e.ptr) := by
  obtain ⟨e', h', rfl⟩ := List.mem_map.mp h
  exact ⟨e'.cont, h', rfl⟩

/-- One leaf is rewritten in memory. -/
theorem Heap.mark_one {m m' : ByteMem} {H : List Ptr} {p : Ptr} {c v : BitVec 32} (h : Heap m O H) (hp : ⟨p, c, .leaf v⟩ ∈ O)
    (ht : Touch [p] m m') (hm : WF m') (hi : LeafC m' p c (g v)) : Heap m' (mark g [p] O) H := by
  refine ⟨hm, by rw [keys_mark]; exact h.dist, fun e he => ?_, fun e he h1 h2 => ?_, fun q hq => ?_⟩
  · obtain ⟨e', he', rfl⟩ : ∃ a ∈ O, Slot.act g [p] a = e := List.mem_map.mp he
    by_cases hq : e'.ptr = p
    · obtain rfl := slot_eq h.dist he' hp hq
      have : [p].count p = 1 := by simp
      show (⟨p, c, .leaf (iter g ([p].count p) v)⟩ : Slot).Is m'
      rw [this]; exact hi
    · have : [p].count e'.ptr = 0 := List.count_eq_zero.mpr fun h => hq (List.mem_singleton.mp h)
      show (⟨e'.ptr, e'.count, e'.cont.act g ([p].count e'.ptr)⟩ : Slot).Is m'
      rw [this, Cont.act_zero]
      exact (h.is e' he').congr h.wf ht fun h => hq (List.mem_singleton.mp h)
  · obtain ⟨x, h3, _⟩ := of_mark he
    rw [refs_mark]; have := h.count _ h3 h1 h2; exact this
  · rw [kids_mark] at hq; exact (h.live q hq).touch ht

/-! ## The way of the walk -/

/-- The walk below `p` visits the leaves `ps` and answers `b`. The count of `p` itself was looked at before. -/
inductive Sees (O : List Slot) : Ptr → Bool → List Ptr → Prop where
  | leaf {p c v} (h : ⟨p, c, .leaf v⟩ ∈ O) : Sees O p true [p]
  | stop {p c k a b ca x cb y} (h : ⟨p, c, .node k a b⟩ ∈ O) (hk : k ≠ 0#8) (ha : ⟨a, ca, x⟩ ∈ O) (hb : ⟨b, cb, y⟩ ∈ O)
      (hn : ¬ (ca = 1#32 ∧ cb = 1#32)) : Sees O p false []
  | left {p c k a b x y ps} (h : ⟨p, c, .node k a b⟩ ∈ O) (hk : k ≠ 0#8) (ha : ⟨a, 1#32, x⟩ ∈ O) (hb : ⟨b, 1#32, y⟩ ∈ O)
      (hl : Sees O a false ps) : Sees O p false ps
  | both {p c k a b x y ps qs r} (h : ⟨p, c, .node k a b⟩ ∈ O) (hk : k ≠ 0#8) (ha : ⟨a, 1#32, x⟩ ∈ O) (hb : ⟨b, 1#32, y⟩ ∈ O)
      (hl : Sees O a true ps) (hr : Sees O b r qs) : Sees O p r (ps ++ qs)

theorem Den.sees {n : Bool} {t : Tree} {p : Ptr} (d : Den n O t p) : ∃ b ps, Sees O p b ps := by
  induction d with
  | leaf h => exact ⟨_, _, .leaf h⟩
  | node h _ hk hl hr il ir =>
    obtain ⟨b, ps, sa⟩ := il
    obtain ⟨r, qs, sb⟩ := ir
    obtain ⟨ca, x, ha, _⟩ := hl.root
    obtain ⟨cb, y, hb, _⟩ := hr.root
    by_cases h1 : ca = 1#32 ∧ cb = 1#32
    · obtain ⟨rfl, rfl⟩ := h1
      cases b with
      | false => exact ⟨_, _, .left h hk ha hb sa⟩
      | true => exact ⟨_, _, .both h hk ha hb sa sb⟩
    · exact ⟨_, _, .stop h hk ha hb h1⟩

/-- The way does not depend on the data. -/
theorem Sees.mark {p b qs} (h : Sees O p b qs) (g : Fn) (ps : List Ptr) : Sees (mark g ps O) p b qs := by
  induction h with
  | leaf h => exact .leaf (mem_mark h)
  | stop h hk ha hb hn => exact .stop (mem_mark h) hk (mem_mark ha) (mem_mark hb) hn
  | left h hk ha hb _ il => exact .left (mem_mark h) hk (mem_mark ha) (mem_mark hb) il
  | both h hk ha hb _ _ il ir => exact .both (mem_mark h) hk (mem_mark ha) (mem_mark hb) il ir

theorem Sees.leaves {p b ps} (h : Sees O p b ps) : ∀ q ∈ ps, ∃ c v, ⟨q, c, .leaf v⟩ ∈ O := by
  induction h with
  | leaf h => intro q hq; exact List.mem_singleton.mp hq ▸ ⟨_, _, h⟩
  | stop => nofun
  | left _ _ _ _ _ il => exact il
  | both _ _ _ _ _ _ il ir => intro q hq; exact (List.mem_append.mp hq).elim (il q) (ir q)

/-- An object to which nothing refers is not on the way. -/
theorem Sees.drop {O' : List Slot} {e : Slot} (hp : O.Perm (e :: O')) (hk : ∀ x ∈ kids O', x ≠ e.ptr) {p b ps}
    (d : Sees O p b ps) (h : p ≠ e.ptr) : Sees O' p b ps := by
  have go : ∀ {s : Slot}, s ∈ O → s.ptr ≠ e.ptr → s ∈ O' := fun h1 h2 => by
    rcases List.mem_cons.mp (hp.subset h1) with rfl | h3
    · exact absurd rfl h2
    · exact h3
  have kid : ∀ {s : Slot}, s ∈ O' → ∀ x ∈ s.cont.kids, x ≠ e.ptr := fun h1 x hx => hk x (List.mem_flatMap.mpr ⟨_, h1, hx⟩)
  induction d with
  | leaf h1 => exact .leaf (go h1 h)
  | stop h1 hk' ha hb hn =>
    have h2 := go h1 h
    exact .stop h2 hk' (go ha (kid h2 _ (by simp [Cont.kids]))) (go hb (kid h2 _ (by simp [Cont.kids]))) hn
  | left h1 hk' ha hb _ il =>
    have h2 := go h1 h
    have ka := kid h2 _ (List.mem_cons_self ..)
    exact .left h2 hk' (go ha ka) (go hb (kid h2 _ (by simp [Cont.kids]))) (il ka)
  | both h1 hk' ha hb _ _ il ir =>
    have h2 := go h1 h
    have ka := kid h2 _ (List.mem_cons_self ..)
    have kb := kid h2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact .both h2 hk' (go ha ka) (go hb kb) (il ka) (ir kb)

/-- What `Heap` says without the memory. -/
structure Counts (O : List Slot) (H : List Ptr) : Prop where
  dist : (keys O).Nodup
  count : ∀ e ∈ O, nonneg e.count = true → e.count ≠ 0#32 → e.count.toNat = refs O H e.ptr

theorem Heap.counts {m : ByteMem} {H : List Ptr} (h : Heap m O H) : Counts O H := ⟨h.dist, h.count⟩

theorem Counts.perm {O O' H H'} (h : Counts O H) (hO : O.Perm O') (hH : H.Perm H') : Counts O' H' :=
  ⟨(hO.map _).nodup_iff.mp h.dist, fun e he h1 h2 => (h.count e (hO.symm.subset he) h1 h2).trans (refs_perm hO hH _)⟩

theorem Counts.mark {H : List Ptr} (h : Counts O H) (g : Fn) (ps : List Ptr) : Counts (mark g ps O) H :=
  ⟨by rw [keys_mark]; exact h.dist, fun e he h1 h2 => by
    obtain ⟨x, h3, _⟩ := of_mark he
    rw [refs_mark]; have := h.count _ h3 h1 h2; exact this⟩

theorem Counts.take {q : Ptr} {x : Cont} {H : List Ptr} (h : Counts O (q :: H)) (hq : ⟨q, 1#32, x⟩ ∈ O) :
    ∃ O', O.Perm (⟨q, 1#32, x⟩ :: O') ∧ Counts O' (x.kids ++ H) ∧ q ∉ keys O' ∧ refs O' (x.kids ++ H) q = 0 := by
  obtain ⟨O', hO⟩ := perm_of_mem hq
  have h' := h.perm hO (.refl _)
  have hd : q ∉ keys O' ∧ (keys O').Nodup := List.nodup_cons.mp h'.dist
  have h0 : refs O' (x.kids ++ H) q = 0 := by
    have := h'.count _ (List.mem_cons_self ..) (show nonneg 1#32 = true by decide) (show 1#32 ≠ 0#32 by decide)
    rw [refs_ref, refs_cons] at this
    simp at this
    exact this
  refine ⟨O', hO, ⟨hd.2, fun e he h1 h2 => ?_⟩, hd.1, h0⟩
  rw [h'.count e (List.mem_cons_of_mem _ he) h1 h2, refs_ref, refs_cons]
  have : q ≠ e.ptr := fun e' => hd.1 (e' ▸ mem_keys he)
  simp [this]

/-- **The trees after a walk with the answer yes.** -/
theorem Sees.den (g : Fn) {t : Tree} : ∀ {O : List Slot} {H : List Ptr} {p : Ptr} {x : Cont} {ps : List Ptr}, Counts O (p :: H) →
    ⟨p, 1#32, x⟩ ∈ O → Den false O t p → Sees O p true ps →
    Den true O t p ∧ Den true (Checked.mark g ps O) (t.map g) p ∧ ∀ y ∈ H, ∀ n t', Den n O t' y → Den n (Checked.mark g ps O) t' y := by
  have one : true = true → nonneg 1#32 = true := fun _ => by decide
  induction t with
  | leaf v =>
    intro O H p x ps hh hx hd hs
    cases hd with
    | leaf h1 =>
    obtain h2 := slot_eq hh.dist h1 hx rfl
    cases h2
    cases hs with
    | leaf h2 =>
      obtain ⟨O1, hp, _, hq, h0⟩ := hh.take h1
      have nk := not_kid h0
      refine ⟨.leaf h1 one, ?_, fun y hy n t' d => ?_⟩
      · have := mem_mark (g := g) (ps := [p]) h1
        have e : [p].count p = 1 := by simp
        rw [Slot.act, e] at this
        exact .leaf this one
      · have e : Checked.mark g [p] O1 = O1 := by
          refine (List.map_congr_left fun e he => ?_).trans (List.map_id O1)
          have : [p].count e.ptr = 0 := List.count_eq_zero.mpr fun h => hq (List.mem_singleton.mp h ▸ mem_keys he)
          show (⟨e.ptr, e.count, e.cont.act g ([p].count e.ptr)⟩ : Slot) = e
          rw [this, Cont.act_zero]
        refine (d.drop hp nk.1 (nk.2 y hy)).sub fun e' he => ?_
        exact ((hp.map (Slot.act g [p])).mem_iff).mpr (List.mem_cons_of_mem _ (e.symm ▸ he : e' ∈ Checked.mark g [p] O1))
    | both h2 => exact nomatch slot_eq hh.dist h1 h2 rfl
  | node k l r il ir =>
    intro O H p x ps hh hx hd hs
    cases hd with
    | @node _ _ _ _ _ a b h1 _ hk hl hr =>
    obtain h2 := slot_eq hh.dist h1 hx rfl
    cases h2
    cases hs with
    | leaf h2 => exact nomatch slot_eq hh.dist h1 h2 rfl
    | @both _ _ _ _ _ xa xb pa pb _ h2 _ ha hb sa sb =>
    obtain h3 := slot_eq hh.dist h1 h2 rfl
    cases h3
    obtain ⟨O1, hp, h1', hq, h0⟩ := hh.take h1
    have h1' : Counts O1 (a :: b :: H) := h1'
    have nk := not_kid h0
    have na := nk.2 a (by simp [Cont.kids])
    have nb := nk.2 b (by simp [Cont.kids])
    have go : ∀ {s : Slot}, s ∈ O → s.ptr ≠ p → s ∈ O1 := fun h1 h2 => by
      rcases List.mem_cons.mp (hp.subset h1) with rfl | h3
      · exact absurd rfl h2
      · exact h3
    have hr1 := hr.drop hp nk.1 nb
    have sb1 := sb.drop hp nk.1 nb
    obtain ⟨t1, d1, k1⟩ := il h1' (go ha na) (hl.drop hp nk.1 na) (sa.drop hp nk.1 na)
    obtain ⟨t2, _, _⟩ := ir (h1'.perm (.refl _) (.swap ..)) (go hb nb) hr1 sb1
    obtain ⟨_, d2, k2⟩ := ir ((h1'.mark g pa).perm (.refl _) (.swap ..)) (mem_mark (go hb nb)) (k1 b (List.mem_cons_self ..) _ _ hr1) (sb1.mark g pa)
    have k3 := k2 a (List.mem_cons_self ..) _ _ d1
    rw [mark_mark] at d2 k3 k2
    have up : ∀ e ∈ O1, e ∈ O := fun e he => hp.symm.subset (List.mem_cons_of_mem _ he)
    have up' : ∀ e ∈ Checked.mark g (pa ++ pb) O1, e ∈ Checked.mark g (pa ++ pb) O := fun e he =>
      ((hp.map (Slot.act g (pa ++ pb))).mem_iff).mpr (List.mem_cons_of_mem _ he)
    exact ⟨.node h1 one hk (t1.sub up) (t2.sub up), .node (mem_mark h1) one hk (k3.sub up') (d2.sub up'), fun y hy n t' d =>
      (k2 y (List.mem_cons_of_mem _ hy) _ _ (k1 y (List.mem_cons_of_mem _ hy) _ _ (d.drop hp nk.1 (nk.2 y (by simp [hy]))))).sub up'⟩

/-! ## The memory after the way back -/

theorem bytes_of_nat : ∀ {a b : List MemByte} {n : Nat}, a.length = b.length → ByteMem.bytesToNat? a = some n → ByteMem.bytesToNat? b = some n → a = b
  | [], [], _, _, _, _ => rfl
  | .init x :: a, .init y :: b, n, h, h1, h2 => by
    simp only [ByteMem.bytesToNat?] at h1 h2
    cases ha : ByteMem.bytesToNat? a with
    | none => rw [ha] at h1; cases h1
    | some i =>
    cases hb : ByteMem.bytesToNat? b with
    | none => rw [hb] at h2; cases h2
    | some j =>
    rw [ha] at h1; rw [hb] at h2
    have h1 : x.toNat + 256 * i = n := Option.some.inj h1
    have h2 : y.toNat + 256 * j = n := Option.some.inj h2
    have hx := x.isLt
    have hy := y.isLt
    obtain rfl : i = j := by omega
    obtain rfl : x = y := BitVec.eq_of_toNat_eq (by omega)
    rw [bytes_of_nat (Nat.succ.inj h) ha hb]
  | .poisonByte :: _, _, _, _, h1, _ => nomatch h1
  | .init _ :: _, .poisonByte :: _, _, _, _, h2 => nomatch h2

theorem nat_lt : ∀ {a : List MemByte} {n : Nat}, ByteMem.bytesToNat? a = some n → n < 256 ^ a.length
  | [], n, h => by cases h; decide
  | .init x :: a, n, h => by
    simp only [ByteMem.bytesToNat?] at h
    cases ha : ByteMem.bytesToNat? a with
    | none => rw [ha] at h; cases h
    | some i =>
    rw [ha] at h
    have h : x.toNat + 256 * i = n := Option.some.inj h
    have hx := x.isLt
    have := nat_lt ha
    rw [List.length_cons, Nat.pow_succ]; omega
  | .poisonByte :: _, _, h => nomatch h

theorem readBytes_get {m m' : ByteMem} : ∀ {n p : Nat}, m'.readBytesAt p n = m.readBytesAt p n → ∀ a, p ≤ a → a < p + n → m'.readByte a = m.readByte a
  | 0, _, _, _, _, _ => by omega
  | n + 1, p, h, a, h1, h2 => by
    simp only [ByteMem.readBytesAt, List.cons.injEq] at h
    by_cases e : a = p
    · subst e; exact h.1
    · exact readBytes_get h.2 a (by omega) (by omega)

/-- The data of a leaf fix its four bytes. -/
theorem word_bytes {m m' : ByteMem} {p : Ptr} {v : BitVec 32} (h : loadVal m p (.int .i32) = .bits .i32 v) (h' : loadVal m' p (.int .i32) = .bits .i32 v) :
    ∀ a, p.toNat ≤ a → a < p.toNat + 4 → m'.readByte a = m.readByte a := by
  have key : ∀ {m : ByteMem}, loadVal m p (.int .i32) = .bits .i32 v → ByteMem.bytesToNat? (m.readBytesAt p.toNat 4) = some v.toNat := fun {m} h => by
    have hl : (m.readBytesAt p.toNat 4).take 4 = m.readBytesAt p.toNat 4 := rfl
    simp only [loadVal, deserializeVal, deserializeValAux, LLVMType.byteSize, IntWidth.byteSize, ByteMem.bytesToBv?, hl] at h
    cases e : ByteMem.bytesToNat? (m.readBytesAt p.toNat 4) with
    | none => rw [e] at h; exact nomatch h
    | some n =>
      rw [e] at h
      have h1 := nat_lt e
      rw [ByteMem.readBytesAt_length] at h1
      have h2 : BitVec.ofNat 32 n = v := by injection h
      rw [← h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  exact readBytes_get (bytes_of_nat (by rw [ByteMem.readBytesAt_length, ByteMem.readBytesAt_length]) (key h') (key h))

/-- The same blocks with the same bytes. -/
structure Same (m m' : ByteMem) : Prop where
  bytes : ∀ a, m'.readByte a = m.readByte a
  allocs : m'.allocs = m.allocs
  next : m'.nextAlloc = m.nextAlloc

/-- What a walk over the leaves `ps` leaves alone. -/
structure Only (ps : List Ptr) (m m' : ByteMem) : Prop where
  bytes : ∀ a, (∀ q ∈ ps, a < q.toNat + 8 ∨ q.toNat + 12 ≤ a) → m'.readByte a = m.readByte a
  allocs : m'.allocs = m.allocs
  next : m'.nextAlloc = m.nextAlloc

theorem Only.refl (m : ByteMem) : Only [] m m := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Only.trans {a b c : ByteMem} (h : Only ps a b) (h' : Only qs b c) : Only (ps ++ qs) a c :=
  ⟨fun x hx => (h'.bytes x fun q hq => hx q (List.mem_append_right _ hq)).trans (h.bytes x fun q hq => hx q (List.mem_append_left _ hq)),
    h'.allocs.trans h.allocs, h'.next.trans h.next⟩

/-- The leaves lie in objects of `O`. -/
theorem Only.touch {m m' : ByteMem} {H : List Ptr} (h : Only ps m m') (hh : Heap m O H) (hp : ∀ q ∈ ps, ∃ c v, ⟨q, c, .leaf v⟩ ∈ O) :
    Touch (keys O) m m' := by
  refine ⟨fun k hk => by rw [h.allocs]; exact hk, fun k hk hx a ha => h.bytes a fun q hq => ?_⟩
  obtain ⟨c, v, hl⟩ := hp q hq
  obtain ⟨k', k1, k2, k3, _⟩ := (show LeafC m q c v from hh.is _ hl).live
  have := base_unique hh.wf hk k1 (by rw [k2]; exact hx q (mem_keys hl))
  unfold Apart at this; unfold In at ha
  omega

/-- The headers stay as they are. -/
theorem Only.hdr {m m' : ByteMem} {H : List Ptr} (h : Only ps m m') (hh : Heap m O H) (hp : ∀ q ∈ ps, ∃ c v, ⟨q, c, .leaf v⟩ ∈ O) : Hdr m m' := by
  refine fun k hk => ⟨by rw [h.allocs]; exact hk, fun a ha h1 h2 => h.bytes a fun q hq => ?_⟩
  obtain ⟨c, v, hl⟩ := hp q hq
  obtain ⟨k', k1, k2, k3, _⟩ := (show LeafC m q c v from hh.is _ hl).live
  by_cases e : k.base = k'.base
  · omega
  · have := base_unique hh.wf hk k1 e
    unfold Apart at this; unfold In at ha
    omega

/-- If the leaves have their old data again, the memory is the old one. -/
theorem Only.same {m m' : ByteMem} {H H' : List Ptr} (h : Only ps m m') (hh : Heap m O H) (hh' : Heap m' O H') (hp : ∀ q ∈ ps, ∃ c v, ⟨q, c, .leaf v⟩ ∈ O) :
    Same m m' := by
  refine ⟨fun a => ?_, h.allocs, h.next⟩
  by_cases hx : ∀ q ∈ ps, a < q.toNat + 8 ∨ q.toNat + 12 ≤ a
  · exact h.bytes a hx
  · simp only [Classical.not_forall] at hx
    obtain ⟨q, hq, hx⟩ := hx
    obtain ⟨c, v, hl⟩ := hp q hq
    have o : LeafC m q c v := hh.is _ hl
    have o' : LeafC m' q c v := hh'.is _ hl
    have e : (offset q 8).toNat = q.toNat + 8 := o.off hh.wf (i := 8) (by decide)
    exact word_bytes (p := offset q 8) (o.fld (8, .int .i32, .bits .i32 v) (by simp)).2.2 (o'.fld (8, .int .i32, .bits .i32 v) (by simp)).2.2 a (by omega) (by omega)

end LeanNative.Loop.Tree.Two.Checked
