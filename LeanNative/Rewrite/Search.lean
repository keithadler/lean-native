import Init
/-!
# Linear search in a sorted array, for many queries

If the predicate stays true along the array, the first hit is found by halving. Twelve queries advance together: the
probes have no branches that depend on the data, and cache misses of different queries overlap.
-/
namespace LeanNative.Rules.Search

variable {α κ β : Type}

/-! ## The first index that satisfies `p` -/

def firstP (p : α → Prop) [DecidablePred p] (a : Array α) (i : Nat) : Nat :=
  if h : i < a.size then
    if p a[i] then i else firstP p a (i + 1)
  else a.size
termination_by a.size - i

/-- `p` stays true once it is true. -/
def Monotone (p : α → Prop) (a : Array α) : Prop := ∀ i, (h : i + 1 < a.size) → p a[i] → p a[i + 1]

/-- `r` is the first index that satisfies `p`, or the size. -/
def IsFirst (p : α → Prop) (a : Array α) (r : Nat) : Prop :=
  r ≤ a.size ∧ (∀ j, (h : j < a.size) → j < r → ¬ p a[j]) ∧ ((h : r < a.size) → p a[r])

theorem IsFirst.unique {p : α → Prop} {a : Array α} {r r' : Nat} (h : IsFirst p a r) (h' : IsFirst p a r') : r = r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt
  · exact absurd (h3 (by omega)) (h2' r (by omega) hlt)
  · rfl
  · exact absurd (h3' (by omega)) (h2 r' (by omega) hlt)

theorem firstP_isFirst (p : α → Prop) [DecidablePred p] (a : Array α) (i : Nat) (hi : i ≤ a.size)
    (h : ∀ j, (h : j < a.size) → j < i → ¬ p a[j]) : IsFirst p a (firstP p a i) := by
  fun_induction firstP p a i with
  | case1 i hlt hp => exact ⟨hi, h, fun _ => hp⟩
  | case2 i hlt hp ih =>
    refine ih hlt fun j hj hji => ?_
    by_cases e : j = i
    · subst e; exact hp
    · exact h j hj (by omega)
  | case3 i hlt => exact ⟨Nat.le_refl _, fun j hj _ => h j hj (by omega), fun h => absurd h (Nat.lt_irrefl _)⟩

theorem Monotone.le {p : α → Prop} {a : Array α} (hm : Monotone p a) {i : Nat} (hi : i < a.size) (hp : p a[i])
    (d : Nat) (h : i + d < a.size) : p a[i + d] := by
  induction d with
  | zero => exact hp
  | succ d ih => exact hm (i + d) h (ih (by omega))

/-! ## Halving -/

/-- A lower end `b` such that the interval of length `n` fits in the array. -/
abbrev Lane (a : Array α) (n : USize) := { b : USize // b.toNat + n.toNat ≤ a.size }

theorem half_toNat {n : USize} (h : 1 < n) : 1 < n.toNat ∧ (n / 2).toNat = n.toNat / 2 ∧
    (n - n / 2).toNat = n.toNat - n.toNat / 2 ∧ (n / 2 - 1).toNat = n.toNat / 2 - 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_one] at h1
  have h0 : 2 < USize.size := by have := USize.size_eq; omega
  have h4 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt h0
  have h2 : (n / 2).toNat = n.toNat / 2 := by rw [USize.toNat_div, h4]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), h2]
  · rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [USize.toNat_one]; omega)), h2, USize.toNat_one]

theorem size_lt {a : Array α} (hs : a.usize.toNat = a.size) : a.size < USize.size := by
  rw [← hs]; exact a.usize.toNat_lt_size

theorem add_toNat {b c : USize} (h : b.toNat + c.toNat < USize.size) : (b + c).toNat = b.toNat + c.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h

/-- One probe in the middle; no branch on the data. -/
@[inline] def probe (p : α → Prop) [DecidablePred p] (a : Array α) (hs : a.usize.toNat = a.size) (n : USize) (h : 1 < n)
    (b : Lane a n) : Lane a (n - n / 2) :=
  have hi : (b.1 + (n / 2 - 1)).toNat < a.size := by
    have := half_toNat h; have := size_lt hs; have := b.2
    rw [add_toNat (by omega)]; omega
  ⟨if p (a.uget (b.1 + (n / 2 - 1)) hi) then b.1 else b.1 + n / 2, by
    have := half_toNat h; have := size_lt hs; have := b.2
    split
    · omega
    · rw [add_toNat (by omega)]; omega⟩

/-- The last probe. -/
@[inline] def last (p : α → Prop) [DecidablePred p] (a : Array α) (n : USize) (b : Lane a n) : USize :=
  if h : 0 < n then
    if p (a.uget b.1 (by have := USize.lt_iff_toNat_lt.mp h; have := b.2; simp at *; omega)) then b.1 else b.1 + 1
  else b.1

/-- Every index below the interval fails, every index from its end on succeeds. -/
def Good (p : α → Prop) (a : Array α) (n : USize) (b : Lane a n) : Prop :=
  (∀ j, (h : j < a.size) → j < b.1.toNat → ¬ p a[j]) ∧ (∀ j, (h : j < a.size) → b.1.toNat + n.toNat ≤ j → p a[j])

theorem probe_good (p : α → Prop) [DecidablePred p] (a : Array α) (hm : Monotone p a) (hs : a.usize.toNat = a.size)
    (n : USize) (h : 1 < n) (b : Lane a n) (g : Good p a n b) : Good p a (n - n / 2) (probe p a hs n h b) := by
  obtain ⟨n1, n2, n3, n4⟩ := half_toNat h
  have hz := size_lt hs
  have hb := b.2
  have e : (b.1 + (n / 2 - 1)).toNat = b.1.toNat + (n.toNat / 2 - 1) := by rw [add_toNat (by omega), n4]
  have e' : (b.1 + n / 2).toNat = b.1.toNat + n.toNat / 2 := by rw [add_toNat (by omega), n2]
  have hget : a.uget (b.1 + (n / 2 - 1)) (by omega) = a[b.1.toNat + (n.toNat / 2 - 1)]'(by omega) := by
    show a[(b.1 + (n / 2 - 1)).toNat]'_ = _
    simp only [e]
  obtain ⟨g1, g2⟩ := g
  unfold Good probe
  simp only [hget, n3]
  split
  · rename_i hp
    refine ⟨g1, fun j hj hle => ?_⟩
    have := hm.le (by omega) hp (j - (b.1.toNat + (n.toNat / 2 - 1))) (by omega)
    simpa only [show b.1.toNat + (n.toNat / 2 - 1) + (j - (b.1.toNat + (n.toNat / 2 - 1))) = j by omega] using this
  · rename_i hp
    rw [e']
    refine ⟨fun j hj hlt hpj => hp ?_, fun j hj hle => g2 j hj (by omega)⟩
    have := hm.le hj hpj (b.1.toNat + (n.toNat / 2 - 1) - j) (by omega)
    simpa only [show j + (b.1.toNat + (n.toNat / 2 - 1) - j) = b.1.toNat + (n.toNat / 2 - 1) by omega] using this

theorem last_eq (p : α → Prop) [DecidablePred p] (a : Array α) (hs : a.usize.toNat = a.size)
    (n : USize) (h : ¬ 1 < n) (b : Lane a n) (g : Good p a n b) : (last p a n b).toNat = firstP p a 0 := by
  refine IsFirst.unique (p := p) (a := a) ?_ (firstP_isFirst p a 0 (Nat.zero_le _) fun _ _ h => absurd h (Nat.not_lt_zero _))
  have hz := size_lt hs
  have hb := b.2
  have hn : ¬ 1 < n.toNat := fun c => h (USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_one]; exact c))
  obtain ⟨g1, g2⟩ := g
  unfold last
  split
  · rename_i h0
    have h0 : 0 < n.toNat := by have := USize.lt_iff_toNat_lt.mp h0; simpa using this
    have e : (b.1 + 1).toNat = b.1.toNat + 1 := by rw [add_toNat (by rw [USize.toNat_one]; omega), USize.toNat_one]
    split
    · rename_i hp
      exact ⟨by omega, g1, fun _ => hp⟩
    · rename_i hp
      rw [e]
      refine ⟨by omega, fun j hj hlt => ?_, fun hj => g2 _ hj (by omega)⟩
      by_cases ej : j = b.1.toNat
      · subst ej; exact hp
      · exact g1 j hj (by omega)
  · rename_i h0
    have h0 : ¬ 0 < n.toNat := fun c => h0 (USize.lt_iff_toNat_lt.mpr (by simpa using c))
    exact ⟨by omega, g1, fun hj => g2 _ hj (by omega)⟩

/-! ## The answers -/

abbrev Out (β : Type) (m : Nat) := { o : Array β // o.size = m }

@[inline] def Out.put {m : Nat} (o : Out β m) (j : USize) (h : j.toNat < m) (v : β) : Out β m :=
  ⟨o.1.uset j v (by rw [o.2]; exact h), by rw [Array.size_uset]; exact o.2⟩

/-- The first `i` answers are in place. -/
def Filled (F : κ → β) (qs : Array κ) (i : Nat) (o : Out β qs.size) : Prop :=
  ∀ j, (h : j < qs.size) → j < i → o.1[j]'(by rw [o.2]; exact h) = F qs[j]

theorem Filled.put {F : κ → β} {qs : Array κ} {i : Nat} {o : Out β qs.size} (hf : Filled F qs i o) {j : USize}
    (h : j.toNat < qs.size) (hj : j.toNat = i) {v : β} (hv : v = F (qs[i]'(hj ▸ h))) :
    Filled F qs (i + 1) (o.put j h v) := by
  intro l hl hlt
  unfold Out.put
  simp only [Array.uset, Array.getElem_set, hj]
  split
  · rename_i e; subst e; exact hv
  · exact hf l hl (by omega)

theorem idx {n i : USize} {c : Nat} (hc : c < 4294967296) (h : i ≤ n ∧ USize.ofNat c ≤ n - i) (k : Nat) (hk : k ≤ c) :
    (i + USize.ofNat k).toNat = i.toNat + k ∧ i.toNat + c ≤ n.toNat := by
  have of (k : Nat) (hk : k < 4294967296) : (USize.ofNat k).toNat = k := by
    rw [USize.toNat_ofNat', Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.le_iff_toNat_le.mp h.2
  rw [USize.toNat_sub_of_le _ _ h.1, of c hc] at h2
  have := n.toNat_lt_size
  exact ⟨by rw [add_toNat (by rw [of k (by omega)]; omega), of k (by omega)], by omega⟩

/-! ## One query -/

@[specialize] def search1 (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (a : Array α) (hs : a.usize.toNat = a.size)
    (x : κ) (n : USize) (b : Lane a n) : USize :=
  if h : 1 < n then search1 p a hs x (n - n / 2) (probe (p x) a hs n h b) else last (p x) a n b
termination_by n.toNat
decreasing_by have := half_toNat h; omega

theorem search1_eq (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (a : Array α) (hs : a.usize.toNat = a.size)
    (hm : ∀ q, Monotone (p q) a) (x : κ) (n : USize) (b : Lane a n) (g : Good (p x) a n b) :
    (search1 p a hs x n b).toNat = firstP (p x) a 0 := by
  fun_induction search1 p a hs x n b with
  | case1 n b h ih => exact ih (probe_good _ a (hm x) hs n h b g)
  | case2 n b h => exact last_eq _ a hs n h b g

/-! ## Twelve queries -/

@[specialize] def search12 (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α)
    (hs : a.usize.toNat = a.size) {m : Nat} (i : USize) (hi : ∀ k, k < 12 → (i + USize.ofNat k).toNat < m)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : κ) (n : USize)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Lane a n) (o : Out β m) : Out β m :=
  if h : 1 < n then
    search12 p post a hs i hi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (n - n / 2)
      (probe (p x0) a hs n h b0) (probe (p x1) a hs n h b1) (probe (p x2) a hs n h b2)
      (probe (p x3) a hs n h b3) (probe (p x4) a hs n h b4) (probe (p x5) a hs n h b5)
      (probe (p x6) a hs n h b6) (probe (p x7) a hs n h b7) (probe (p x8) a hs n h b8)
      (probe (p x9) a hs n h b9) (probe (p x10) a hs n h b10) (probe (p x11) a hs n h b11) o
  else
    let o := o.put (i + USize.ofNat 0) (hi 0 (by decide)) (post (last (p x0) a n b0).toNat)
    let o := o.put (i + USize.ofNat 1) (hi 1 (by decide)) (post (last (p x1) a n b1).toNat)
    let o := o.put (i + USize.ofNat 2) (hi 2 (by decide)) (post (last (p x2) a n b2).toNat)
    let o := o.put (i + USize.ofNat 3) (hi 3 (by decide)) (post (last (p x3) a n b3).toNat)
    let o := o.put (i + USize.ofNat 4) (hi 4 (by decide)) (post (last (p x4) a n b4).toNat)
    let o := o.put (i + USize.ofNat 5) (hi 5 (by decide)) (post (last (p x5) a n b5).toNat)
    let o := o.put (i + USize.ofNat 6) (hi 6 (by decide)) (post (last (p x6) a n b6).toNat)
    let o := o.put (i + USize.ofNat 7) (hi 7 (by decide)) (post (last (p x7) a n b7).toNat)
    let o := o.put (i + USize.ofNat 8) (hi 8 (by decide)) (post (last (p x8) a n b8).toNat)
    let o := o.put (i + USize.ofNat 9) (hi 9 (by decide)) (post (last (p x9) a n b9).toNat)
    let o := o.put (i + USize.ofNat 10) (hi 10 (by decide)) (post (last (p x10) a n b10).toNat)
    let o := o.put (i + USize.ofNat 11) (hi 11 (by decide)) (post (last (p x11) a n b11).toNat)
    o
termination_by n.toNat
decreasing_by have := half_toNat h; omega

theorem search12_filled (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α)
    (hs : a.usize.toNat = a.size) (hm : ∀ q, Monotone (p q) a) {F : κ → β} (hF : ∀ q, F q = post (firstP (p q) a 0))
    {qs : Array κ} (i : USize) (hi : ∀ k, k < 12 → (i + USize.ofNat k).toNat < qs.size)
    (hi' : ∀ k, k < 12 → (i + USize.ofNat k).toNat = i.toNat + k) (hb : i.toNat + 12 ≤ qs.size)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : κ)
    (e0 : x0 = qs[i.toNat + 0]'(by omega))
    (e1 : x1 = qs[i.toNat + 1]'(by omega))
    (e2 : x2 = qs[i.toNat + 2]'(by omega))
    (e3 : x3 = qs[i.toNat + 3]'(by omega))
    (e4 : x4 = qs[i.toNat + 4]'(by omega))
    (e5 : x5 = qs[i.toNat + 5]'(by omega))
    (e6 : x6 = qs[i.toNat + 6]'(by omega))
    (e7 : x7 = qs[i.toNat + 7]'(by omega))
    (e8 : x8 = qs[i.toNat + 8]'(by omega))
    (e9 : x9 = qs[i.toNat + 9]'(by omega))
    (e10 : x10 = qs[i.toNat + 10]'(by omega))
    (e11 : x11 = qs[i.toNat + 11]'(by omega))
    (c : Nat) (n : USize) (hc : n.toNat ≤ c) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Lane a n)
    (g0 : Good (p x0) a n b0)
    (g1 : Good (p x1) a n b1)
    (g2 : Good (p x2) a n b2)
    (g3 : Good (p x3) a n b3)
    (g4 : Good (p x4) a n b4)
    (g5 : Good (p x5) a n b5)
    (g6 : Good (p x6) a n b6)
    (g7 : Good (p x7) a n b7)
    (g8 : Good (p x8) a n b8)
    (g9 : Good (p x9) a n b9)
    (g10 : Good (p x10) a n b10)
    (g11 : Good (p x11) a n b11)
    (o : Out β qs.size) (hf : Filled F qs i.toNat o) :
    Filled F qs (i.toNat + 12) (search12 p post a hs i hi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 o) := by
  induction c generalizing n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 with
  | zero =>
    unfold search12
    rw [dite_eq_right (fun h => by have := half_toNat h; omega)]
    have h : ¬ 1 < n := fun h => by have := half_toNat h; omega
    have put {k : Nat} (hk : k < 12) {o : Out β qs.size} {v : β} (hv : v = F (qs[i.toNat + k]'(by omega)))
        (hf : Filled F qs (i.toNat + k) o) : Filled F qs (i.toNat + (k + 1)) (o.put (i + USize.ofNat k) (hi k hk) v) :=
      hf.put (hi k hk) (hi' k hk) hv
    have hf := put (k := 0) (by decide) (v := post (last (p x0) a n b0).toNat)
      (by rw [hF, ← e0, last_eq _ a hs n h b0 g0]) hf
    have hf := put (k := 1) (by decide) (v := post (last (p x1) a n b1).toNat)
      (by rw [hF, ← e1, last_eq _ a hs n h b1 g1]) hf
    have hf := put (k := 2) (by decide) (v := post (last (p x2) a n b2).toNat)
      (by rw [hF, ← e2, last_eq _ a hs n h b2 g2]) hf
    have hf := put (k := 3) (by decide) (v := post (last (p x3) a n b3).toNat)
      (by rw [hF, ← e3, last_eq _ a hs n h b3 g3]) hf
    have hf := put (k := 4) (by decide) (v := post (last (p x4) a n b4).toNat)
      (by rw [hF, ← e4, last_eq _ a hs n h b4 g4]) hf
    have hf := put (k := 5) (by decide) (v := post (last (p x5) a n b5).toNat)
      (by rw [hF, ← e5, last_eq _ a hs n h b5 g5]) hf
    have hf := put (k := 6) (by decide) (v := post (last (p x6) a n b6).toNat)
      (by rw [hF, ← e6, last_eq _ a hs n h b6 g6]) hf
    have hf := put (k := 7) (by decide) (v := post (last (p x7) a n b7).toNat)
      (by rw [hF, ← e7, last_eq _ a hs n h b7 g7]) hf
    have hf := put (k := 8) (by decide) (v := post (last (p x8) a n b8).toNat)
      (by rw [hF, ← e8, last_eq _ a hs n h b8 g8]) hf
    have hf := put (k := 9) (by decide) (v := post (last (p x9) a n b9).toNat)
      (by rw [hF, ← e9, last_eq _ a hs n h b9 g9]) hf
    have hf := put (k := 10) (by decide) (v := post (last (p x10) a n b10).toNat)
      (by rw [hF, ← e10, last_eq _ a hs n h b10 g10]) hf
    have hf := put (k := 11) (by decide) (v := post (last (p x11) a n b11).toNat)
      (by rw [hF, ← e11, last_eq _ a hs n h b11 g11]) hf
    exact hf
  | succ c ih =>
    unfold search12
    split
    · rename_i h
      have := half_toNat h
      exact ih _ (by omega) _ _ _ _ _ _ _ _ _ _ _ _
        (probe_good _ a (hm _) hs n h _ g0) (probe_good _ a (hm _) hs n h _ g1) (probe_good _ a (hm _) hs n h _ g2)
        (probe_good _ a (hm _) hs n h _ g3) (probe_good _ a (hm _) hs n h _ g4) (probe_good _ a (hm _) hs n h _ g5)
        (probe_good _ a (hm _) hs n h _ g6) (probe_good _ a (hm _) hs n h _ g7) (probe_good _ a (hm _) hs n h _ g8)
        (probe_good _ a (hm _) hs n h _ g9) (probe_good _ a (hm _) hs n h _ g10) (probe_good _ a (hm _) hs n h _ g11)
    · rename_i h
      have put {k : Nat} (hk : k < 12) {o : Out β qs.size} {v : β} (hv : v = F (qs[i.toNat + k]'(by omega)))
          (hf : Filled F qs (i.toNat + k) o) : Filled F qs (i.toNat + (k + 1)) (o.put (i + USize.ofNat k) (hi k hk) v) :=
        hf.put (hi k hk) (hi' k hk) hv
      have hf := put (k := 0) (by decide) (v := post (last (p x0) a n b0).toNat)
        (by rw [hF, ← e0, last_eq _ a hs n h b0 g0]) hf
      have hf := put (k := 1) (by decide) (v := post (last (p x1) a n b1).toNat)
        (by rw [hF, ← e1, last_eq _ a hs n h b1 g1]) hf
      have hf := put (k := 2) (by decide) (v := post (last (p x2) a n b2).toNat)
        (by rw [hF, ← e2, last_eq _ a hs n h b2 g2]) hf
      have hf := put (k := 3) (by decide) (v := post (last (p x3) a n b3).toNat)
        (by rw [hF, ← e3, last_eq _ a hs n h b3 g3]) hf
      have hf := put (k := 4) (by decide) (v := post (last (p x4) a n b4).toNat)
        (by rw [hF, ← e4, last_eq _ a hs n h b4 g4]) hf
      have hf := put (k := 5) (by decide) (v := post (last (p x5) a n b5).toNat)
        (by rw [hF, ← e5, last_eq _ a hs n h b5 g5]) hf
      have hf := put (k := 6) (by decide) (v := post (last (p x6) a n b6).toNat)
        (by rw [hF, ← e6, last_eq _ a hs n h b6 g6]) hf
      have hf := put (k := 7) (by decide) (v := post (last (p x7) a n b7).toNat)
        (by rw [hF, ← e7, last_eq _ a hs n h b7 g7]) hf
      have hf := put (k := 8) (by decide) (v := post (last (p x8) a n b8).toNat)
        (by rw [hF, ← e8, last_eq _ a hs n h b8 g8]) hf
      have hf := put (k := 9) (by decide) (v := post (last (p x9) a n b9).toNat)
        (by rw [hF, ← e9, last_eq _ a hs n h b9 g9]) hf
      have hf := put (k := 10) (by decide) (v := post (last (p x10) a n b10).toNat)
        (by rw [hF, ← e10, last_eq _ a hs n h b10 g10]) hf
      have hf := put (k := 11) (by decide) (v := post (last (p x11) a n b11).toNat)
        (by rw [hF, ← e11, last_eq _ a hs n h b11 g11]) hf
      exact hf

/-! ## All queries -/

theorem start_le (a : Array α) (hs : a.usize.toNat = a.size) : (0 : USize).toNat + a.usize.toNat ≤ a.size := by
  rw [hs, USize.toNat_zero]; omega

@[specialize] def rest (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α)
    (hs : a.usize.toNat = a.size) (qs : Array κ) (m : USize) (hq : m.toNat = qs.size) (i : USize) (o : Out β qs.size) :
    Out β qs.size :=
  if h : i ≤ m ∧ USize.ofNat 1 ≤ m - i then
    have hi : i.toNat < qs.size := by have := (idx (by decide) h 0 (by decide)).2; omega
    rest p post a hs qs m hq (i + USize.ofNat 1)
      (o.put i hi (post (search1 p a hs (qs.uget i hi) a.usize ⟨0, start_le a hs⟩).toNat))
  else o
termination_by m.toNat - i.toNat
decreasing_by have := idx (by decide) h 1 (by decide); omega

@[specialize] def blocks (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α)
    (hs : a.usize.toNat = a.size) (qs : Array κ) (m : USize) (hq : m.toNat = qs.size) (i : USize) (o : Out β qs.size) :
    Out β qs.size :=
  if h : i ≤ m ∧ USize.ofNat 12 ≤ m - i then
    have hi : ∀ k, k < 12 → (i + USize.ofNat k).toNat < qs.size := fun k hk => by
      have := idx (by decide) h k (by omega); omega
    blocks p post a hs qs m hq (i + USize.ofNat 12) <|
      search12 p post a hs i hi
        (qs.uget (i + USize.ofNat 0) (hi 0 (by decide))) (qs.uget (i + USize.ofNat 1) (hi 1 (by decide)))
        (qs.uget (i + USize.ofNat 2) (hi 2 (by decide))) (qs.uget (i + USize.ofNat 3) (hi 3 (by decide)))
        (qs.uget (i + USize.ofNat 4) (hi 4 (by decide))) (qs.uget (i + USize.ofNat 5) (hi 5 (by decide)))
        (qs.uget (i + USize.ofNat 6) (hi 6 (by decide))) (qs.uget (i + USize.ofNat 7) (hi 7 (by decide)))
        (qs.uget (i + USize.ofNat 8) (hi 8 (by decide))) (qs.uget (i + USize.ofNat 9) (hi 9 (by decide)))
        (qs.uget (i + USize.ofNat 10) (hi 10 (by decide))) (qs.uget (i + USize.ofNat 11) (hi 11 (by decide)))
        a.usize
        ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩
        ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩
        ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ ⟨0, start_le a hs⟩ o
  else rest p post a hs qs m hq i o
termination_by m.toNat - i.toNat
decreasing_by have := idx (by decide) h 12 (by decide); omega

theorem start_good (p : α → Prop) (a : Array α) (hs : a.usize.toNat = a.size) :
    Good p a a.usize ⟨0, start_le a hs⟩ :=
  ⟨fun j _ hj => absurd hj (by simp), fun j hj h => by simp only [USize.toNat_zero] at h; omega⟩

theorem rest_filled (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α)
    (hs : a.usize.toNat = a.size) (hm : ∀ q, Monotone (p q) a) {F : κ → β} (hF : ∀ q, F q = post (firstP (p q) a 0))
    (qs : Array κ) (m : USize) (hq : m.toNat = qs.size) (i : USize) (o : Out β qs.size) (hle : i.toNat ≤ qs.size)
    (hf : Filled F qs i.toNat o) : Filled F qs qs.size (rest p post a hs qs m hq i o) := by
  fun_induction rest p post a hs qs m hq i o with
  | case1 i o h hi ih =>
    have e := (idx (by decide) h 1 (by decide)).1
    refine ih (by omega) ?_
    rw [e]
    exact hf.put hi rfl (by rw [hF, search1_eq p a hs hm _ _ _ (start_good _ a hs)]; rfl)
  | case2 i o h =>
    have : i.toNat = qs.size := by
      have h1 : i ≤ m := USize.le_iff_toNat_le.mpr (by omega)
      have h2 : ¬ USize.ofNat 1 ≤ m - i := fun c => h ⟨h1, c⟩
      rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ h1] at h2
      have : (USize.ofNat 1).toNat = 1 := USize.toNat_one
      omega
    exact this ▸ hf

theorem blocks_filled (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α)
    (hs : a.usize.toNat = a.size) (hm : ∀ q, Monotone (p q) a) {F : κ → β} (hF : ∀ q, F q = post (firstP (p q) a 0))
    (qs : Array κ) (m : USize) (hq : m.toNat = qs.size) (i : USize) (o : Out β qs.size) (hle : i.toNat ≤ qs.size)
    (hf : Filled F qs i.toNat o) : Filled F qs qs.size (blocks p post a hs qs m hq i o) := by
  fun_induction blocks p post a hs qs m hq i o with
  | case1 i o h hi ih =>
    have e := idx (by decide) h 12 (by decide)
    have ix (k : Nat) (hk : k < 12) : (i + USize.ofNat k).toNat = i.toNat + k := (idx (by decide) h k (by omega)).1
    have get (k : Nat) (hk : k < 12) : qs.uget (i + USize.ofNat k) (hi k hk) = qs[i.toNat + k]'(by omega) := by
      show qs[(i + USize.ofNat k).toNat]'_ = _
      simp only [ix k hk]
    refine ih (by omega) ?_
    rw [e.1]
    exact search12_filled p post a hs hm hF i hi ix (by omega) _ _ _ _ _ _ _ _ _ _ _ _
      (get 0 (by decide)) (get 1 (by decide)) (get 2 (by decide)) (get 3 (by decide)) (get 4 (by decide)) (get 5 (by decide)) (get 6 (by decide)) (get 7 (by decide)) (get 8 (by decide)) (get 9 (by decide)) (get 10 (by decide)) (get 11 (by decide)) _ _ (Nat.le_refl _)
      _ _ _ _ _ _ _ _ _ _ _ _ (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) (start_good _ a hs) o hf
  | case2 i o h => exact rest_filled p post a hs hm hF qs m hq i o hle hf

/-- The size tests succeed on all real arrays. -/
@[inline] def searchAll (p : κ → α → Prop) [∀ q x, Decidable (p q x)] (post : Nat → β) (a : Array α) (qs : Array κ)
    (slow : κ → β) : Array β :=
  if h : a.usize.toNat = a.size ∧ qs.usize.toNat = qs.size then
    (blocks p post a h.1 qs qs.usize h.2 0 ⟨Array.replicate qs.size (post 0), Array.size_replicate⟩).1
  else qs.map slow

/-- Many searches for the first element that satisfies a predicate which stays true along the array. -/
theorem rule {p : κ → α → Prop} [∀ q x, Decidable (p q x)] {post : Nat → β} {a : Array α} {qs : Array κ} {g : κ → Nat → Nat}
    (unfold₁ : ∀ q i, g q i = if h : i < a.size then if p q a[i] then i else g q (i + 1) else a.size)
    (sorted : ∀ q i, (h : i + 1 < a.size) → p q a[i] → p q a[i + 1]) :
    qs.map (fun q => post (g q 0)) = searchAll p post a qs (fun q => post (g q 0)) := by
  have hg (q : κ) (i : Nat) : g q i = firstP (p q) a i := by
    fun_induction firstP (p q) a i with
    | case1 i h hp => rw [unfold₁]; simp [h, hp]
    | case2 i h hp ih => rw [unfold₁]; simp [h, hp, ih]
    | case3 i h => rw [unfold₁]; simp [h]
  unfold searchAll
  split
  · rename_i h
    have hf := blocks_filled p post a h.1 sorted (F := fun q => post (g q 0)) (fun q => by rw [hg]) qs qs.usize h.2 0
      ⟨Array.replicate qs.size (post 0), Array.size_replicate⟩ (by simp) (fun j _ hj => absurd hj (by simp))
    generalize blocks p post a h.1 qs qs.usize h.2 0 _ = r at hf ⊢
    refine Array.ext (by rw [Array.size_map, r.2]) fun j h1 h2 => ?_
    rw [Array.getElem_map]
    exact (hf j (by simpa using h1) (by simpa using h1)).symm
  · rfl

end LeanNative.Rules.Search
