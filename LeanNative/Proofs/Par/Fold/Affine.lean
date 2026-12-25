import LeanNative.Transform.ParFold

/-! # The step of a fold is affine modulo `m`

`S.val_le`: the bound of an expression holds. `S.row_sound`: the row that `S.row` computes is right, that is
`e(s, x) = Σⱼ Aⱼ sⱼ + e(0, x)` modulo `m`, for every state below `m` and every byte. -/

namespace ThreadRules

theorem W.bits_pos (w : W) : 0 < w.bits := by cases w <;> decide
theorem W.card_pos (w : W) : 0 < w.card := Nat.two_pow_pos _
theorem W.card_le (w : W) : w.card ≤ 2 ^ 64 := by cases w <;> decide

theorem le_ones (n : Nat) : n ≤ ones n := by
  unfold ones; split
  · omega
  · have := Nat.lt_log2_self (n := n); omega

theorem ones_or {a b x y : Nat} (ha : a ≤ x) (hb : b ≤ y) : a ||| b ≤ ones (max x y) := by
  unfold ones; split
  · have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; decide
  · next h =>
    have := Nat.lt_log2_self (n := max x y)
    have := Nat.or_lt_two_pow (x := a) (y := b) (n := (max x y).log2 + 1) (by omega) (by omega)
    omega

theorem ones_xor {a b x y : Nat} (ha : a ≤ x) (hb : b ≤ y) : a ^^^ b ≤ ones (max x y) := by
  unfold ones; split
  · have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; decide
  · next h =>
    have := Nat.lt_log2_self (n := max x y)
    have := Nat.xor_lt_two_pow (x := a) (y := b) (n := (max x y).log2 + 1) (by omega) (by omega)
    omega

/-- The components are at most `top` and the byte is a byte. -/
structure Small (top : Nat) (s : List Nat) (x : Nat) : Prop where
  comp : ∀ i, s.getD i 0 ≤ top
  byte : x ≤ 255

theorem S.lit_of_typed {ws bo w n} (h : (S.lit w n).typed ws bo = true) : n % w.card = n :=
  Nat.mod_eq_of_lt (by simpa [S.typed] using h)

theorem S.typed_cast {ws bo w a} (h : (S.cast w a).typed ws bo = true) : a.typed ws bo = true := by
  simp only [S.typed, Bool.and_eq_true] at h; exact h.2

/-- `S.bound` is an upper bound. -/
theorem S.val_le {ws : List W} {bo : Bool} {top : Nat} {s : List Nat} {x : Nat} (hs : Small top s x) :
    ∀ e : S, e.typed ws bo = true → e.val s x ≤ e.bound top := by
  intro e
  induction e with
  | comp i => intro _; exact hs.comp i
  | byte => intro _; exact hs.byte
  | lit w n => intro h; simp only [S.val, S.bound, S.lit_of_typed h]; omega
  | cast w a ih =>
    intro h
    have := ih (S.typed_cast h)
    have h1 := Nat.mod_lt (a.val s x) w.card_pos
    have h2 := Nat.mod_le (a.val s x) w.card
    simp only [S.val, S.bound]; omega
  | bin w op a b iha ihb =>
    intro h
    simp only [S.typed, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨_, _⟩, ta⟩, tb⟩, tl⟩ := h
    have ha := iha ta
    have hb := ihb tb
    have lt := fun y => Nat.mod_lt y w.card_pos
    have le := fun y => Nat.mod_le y w.card
    cases op with
    | add => simp only [S.val, S.bound, WOp.val]; have := lt (a.val s x + b.val s x); have := le (a.val s x + b.val s x); omega
    | sub => simp only [S.val, S.bound, WOp.val]; have := lt (w.card - b.val s x + a.val s x); omega
    | mul =>
      simp only [S.val, S.bound, WOp.val]
      have := lt (a.val s x * b.val s x); have := le (a.val s x * b.val s x)
      have := Nat.mul_le_mul ha hb; omega
    | div => simp only [S.val, S.bound, WOp.val]; exact Nat.le_trans (Nat.div_le_self _ _) ha
    | mod =>
      have h1 := Nat.mod_le (a.val s x) (b.val s x)
      simp only [S.val, S.bound, WOp.val]
      split
      · rw [S.val, S.lit_of_typed tb] at h1 ⊢
        have := Nat.mod_lt (a.val s x) (Nat.succ_pos ‹Nat›); omega
      · omega
    | and =>
      simp only [S.val, S.bound, WOp.val]
      have := Nat.and_le_left (n := a.val s x) (m := b.val s x)
      have := Nat.and_le_right (n := a.val s x) (m := b.val s x); omega
    | or => exact ones_or ha hb
    | xor => exact ones_xor ha hb
    | shl =>
      cases b with
      | lit w' n =>
        simp only [decide_eq_true_eq] at tl
        simp only [S.val, S.bound, WOp.val, S.lit_of_typed tb, Nat.mod_eq_of_lt tl, Nat.shiftLeft_eq]
        have := lt (a.val s x * 2 ^ n); have := le (a.val s x * 2 ^ n)
        have := Nat.mul_le_mul_right (2 ^ n) ha; omega
      | _ => simp at tl
    | shr => simp only [S.val, S.bound, WOp.val, Nat.shiftRight_eq_div_pow]; exact Nat.le_trans (Nat.div_le_self _ _) ha

theorem S.val_free {s s' : List Nat} {x : Nat} : ∀ e : S, e.free = true → e.val s x = e.val s' x := by
  intro e
  induction e with
  | comp i => simp [S.free]
  | byte | lit => intro _; rfl
  | cast w a ih => intro h; simp only [S.val, ih h]
  | bin w op a b iha ihb =>
    intro h; simp only [S.free, Bool.and_eq_true] at h
    simp only [S.val, iha h.1, ihb h.2]

/-! ## Linear forms -/

/-- `Σⱼ aⱼ sⱼ`. -/
def lin : List Nat → List Nat → Nat
  | a :: as, s :: ss => a * s + lin as ss
  | _, _ => 0

theorem lin_zero (d : Nat) (s : List Nat) : lin (List.replicate d 0) s = 0 := by
  induction d generalizing s with
  | zero => cases s <;> rfl
  | succ d ih => cases s with
    | nil => rfl
    | cons a s => simp [List.replicate_succ, lin, ih]

theorem lin_zero_right (a : List Nat) (d : Nat) : lin a (List.replicate d 0) = 0 := by
  induction d generalizing a with
  | zero => cases a <;> rfl
  | succ d ih => cases a with
    | nil => rfl
    | cons a s => simp [List.replicate_succ, lin, ih]

theorem mod_add_congr {m a b c d : Nat} (h : a % m = b % m) (h' : c % m = d % m) : (a + c) % m = (b + d) % m := by
  rw [Nat.add_mod, h, h', ← Nat.add_mod]
theorem mod_mul_congr {m a b c d : Nat} (h : a % m = b % m) (h' : c % m = d % m) : (a * c) % m = (b * d) % m := by
  rw [Nat.mul_mod, h, h', ← Nat.mul_mod]

theorem lin_add (m : Nat) : ∀ {a b s : List Nat}, a.length = b.length →
    lin (List.zipWith (fun x y => (x + y) % m) a b) s % m = (lin a s + lin b s) % m
  | [], [], _, _ => by simp [lin]
  | a :: as, b :: bs, [], _ => by simp [lin]
  | a :: as, b :: bs, s :: ss, h => by
    have ih := lin_add m (a := as) (b := bs) (s := ss) (by simpa using h)
    simp only [List.zipWith_cons_cons, lin]
    rw [mod_add_congr (mod_mul_congr (Nat.mod_mod _ m) rfl) ih]
    congr 1; grind

theorem lin_scale (m k : Nat) (f : Nat → Nat) (hf : ∀ x, f x % m = (x * k) % m) : ∀ {a s : List Nat},
    lin (a.map f) s % m = (lin a s * k) % m
  | [], _ => by simp [lin]
  | a :: as, [] => by simp [lin]
  | a :: as, s :: ss => by
    simp only [List.map_cons, lin]
    rw [mod_add_congr (mod_mul_congr (hf a) rfl) (lin_scale m k f hf (a := as) (s := ss))]
    congr 1; grind

theorem lin_unit (m : Nat) (f : Nat → Nat) (i : Nat) : ∀ (d k : Nat) (s : List Nat), s.length = d →
    (∀ j, f j = if j = i then 1 % m else 0) →
    lin ((List.range' k d).map f) s % m = (if k ≤ i then s.getD (i - k) 0 else 0) % m
  | 0, k, [], _, _ => by simp [lin]
  | d + 1, k, s :: ss, h, hf => by
    have ih := lin_unit m f i d (k + 1) ss (by simpa using h) hf
    simp only [List.range'_succ, List.map_cons, lin, hf]
    rw [mod_add_congr rfl ih]
    by_cases h1 : k = i
    · subst h1
      simp only [↓reduceIte, Nat.le_refl, Nat.sub_self, List.getD_cons_zero, Nat.not_succ_le_self]
      rw [Nat.add_zero, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
    · by_cases h2 : k < i
      · have e : i - k = i - (k + 1) + 1 := by omega
        simp only [h1, ↓reduceIte, show k + 1 ≤ i by omega, show k ≤ i by omega, e, List.getD_cons_succ, Nat.zero_mul, Nat.zero_add]
      · simp only [h1, ↓reduceIte, show ¬ k + 1 ≤ i by omega, show ¬ k ≤ i by omega, Nat.zero_mul]

/-! ## The derived row -/

/-- An operation that does not wrap, or wraps at a multiple of `m`, keeps the value modulo `m`. -/
theorem wrap_mod {m c raw y : Nat} (h : (decide (raw < c) || c % m == 0) = true) (hy : y ≤ raw) : y % c % m = y % m := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (a := y) (b := c) (by omega)]
  · exact Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h)

theorem Small.zero {top s x} (h : Small top s x) (d : Nat) : Small top (List.replicate d 0) x :=
  ⟨fun i => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp, h.byte⟩

/-- The row of an expression is right. -/
theorem S.row_sound {ws : List W} {bo : Bool} {d m top : Nat} {s : List Nat} {x : Nat} (hd : s.length = d)
    (hs : Small top s x) : ∀ (e : S) {A : List Nat}, e.typed ws bo = true → e.row d m top = some A →
    A.length = d ∧ e.val s x % m = (lin A s + e.val (List.replicate d 0) x) % m := by
  have hz := hs.zero d
  intro e
  induction e with
  | comp i =>
    intro A _ h
    simp only [S.row, Option.some.injEq] at h; subst h
    refine ⟨by simp, ?_⟩
    have := lin_unit m (fun j => if j = i then 1 % m else 0) i d 0 s hd (fun _ => rfl)
    rw [← List.range_eq_range'] at this
    simp only [S.val]
    rw [mod_add_congr this rfl]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  | byte | lit =>
    intro A _ h; simp only [S.row, Option.some.injEq] at h; subst h
    exact ⟨by simp, by simp [S.val, lin_zero]⟩
  | cast w a ih =>
    intro A t h
    have t : a.typed ws bo = true := S.typed_cast t
    unfold S.row at h
    split at h
    · next hf =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp, by simp only [S.val, lin_zero, Nat.zero_add, S.val_free (s' := List.replicate d 0) a hf]⟩
    · split at h
      · next hw =>
        obtain ⟨hl, hv⟩ := ih t h
        have hw : (decide (a.bound top < w.card) || w.card % m == 0) = true := by simpa using hw
        refine ⟨hl, ?_⟩
        simp only [S.val]
        rw [wrap_mod hw (S.val_le hs a t), hv]
        exact mod_add_congr rfl (wrap_mod hw (S.val_le hz a t)).symm
      · cases h
  | bin w op a b iha ihb =>
    intro A t h
    have t' := t
    simp only [S.typed, Bool.and_eq_true] at t'
    obtain ⟨⟨⟨⟨_, _⟩, ta⟩, tb⟩, tl⟩ := t'
    have la := S.val_le hs a ta
    have lb := S.val_le hs b tb
    have za := S.val_le hz a ta
    have zb := S.val_le hz b tb
    unfold S.row at h
    split at h
    · next hf =>
      simp only [Bool.and_eq_true] at hf
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp, by simp only [S.val, lin_zero, Nat.zero_add, S.val_free (s' := List.replicate d 0) a hf.1,
        S.val_free (s' := List.replicate d 0) b hf.2]⟩
    · dsimp only at h
      split at h
      · -- add
        split at h
        · next hw =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨A1, h1, A2, h2, rfl⟩ := h
          obtain ⟨l1, v1⟩ := iha ta h1
          obtain ⟨l2, v2⟩ := ihb tb h2
          refine ⟨by simp [l1, l2], ?_⟩
          simp only [S.val, WOp.val]
          rw [wrap_mod hw (Nat.add_le_add la lb), mod_add_congr v1 v2,
            mod_add_congr (lin_add m (l1.trans l2.symm)) (wrap_mod hw (Nat.add_le_add za zb))]
          congr 1; omega
        · cases h
      · -- mul by a literal on the right
        split at h
        · next hw =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨A1, h1, rfl⟩ := h
          obtain ⟨l1, v1⟩ := iha ta h1
          refine ⟨by simp [l1], ?_⟩
          simp only [S.val, WOp.val, S.lit_of_typed tb] at lb zb ⊢
          rw [wrap_mod hw (Nat.mul_le_mul la lb), mod_mul_congr v1 rfl,
            mod_add_congr (lin_scale m _ _ (fun x => Nat.mod_mod _ _)) (wrap_mod hw (Nat.mul_le_mul za zb))]
          congr 1; grind
        · cases h
      · -- mul by a literal on the left
        split at h
        · next hw =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨A1, h1, rfl⟩ := h
          obtain ⟨l1, v1⟩ := ihb tb h1
          refine ⟨by simp [l1], ?_⟩
          simp only [S.val, WOp.val, S.lit_of_typed ta] at la za ⊢
          rw [wrap_mod hw (Nat.mul_le_mul la lb), mod_mul_congr rfl v1,
            mod_add_congr (lin_scale m _ _ (fun x => by rw [Nat.mod_mod, Nat.mul_comm])) (wrap_mod hw (Nat.mul_le_mul za zb))]
          congr 1; grind
        · cases h
      · -- shift left
        split at h
        · next hw =>
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨A1, h1, rfl⟩ := h
          obtain ⟨l1, v1⟩ := iha ta h1
          refine ⟨by simp [l1], ?_⟩
          simp only [decide_eq_true_eq] at tl
          simp only [S.val, WOp.val, S.lit_of_typed tb, Nat.mod_eq_of_lt tl, Nat.shiftLeft_eq]
          rw [wrap_mod hw (Nat.mul_le_mul_right _ la), mod_mul_congr v1 rfl,
            mod_add_congr (lin_scale m _ _ (fun x => Nat.mod_mod _ _)) (wrap_mod hw (Nat.mul_le_mul_right _ za))]
          congr 1; grind
        · cases h
      · -- remainder
        split at h
        · next hw =>
          obtain ⟨l1, v1⟩ := iha ta h
          refine ⟨l1, ?_⟩
          have dv := Nat.dvd_of_mod_eq_zero hw.2
          simp only [S.val, WOp.val, S.lit_of_typed tb]
          rw [Nat.mod_mod_of_dvd _ dv, v1]
          exact mod_add_congr rfl (Nat.mod_mod_of_dvd _ dv).symm
        · cases h
      · cases h

end ThreadRules
