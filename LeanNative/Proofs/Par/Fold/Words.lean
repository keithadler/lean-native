import LeanNative.Proofs.Par.Fold.Join

/-! # The generated words compute the steps, the joins and the result

The state is packed in one word. `step_eval`, `join_eval` and `result_eval`: the 64-bit expressions that the
compiler makes from a `Fold` have the values that `Join.lean` speaks about. -/

namespace ThreadRules
open LeanNative.Replace (Exp Op Val arg)

theorem u_lit (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

section
variable {vs : List Val} {i acc : UInt64}

/-- `e` has the value `n`. -/
abbrev Is (vs : List Val) (i acc : UInt64) (e : Exp) (n : Nat) : Prop := (e.eval vs i acc).toNat = n

theorem Is.lt {e n} (h : Is vs i acc e n) : n < 2 ^ 64 := h ▸ UInt64.toNat_lt _
theorem is_lit {n} (h : n < 2 ^ 64) : Is vs i acc (.lit n) n := u_lit n h
theorem Is.add {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) (h : x + y < 2 ^ 64) : Is vs i acc (.bin .add a b) (x + y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_add] at *; rw [ha, hb, Nat.mod_eq_of_lt h]
theorem Is.mul {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) (h : x * y < 2 ^ 64) : Is vs i acc (.bin .mul a b) (x * y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_mul] at *; rw [ha, hb, Nat.mod_eq_of_lt h]
theorem Is.add' {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .add a b) ((x + y) % 2 ^ 64) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_add] at *; rw [ha, hb]
theorem Is.mul' {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .mul a b) (x * y % 2 ^ 64) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_mul] at *; rw [ha, hb]
theorem Is.sub' {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .sub a b) ((2 ^ 64 - y + x) % 2 ^ 64) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_sub] at *; rw [ha, hb]
theorem Is.div {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .div a b) (x / y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_div] at *; rw [ha, hb]
theorem Is.mod {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .mod a b) (x % y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_mod] at *; rw [ha, hb]
theorem Is.and {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .and a b) (x &&& y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_and] at *; rw [ha, hb]
theorem Is.or {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .or a b) (x ||| y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_or] at *; rw [ha, hb]
theorem Is.xor {a b x y} (ha : Is vs i acc a x) (hb : Is vs i acc b y) : Is vs i acc (.bin .xor a b) (x ^^^ y) := by
  simp only [Is, Exp.eval, Op.eval, UInt64.toNat_xor] at *; rw [ha, hb]

/-! ## Source expressions -/

/-- Values stay inside their word. -/
theorem S.val_lt {ws : List W} {bo : Bool} {s : List Nat} {x : Nat} (hx : x ≤ 255) (hw : ∀ i < ws.length, s.getD i 0 < (ws.getD i .w8).card) :
    ∀ e : S, e.typed ws bo = true → e.val s x < (e.width ws).card := by
  intro e
  induction e with
  | comp i => intro h; exact hw i (by simpa [S.typed] using h)
  | byte => intro _; simp only [S.val, S.width, W.card, W.bits]; omega
  | lit w n => intro _; exact Nat.mod_lt _ w.card_pos
  | cast w a _ => intro _; exact Nat.mod_lt _ w.card_pos
  | bin w op a b iha ihb =>
    intro h
    simp only [S.typed, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨wa, wb⟩, ta⟩, tb⟩, _⟩ := h
    have ha := iha ta; have hb := ihb tb
    rw [wa] at ha; rw [wb] at hb
    simp only [S.val, S.width]
    cases op <;> simp only [WOp.val]
    case add | sub | mul | shl => exact Nat.mod_lt _ w.card_pos
    case div => exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
    case mod => exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
    case and => exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    case or => exact Nat.or_lt_two_pow ha hb
    case xor => exact Nat.xor_lt_two_pow ha hb
    case shr => rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha

/-- `wrapE` gives `y % 2 ^ w` from an expression that holds `y % 2 ^ 64`. -/
theorem is_wrap {w : W} {raw y : Nat} {e : Exp} (h : Is vs i acc e (y % 2 ^ 64)) (hy : y ≤ raw) :
    Is vs i acc (wrapE w raw e) (y % w.card) := by
  have dv : w.card ∣ 2 ^ 64 := by cases w <;> decide
  unfold wrapE
  split
  · next c =>
    rcases c with c | c
    · have := w.card_le
      rw [Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega)] at h
      rw [Nat.mod_eq_of_lt (show y < w.card by omega)]; exact h
    · subst c; exact h
  · next c =>
    have : w.card < 2 ^ 64 := by cases w <;> simp_all [W.card, W.bits]
    have := h.mod (is_lit (vs := vs) (i := i) (acc := acc) this)
    rwa [Nat.mod_mod_of_dvd _ dv] at this

/-- The word expression of a source expression has its value. -/
theorem S.exp_eval {ws : List W} {bo : Bool} {top : Nat} {s : List Nat} {x : Nat} (hs : Small top s x) {cs : Nat → Exp} {xe : Exp}
    (hw : ∀ i < ws.length, s.getD i 0 < (ws.getD i .w8).card)
    (hc : ∀ j < ws.length, Is vs i acc (cs j) (s.getD j 0)) (hx : bo = true → Is vs i acc xe x) :
    ∀ e : S, e.typed ws bo = true → Is vs i acc (e.exp top cs xe) (e.val s x) := by
  intro e
  induction e with
  | comp i => intro h; exact hc i (by simpa [S.typed] using h)
  | byte => intro h; exact hx h
  | lit w n =>
    intro h; simp only [S.val, S.exp, S.lit_of_typed h]
    have h : n < w.card := by simpa [S.typed] using h
    exact is_lit (Nat.lt_of_lt_of_le h w.card_le)
  | cast w a ih =>
    intro h
    have h : a.typed ws bo = true := by simpa [S.typed] using h
    have ih := ih h
    exact is_wrap (y := a.val s x) (by rw [Nat.mod_eq_of_lt ih.lt]; exact ih) (S.val_le hs a h)
  | bin w op a b iha ihb =>
    intro h
    simp only [S.typed, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨wa, wb⟩, ta⟩, tb⟩, tl⟩ := h
    have la := S.val_le hs a ta
    have lb := S.val_le hs b tb
    have ca := S.val_lt hs.byte hw a ta
    have cb := S.val_lt hs.byte hw b tb
    rw [wa] at ca; rw [wb] at cb
    have iha := iha ta; have ihb := ihb tb
    cases op with
    | add => exact is_wrap (iha.add' ihb) (Nat.add_le_add la lb)
    | mul => exact is_wrap (iha.mul' ihb) (Nat.mul_le_mul la lb)
    | div => exact iha.div ihb
    | mod => exact iha.mod ihb
    | and => exact iha.and ihb
    | or => exact iha.or ihb
    | xor => exact iha.xor ihb
    | sub =>
      simp only [S.exp, S.val, WOp.val]
      split
      · next h => subst h; exact iha.sub' ihb
      · next h =>
        have c32 : w.card ≤ 2 ^ 32 := by cases w <;> simp_all [W.card, W.bits]
        have l := is_lit (vs := vs) (i := i) (acc := acc) (n := w.card) (by omega)
        have h1 := l.sub' ihb
        rw [show (2 ^ 64 - b.val s x + w.card) % 2 ^ 64 = w.card - b.val s x by omega] at h1
        exact (h1.add iha (by omega)).mod l
    | shl =>
      cases b with
      | lit w' n =>
        simp only [decide_eq_true_eq] at tl
        simp only [S.exp, S.val, WOp.val, S.lit_of_typed tb, Nat.mod_eq_of_lt tl, Nat.shiftLeft_eq]
        have hn : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by cases w <;> simp only [W.bits] at tl <;> omega)
        exact is_wrap (iha.mul' (is_lit hn)) (Nat.mul_le_mul_right _ la)
      | _ => simp at tl
    | shr =>
      cases b with
      | lit w' n =>
        simp only [decide_eq_true_eq] at tl
        simp only [S.exp, S.val, WOp.val, S.lit_of_typed tb, Nat.mod_eq_of_lt tl, Nat.shiftRight_eq_div_pow]
        have hn : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by cases w <;> simp only [W.bits] at tl <;> omega)
        exact iha.div (is_lit hn)
      | _ => simp at tl

/-! ## The packed word -/

namespace Fold
variable {F : Fold}

theorem packN_cons (a : Nat) (as : List Nat) : F.packN (a :: as) = a + F.packN as * 2 ^ F.radix := by
  cases as <;> simp [packN]

theorem packN_lt : ∀ {l : List Nat}, (∀ i, l.getD i 0 < 2 ^ F.radix) → F.packN l < 2 ^ (F.radix * l.length)
  | [], _ => by simp [packN]
  | a :: as, h => by
    have h0 : a < 2 ^ F.radix := h 0
    have ih := packN_lt (l := as) (fun i => h (i + 1))
    rw [packN_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have : (F.packN as + 1) * 2 ^ F.radix ≤ 2 ^ (F.radix * as.length) * 2 ^ F.radix := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul] at this; omega

theorem packN_div : ∀ {l : List Nat} (i : Nat), (∀ i, l.getD i 0 < 2 ^ F.radix) → F.packN l / 2 ^ (F.radix * i) = F.packN (l.drop i)
  | l, 0, _ => by simp
  | [], i + 1, _ => by simp [packN]
  | a :: as, i + 1, h => by
    have h0 : a < 2 ^ F.radix := h 0
    rw [packN_cons, Nat.mul_succ, Nat.add_comm (F.radix * i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h0, Nat.zero_add, packN_div i (fun i => h (i + 1))]
    rfl

theorem radix_dim (_ : F.Ok) : F.radix * F.dim ≤ 64 := Nat.div_mul_le_self _ _

theorem Below.radix {s : List Nat} (h : F.Ok) (hs : Below F.dim F.m s) (i : Nat) : s.getD i 0 < 2 ^ F.radix :=
  Nat.lt_of_lt_of_le (hs.lt i) h.radix

theorem unpack_eval (h : F.Ok) {s : List Nat} (hs : Below F.dim F.m s) {e : Exp} (he : Is vs i acc e (F.packN s)) {j : Nat} (hj : j < F.dim) :
    Is vs i acc (F.unpack e j) (s.getD j 0) := by
  have rd := radix_dim h
  have hj' : j < s.length := hs.len ▸ hj
  have hi : Is vs i acc (if j = 0 then e else .bin .div e (.lit (2 ^ (F.radix * j)))) (F.packN (s.drop j)) := by
    split
    · next h0 => subst h0; simpa using he
    · have : F.radix * j < 64 := by
        have : F.radix * (j + 1) ≤ F.radix * F.dim := Nat.mul_le_mul_left _ hj
        have : 0 < F.radix := Nat.div_pos (by have := h.dim3; omega) (by have := h.dim1; omega)
        rw [Nat.mul_succ] at *; omega
      have := he.div (is_lit (vs := vs) (i := i) (acc := acc) (Nat.pow_lt_pow_right (a := 2) (by omega) this))
      rwa [packN_div j (Below.radix h hs)] at this
  have dr : s.drop j = s.getD j 0 :: s.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hj']; simp [List.getD_eq_getElem?_getD, hj']
  unfold unpack
  dsimp only
  split
  · next hl =>
    rw [dr, List.drop_eq_nil_of_le (by have := hs.len; omega)] at hi; exact hi
  · next hl =>
    have r32 : F.radix ≤ 32 := by unfold radix; exact Nat.div_le_of_le_mul (by omega)
    have := hi.mod (is_lit (vs := vs) (i := i) (acc := acc) (n := 2 ^ F.radix) (Nat.pow_lt_pow_right (by omega) (by omega)))
    rwa [dr, packN_cons, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Below.radix h hs j)] at this

theorem pack_eval : ∀ {es : List Exp} {l : List Nat}, es.length = l.length → (∀ i, l.getD i 0 < 2 ^ F.radix) → F.radix * l.length ≤ 64 →
    (∀ j, (h : j < es.length) → Is vs i acc es[j] (l.getD j 0)) → Is vs i acc (F.pack es) (F.packN l)
  | [], [], _, _, _, _ => is_lit (by decide)
  | [_], [_], _, _, _, h => h 0 (by simp)
  | e :: e' :: es, a :: b :: l, hl, hr, hd, h => by
    have ih := pack_eval (es := e' :: es) (l := b :: l) (by simpa using hl) (fun i => hr (i + 1))
      (Nat.le_trans (Nat.mul_le_mul_left _ (by simp)) hd) (fun j hj => h (j + 1) (by simpa using hj))
    have h0 := h 0 (by simp)
    have lt := packN_lt hr
    have lt : F.packN (a :: b :: l) < 2 ^ 64 := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) hd)
    rw [packN_cons] at lt ⊢
    have r : F.radix < 64 := by
      simp only [List.length_cons, Nat.mul_add] at hd
      by_cases h0 : F.radix = 0 <;> omega
    exact h0.add (ih.mul (is_lit (Nat.pow_lt_pow_right (by omega) r)) (by omega)) lt

/-! ## Step, join, result -/

/-- `rowE` has the value of the row modulo `m`, and is small. -/
theorem rowE_eval (h : F.Ok) {s : List Nat} (hs : Below F.dim F.m s) {e : Exp} (he : Is vs i acc e (F.packN s)) :
    ∀ (row : List Nat) (k : Nat), k + row.length ≤ F.dim → (∀ a ∈ row, a < F.m) →
    match (((row.zipIdx k).filterMap fun (n, j) =>
      if n = 0 then none
      else if n = 1 then some (F.unpack e j)
      else some (.bin .mod (.bin .mul (.lit n) (F.unpack e j)) (.lit F.m))).foldr
        (fun e r => some (match r with | none => e | some r => .bin .add e r)) none : Option Exp) with
    | none => sg row.length (fun j => row.getD j 0 * s.getD (k + j) 0) % F.m = 0
    | some r => ∃ v, Is vs i acc r v ∧ v < row.length * F.m ∧ v % F.m = sg row.length (fun j => row.getD j 0 * s.getD (k + j) 0) % F.m := by
  intro row
  have sgc : ∀ (a : Nat) (row : List Nat) (k : Nat), sg (a :: row).length (fun j => (a :: row).getD j 0 * s.getD (k + j) 0) =
      a * s.getD k 0 + sg row.length (fun j => row.getD j 0 * s.getD (k + 1 + j) 0) := by
    intro a row k
    simp only [sg, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    congr 2
    apply List.map_congr_left; intro j _
    simp only [Function.comp, List.getD_cons_succ]; congr 2; omega
  have m2 := h.m2
  have m32 := h.m32
  have d3 := h.dim3
  induction row with
  | nil => intro k _ _; simp [sg]
  | cons a row ih =>
    intro k hk ha
    have ih := ih (k + 1) (by simp only [List.length_cons] at hk; omega) (fun b hb => ha b (by simp [hb]))
    have hkd : k < F.dim := by simp only [List.length_cons] at hk; omega
    have hrl : row.length ≤ 2 := by simp only [List.length_cons] at hk; omega
    have u := unpack_eval h hs he hkd
    have sk := hs.lt k
    have ham : a < F.m := ha a (by simp)
    simp only [List.zipIdx_cons, List.filterMap_cons]
    rw [sgc]
    -- one more summand `t` of value `v0`
    have more : ∀ {t : Exp} {v0 : Nat}, Is vs i acc t v0 → v0 < F.m → v0 % F.m = a * s.getD k 0 % F.m →
        ∀ (rest : Option Exp), (match rest with
          | none => sg row.length (fun j => row.getD j 0 * s.getD (k + 1 + j) 0) % F.m = 0
          | some r => ∃ v, Is vs i acc r v ∧ v < row.length * F.m ∧ v % F.m = sg row.length (fun j => row.getD j 0 * s.getD (k + 1 + j) 0) % F.m) →
        ∃ v, Is vs i acc (match rest with | none => t | some r => .bin .add t r) v ∧ v < (a :: row).length * F.m ∧
          v % F.m = (a * s.getD k 0 + sg row.length (fun j => row.getD j 0 * s.getD (k + 1 + j) 0)) % F.m := by
      intro t v0 h0 hl he rest hr
      cases rest with
      | none =>
        refine ⟨v0, h0, ?_, ?_⟩
        · simp only [List.length_cons, Nat.add_mul]; omega
        · rw [← Nat.add_zero v0]; exact mod_add_congr he (by rw [Nat.zero_mod]; exact hr.symm)
      | some r =>
        obtain ⟨v, h1, h2, h3⟩ := hr
        have : row.length * F.m ≤ 2 * F.m := Nat.mul_le_mul_right _ hrl
        refine ⟨v0 + v, h0.add h1 (by omega), ?_, mod_add_congr he h3⟩
        simp only [List.length_cons, Nat.add_mul]; omega
    by_cases a0 : a = 0
    · subst a0
      simp only [↓reduceIte, Nat.zero_mul, Nat.zero_add]
      split at ih
      · next e => simp only [e]; exact ih
      · next r e =>
        simp only [e]
        obtain ⟨v, h1, h2, h3⟩ := ih
        exact ⟨v, h1, by simp only [List.length_cons, Nat.add_mul]; omega, h3⟩
    · by_cases a1 : a = 1
      · subst a1
        simp only [Nat.one_ne_zero, ↓reduceIte, List.foldr_cons]
        exact more u sk (by rw [Nat.one_mul]) _ ih
      · simp only [a0, a1, ↓reduceIte, List.foldr_cons]
        have p : a * s.getD k 0 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) (by omega)
        refine more (((is_lit (by omega)).mul u (by omega)).mod (is_lit (by omega))) (Nat.mod_lt _ (by omega)) (Nat.mod_mod _ _) _ ih

/-- The entries that `S.row` derives are reduced. -/
theorem _root_.ThreadRules.S.row_lt {d m top : Nat} (hm : 0 < m) : ∀ (e : S) {r : List Nat}, e.row d m top = some r → ∀ a ∈ r, a < m := by
  have z : ∀ {a}, a ∈ List.replicate d 0 → a < m := fun h => by rw [(List.mem_replicate.mp h).2]; exact hm
  have mp : ∀ {l : List Nat} {f : Nat → Nat} {a}, (∀ x, f x < m) → a ∈ l.map f → a < m := fun h h' => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h'; exact h x
  intro e
  induction e with
  | comp i => 
    intro r h; simp only [S.row, Option.some.injEq] at h; subst h
    exact fun a ha => mp (fun x => by split; exact Nat.mod_lt _ hm; exact hm) ha
  | byte => intro r h; simp only [S.row, Option.some.injEq] at h; subst h; exact fun _ => z
  | lit => intro r h; simp only [S.row, Option.some.injEq] at h; subst h; exact fun _ => z
  | cast w a ih =>
    intro r h; simp only [S.row] at h
    split at h
    · cases h; exact fun _ => z
    · split at h
      · exact ih h
      · cases h
  | bin w op a b iha ihb =>
    intro r h
    unfold S.row at h
    split at h
    · cases h; exact fun _ => z
    · dsimp only at h
      split at h
      · split at h
        · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨ra, _, rb, _, rfl⟩ := h
          intro a ha
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          rw [List.getElem_zipWith]; exact Nat.mod_lt _ hm
        · cases h
      all_goals first
        | (split at h
           · first
             | (simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
                obtain ⟨ra, _, rfl⟩ := h
                exact fun a ha => mp (fun x => Nat.mod_lt _ hm) ha)
             | exact iha h
           · cases h)
        | cases h

theorem mapM_row {A : List (List Nat)} (hA : F.rows = some A) (hm : 0 < F.m) (i : Nat) : ∀ a ∈ A.getD i [], a < F.m := by
  obtain ⟨h1, h2⟩ := mapM_getD _ hA
  by_cases hi : i < F.steps.length
  · obtain ⟨b, hb, hr⟩ := h2 i hi
    rw [show A.getD i [] = b by simp [List.getD_eq_getElem?_getD, hr]]
    exact S.row_lt hm _ hb
  · rw [show A.getD i [] = [] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show A.length ≤ i by omega)]]
    simp

theorem rowE_is (h : F.Ok) {s : List Nat} (hs : Below F.dim F.m s) {e : Exp} (he : Is vs i acc e (F.packN s)) {row : List Nat}
    (hl : row.length = F.dim) (ha : ∀ a ∈ row, a < F.m) :
    match F.rowE e row with
    | none => sg F.dim (fun j => row.getD j 0 * s.getD j 0) % F.m = 0
    | some r => ∃ v, Is vs i acc r v ∧ v < 2 ^ 34 ∧ v % F.m = sg F.dim (fun j => row.getD j 0 * s.getD j 0) % F.m := by
  have k := rowE_eval h hs he row 0 (by omega) ha
  simp only [hl, Nat.zero_add] at k
  change (match F.rowE e row with
    | none => sg F.dim (fun j => row.getD j 0 * s.getD j 0) % F.m = 0
    | some r => ∃ v, Is vs i acc r v ∧ v < F.dim * F.m ∧ v % F.m = sg F.dim (fun j => row.getD j 0 * s.getD j 0) % F.m) at k
  have : F.dim * F.m ≤ 3 * F.m := Nat.mul_le_mul_right _ h.dim3
  have := h.m32
  revert k
  cases F.rowE e row with
  | none => exact id
  | some r => exact fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, by omega, h3⟩

theorem lit_m (h : F.Ok) : Is vs i acc (.lit F.m) F.m := is_lit (by have := h.m32; omega)

/-- One turn of the loop is the source's step. -/
theorem step_eval (h : F.Ok) {s : List Nat} {x : Nat} (hs : Below F.dim F.m s) (hx : x ≤ 255)
    (ha : acc.toNat = F.packN s) (hr : Is vs i acc (.read 1 .idx) x) :
    Is vs i acc F.step (F.packN (F.stepV s x)) := by
  obtain ⟨A, hA, rows⟩ := h.rows_eq
  have b := h.affine.below hs hx
  have m2 := h.m2
  have m32 := h.m32
  unfold step
  simp only [hA, Option.getD_some]
  refine pack_eval (by simp [stepV]) (Below.radix h b) (by rw [b.len]; exact radix_dim h) ?_
  intro j hj
  have hj' : j < F.steps.length := by simpa using hj
  have hj : j < F.dim := hj'
  have t := h.typed _ (List.getElem_mem hj')
  have hz := below_zero (d := F.dim) (m := F.m) (by omega)
  have c : Is vs i acc ((F.steps[j]'hj').exp F.top (fun _ => .lit 0) (.read 1 .idx)) ((F.steps[j]'hj').val (List.replicate F.dim 0) x) := by
    refine S.exp_eval (Below.small hz hx) ?_ ?_ (fun _ => hr) _ t
    · intro i _; rw [zero_getD]; exact W.card_pos _
    · intro j _; rw [zero_getD]; exact is_lit (by decide)
  have cl : (F.steps[j]'hj').val (List.replicate F.dim 0) x < F.m :=
    Nat.lt_of_le_of_lt (S.val_le (Below.small hz hx) _ t) (h.reduced _ (List.getElem_mem hj'))
  have e1 : (F.stepV s x).getD j 0 = (F.steps[j]'hj').val s x := by simp [stepV, List.getD_eq_getElem?_getD, hj']
  have e2 : (F.steps[j]'hj').val s x < F.m := e1 ▸ b.lt j
  obtain ⟨al, av⟩ := rows j hj
  have av := av hs hx
  rw [lin_eq_sg al hs.len] at av
  have row := rowE_is (vs := vs) (i := i) (acc := acc) h hs (e := .acc) ha al (mapM_row hA (by omega) j)
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  rw [e1, ← Nat.mod_eq_of_lt e2]
  refine Eq.trans ?_ av.symm
  split at row
  · next e => 
    simp only [e]
    refine Eq.trans (c.mod (lit_m h)) ?_
    conv => lhs; rw [← Nat.zero_add (S.val _ _ _)]
    exact mod_add_congr (by rw [row, Nat.zero_mod]) rfl
  · next r e =>
    simp only [e]
    obtain ⟨v, h1, h2, h3⟩ := row
    exact Eq.trans ((h1.add c (by omega)).mod (lit_m h)) (mod_add_congr h3 rfl)

/-- The generated join. -/
theorem join_eval (h : F.Ok) {s r : List Nat} {L : Nat} (hs : Below F.dim F.m s) (hr : Below F.dim F.m r) {es er eL : Exp}
    (h1 : Is vs i acc es (F.packN s)) (h2 : Is vs i acc er (F.packN r)) (h3 : Is vs i acc eL L) :
    Is vs i acc (F.join es er eL) (F.packN (F.joinV s r L)) := by
  have m2 := h.m2
  have m32 := h.m32
  have b := below_joinV (F := F) (by omega) s r L
  unfold join
  refine pack_eval (by simp [joinV]) (Below.radix h b) (by rw [b.len]; exact radix_dim h) ?_
  intro j hj
  have hj : j < F.dim := by simpa using hj
  simp only [List.getElem_map, List.getElem_range]
  rw [joinV, getD_map_range _ _ hj]
  have sj := hs.lt j
  have rj := hr.lt j
  have sum := (unpack_eval h hs h1 hj).add (unpack_eval h hr h2 hj) (by omega)
  have hn : F.nil.getD j [] = (List.range F.dim).map fun k =>
      if j = k then (entry (F.rows.getD []) j k + (F.m - 1)) % F.m else entry (F.rows.getD []) j k := by
    rw [nil, getD_map_range _ _ hj]
  have row := rowE_is h hs h1 (row := F.nil.getD j []) (by rw [hn]; simp) (by
    rw [hn]; intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    split
    · exact Nat.mod_lt _ (by omega)
    · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp h.rows
      simp only [hA, Option.getD_some, entry]
      by_cases hk : k < (A.getD j []).length
      · rw [show (A.getD j []).getD k 0 = (A.getD j [])[k] by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl]
        exact mapM_row hA (by omega) j _ (List.getElem_mem hk)
      · rw [show (A.getD j []).getD k 0 = 0 by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl]; omega)
  have e : ∀ k, (F.nil.getD j []).getD k 0 = F.N j k := fun _ => rfl
  simp only [e] at row
  split at row
  · next q =>
    simp only [q]
    refine Eq.trans (sum.mod (lit_m h)) ?_
    conv => lhs; rw [← Nat.add_zero (_ + _)]
    exact mod_add_congr rfl (by rw [Nat.mul_mod, row, Nat.mul_zero])
  · next q =>
    simp only [q]
    obtain ⟨v, h4, h5, h6⟩ := row
    have l1 : L % F.m < F.m := Nat.mod_lt _ (by omega)
    have l2 : v % F.m < F.m := Nat.mod_lt _ (by omega)
    have p : L % F.m * (v % F.m) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    refine Eq.trans ((sum.add ((h3.mod (lit_m h)).mul (h4.mod (lit_m h)) (by omega)) (by omega)).mod (lit_m h)) ?_
    exact mod_add_congr rfl (mod_mul_congr (Nat.mod_mod _ _) ((Nat.mod_mod _ _).trans h6))

/-- The generated result is the source's last expression. -/
theorem result_eval (h : F.Ok) {s : List Nat} (hs : Below F.dim F.m s) {e : Exp} (he : Is vs i acc e (F.packN s)) :
    Is vs i acc (F.result e) (F.finish.val s 0) := by
  refine S.exp_eval (Below.small hs (by omega)) ?_ ?_ (by simp) _ h.finish
  · intro j hj
    have hw : F.widths.getD j .w8 ∈ F.widths := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    exact Nat.lt_of_lt_of_le (hs.lt j) (h.mW _ hw)
  · intro j hj; exact unpack_eval h hs he (by rw [← h.widths]; exact hj)

end Fold
end
end ThreadRules
