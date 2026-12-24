import LeanNative.Rewrite.Packed
/-!
# Products of matrices stored row by row

  `for i < p, for j < r: push (z + a[i*q+0]*b[0*r+j] + a[i*q+1]*b[1*r+j] + ...)`

reads `b` with a stride and computes one entry at a time. `product` computes blocks of 4 rows and 16 columns: one pass over
`k` then reads each row of the block of `b` once, and every read serves four entries. The additions of one entry keep their
order, so nothing is assumed about `+` and `*`.

If an index of the naive form can be out of bounds, the naive form itself runs, with its panics.
-/
namespace LeanNative.Rules.Matmul
open LeanNative.Rules.Packed

/-- Memory with elements of type `α`. A position counts `unit`s: elements of an array, bytes of a packed array. -/
class Src (β α : Type) where
  unit : USize
  unit_ok : unit.toNat = 1 ∨ unit.toNat = 4
  units : β → Nat
  get : (b : β) → (j : USize) → j.toNat + unit.toNat ≤ units b → α
  val : β → Nat → α
  get_val : ∀ b j h m, j.toNat = unit.toNat * m → get b j h = val b m

abbrev U (β α : Type) [Src β α] : Nat := (Src.unit β α).toNat

theorem size_ge : 4294967296 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide

theorem toNat_small {n : Nat} (h : n < 4294967296) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h size_ge)

theorem add_toNat {x y : USize} (h : x.toNat + y.toNat < 4294967296) : (x + y).toNat = x.toNat + y.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h size_ge)

theorem mul_toNat {x y : USize} (h : x.toNat * y.toNat < 4294967296) : (x * y).toNat = x.toNat * y.toNat := by
  rw [USize.toNat_mul]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h size_ge)

/-- Index `i * q + k` of a `p × q` matrix. -/
theorem index_lt {i p q k : Nat} (hi : i < p) (hk : k < q) : i * q + k < p * q := by
  have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this; omega

/-! ## The result under construction -/

theorem down_out {p r i j m : Nat} {o d : USize} (ho : o.toNat = i * r + j) (hd : d.toNat = r) (hi : i + 4 ≤ p) (hj : j < r)
    (hm : m < 4) (hs : p * r < 4294967296) : (o + USize.ofNat m * d).toNat = (i + m) * r + j := by
  have h1 := index_lt (show i + m < p by omega) hj
  have e0 := toNat_small (n := m) (by omega)
  have e : (i + m) * r + j = i * r + j + m * r := by rw [Nat.add_mul]; omega
  have e2 : (USize.ofNat m * d).toNat = m * r := by rw [mul_toNat (by rw [e0, hd]; omega), e0, hd]
  rw [add_toNat (by rw [ho, e2]; omega), ho, e2, e]

abbrev Out (α : Type) (n : Nat) := { x : Array α // x.size = n ∧ n < 4294967296 }

@[inline] def put {α : Type} {n : Nat} (out : Out α n) (o : USize) (t : Nat) (v : α) (h : o.toNat + t < n) : Out α n :=
  ⟨out.1.uset (o + USize.ofNat t) v (by
    have := out.2; have e := toNat_small (n := t) (by omega); rw [add_toNat (by omega), e]; omega),
   by rw [Array.size_uset]; exact out.2⟩

@[inline] def put16 {α : Type} {n : Nat} (out : Out α n) (o : USize) (h : o.toNat + 16 ≤ n)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 va vb vc vd ve vf : α) : Out α n :=
  out
    |> (put · o 0 v0 (by omega))
    |> (put · o 1 v1 (by omega))
    |> (put · o 2 v2 (by omega))
    |> (put · o 3 v3 (by omega))
    |> (put · o 4 v4 (by omega))
    |> (put · o 5 v5 (by omega))
    |> (put · o 6 v6 (by omega))
    |> (put · o 7 v7 (by omega))
    |> (put · o 8 v8 (by omega))
    |> (put · o 9 v9 (by omega))
    |> (put · o 10 va (by omega))
    |> (put · o 11 vb (by omega))
    |> (put · o 12 vc (by omega))
    |> (put · o 13 vd (by omega))
    |> (put · o 14 ve (by omega))
    |> (put · o 15 vf (by omega))

section
variable {β α : Type} [Src β α]

theorem unit_pos : 0 < U β α := by rcases Src.unit_ok (β := β) (α := α) with h | h <;> (show 0 < (Src.unit β α).toNat) <;> omega
theorem unit_le : U β α ≤ 4 := by rcases Src.unit_ok (β := β) (α := α) with h | h <;> (show (Src.unit β α).toNat ≤ 4) <;> omega

variable [Add α] [Mul α]

/-- Entry `(i, j)` after `k` steps. -/
def entry (a b : β) (r q : Nat) (z : α) (i j k : Nat) : α :=
  k.fold (fun k _ acc => acc + Src.val a (i * q + k) * Src.val b (k * r + j)) z

/-- The sizes for which the naive form stays in bounds and all positions are machine numbers. -/
structure Fits (α : Type) [Src β α] (a b : β) (p r q : Nat) : Prop where
  left : U β α * (p * q) ≤ Src.units α a
  right : U β α * (q * r) ≤ Src.units α b
  leftSmall : Src.units α a < 4294967296
  rightSmall : Src.units α b < 4294967296
  outSmall : p * r < 4294967296

/-- The entries `D` of the result are in place. -/
def Done (a b : β) (p r q : Nat) (z : α) (out : Out α (p * r)) (D : Nat → Nat → Prop) : Prop :=
  ∀ i j, i < p → j < r → D i j → out.1[i * r + j]? = some (entry a b r q z i j q)

theorem Done.set {a b : β} {p r q : Nat} {z : α} {out : Out α (p * r)} {D D' : Nat → Nat → Prop}
    (h : Done a b p r q z out D) (i j t : Nat) (o : USize) (v : α) (hj : j + t < r) (ho : o.toNat = i * r + j)
    (hb : o.toNat + t < p * r) (hv : v = entry a b r q z i (j + t) q)
    (hD : ∀ i' j', D' i' j' → D i' j' ∨ (i' = i ∧ j' = j + t)) :
    Done a b p r q z (put out o t v hb) D' := by
  intro i' j' hi' hj' hd
  have hn := out.2
  have e : (o + USize.ofNat t).toNat = i * r + (j + t) := by
    have e := toNat_small (n := t) (by omega)
    rw [add_toNat (by omega), e]; omega
  have hs : (o + USize.ofNat t).toNat < out.1.size := by omega
  have e1 : (put out o t v hb).1 = out.1.set (o + USize.ofNat t).toNat v hs := rfl
  rw [e1, Array.getElem?_set, e]
  by_cases hx : i * r + (j + t) = i' * r + j'
  · have h1 : i = i' := by
      have h2 : (i * r + (j + t)) / r = (i' * r + j') / r := by rw [hx]
      rwa [Nat.mul_comm i, Nat.mul_comm i', Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at h2
    subst h1
    obtain rfl : j' = j + t := by omega
    rw [ite_eq_left hx, hv]
  · rw [ite_eq_right hx]
    rcases hD i' j' hd with h' | ⟨rfl, rfl⟩
    · exact h i' j' hi' hj' h'
    · exact absurd rfl hx

theorem Done.set16 {a b : β} {p r q : Nat} {z : α} {out : Out α (p * r)} {D D' : Nat → Nat → Prop}
    (h : Done a b p r q z out D) (i j : Nat) (o : USize) (v : Nat → α) (hj : j + 16 ≤ r) (ho : o.toNat = i * r + j)
    (hb : o.toNat + 16 ≤ p * r) (hv : ∀ t, t < 16 → v t = entry a b r q z i (j + t) q)
    (hD : ∀ i' j', D' i' j' → D i' j' ∨ (i' = i ∧ j ≤ j' ∧ j' < j + 16)) :
    Done a b p r q z (put16 out o hb (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15)) D' := by
  have step : ∀ (out : Out α (p * r)) t (ht : t < 16),
      Done a b p r q z out (fun i' j' => D i' j' ∨ (i' = i ∧ j ≤ j' ∧ j' < j + t)) →
      Done a b p r q z (put out o t (v t) (by omega)) (fun i' j' => D i' j' ∨ (i' = i ∧ j ≤ j' ∧ j' < j + (t + 1))) := by
    intro out t ht h
    refine h.set i j t o _ (by omega) ho _ (hv t ht) ?_
    intro i' j' h'
    rcases h' with h' | h'
    · exact Or.inl (Or.inl h')
    · by_cases e : j' = j + t
      · exact Or.inr ⟨h'.1, e⟩
      · exact Or.inl (Or.inr (by omega))
  have h0 : Done a b p r q z out (fun i' j' => D i' j' ∨ (i' = i ∧ j ≤ j' ∧ j' < j + 0)) :=
    fun i' j' hi' hj' hd => h i' j' hi' hj' (hd.elim id (by omega))
  have h16 := step _ 15 (by omega) <| step _ 14 (by omega) <| step _ 13 (by omega) <| step _ 12 (by omega) <|
    step _ 11 (by omega) <| step _ 10 (by omega) <| step _ 9 (by omega) <| step _ 8 (by omega) <|
    step _ 7 (by omega) <| step _ 6 (by omega) <| step _ 5 (by omega) <| step _ 4 (by omega) <|
    step _ 3 (by omega) <| step _ 2 (by omega) <| step _ 1 (by omega) <| step _ 0 (by omega) h0
  exact fun i' j' hi' hj' hd => h16 i' j' hi' hj' (hD i' j' hd)

/-! ## The inner loops -/

/-- `x` is the position of `a[i*q+k]` and `y` that of `b[k*r+j]` for some `k`; `e` is the end of the row, `w` and `s` are the
lengths of a row of `a` and `b`. -/
structure At (a b : β) (p r q i j : Nat) (w s e x y : USize) (k : Nat) : Prop where
  fits : Fits α a b p r q
  row : i < p
  le : k ≤ q
  hx : x.toNat = U β α * (i * q + k)
  hy : k < q → y.toNat = U β α * (k * r + j)
  he : e.toNat = U β α * (i * q + q)
  hw : w.toNat = U β α * q
  hs : 0 < q → s.toNat = U β α * r

abbrev Pos (α : Type) [Src β α] (a b : β) (p r q i j : Nat) (w s e x y : USize) : Prop :=
  ∃ k, At (α := α) a b p r q i j w s e x y k

omit [Add α] [Mul α] in
theorem At.lt {a b : β} {p r q i j k : Nat} {w s e x y : USize} (h : At (α := α) a b p r q i j w s e x y k) (hx : x < e) : k < q := by
  have h1 := USize.lt_iff_toNat_lt.mp hx
  rw [h.hx, h.he] at h1
  have := Nat.lt_of_mul_lt_mul_left h1
  omega

omit [Add α] [Mul α] in
/-- Position of the element `m`, if there is one. -/
theorem fit {n m c : Nat} (h : U β α * n ≤ c) (hm : m < n) : U β α * m + U β α ≤ c :=
  Nat.le_trans (Nat.mul_le_mul_left (U β α) (Nat.succ_le_of_lt hm)) h

omit [Add α] [Mul α] in
theorem At.next {a b : β} {p r q i j k : Nat} {w s e x y : USize} (h : At (α := α) a b p r q i j w s e x y k) (hx : x < e) (hj : j < r) :
    At (α := α) a b p r q i j w s e (x + Src.unit β α) (y + s) (k + 1) := by
  have hk := h.lt hx
  have h1 := fit h.fits.left (index_lt h.row hk)
  have h2 := h.fits.leftSmall
  refine { h with le := hk, hx := ?_, hy := ?_ }
  · rw [add_toNat (by rw [h.hx]; show _ + U β α < _; omega), h.hx, ← Nat.add_assoc, Nat.mul_succ]
  · intro hk'
    have h3 := fit h.fits.right (index_lt hk' hj)
    have h4 := h.fits.rightSmall
    have e : U β α * ((k + 1) * r + j) = U β α * (k * r + j) + U β α * r := by rw [← Nat.mul_add, Nat.succ_mul]; congr 1; omega
    rw [add_toNat (by rw [h.hy hk, h.hs (by omega)]; omega), h.hy hk, h.hs (by omega), e]

/-- Element `t` places after position `x`. -/
@[inline] def at' (a : β) (x : USize) (t : Nat) (h : x.toNat + U β α * t + U β α ≤ Src.units α a ∧ Src.units α a < 4294967296 ∧ t < 16) : α :=
  Src.get a (x + Src.unit β α * USize.ofNat t) (by
    have e := toNat_small (n := t) (by omega)
    have h1 : (Src.unit β α * USize.ofNat t).toNat = U β α * t := by rw [mul_toNat (by rw [e]; show U β α * t < _; omega), e]
    rw [add_toNat (by omega), h1]; exact h.1)

omit [Add α] [Mul α] in
theorem at'_val (a : β) (x : USize) (t m : Nat) (h) (hx : x.toNat = U β α * m) : at' (α := α) a x t h = Src.val a (m + t) := by
  apply Src.get_val
  have e := toNat_small (n := t) (by omega)
  have h1 : (Src.unit β α * USize.ofNat t).toNat = U β α * t := by rw [mul_toNat (by rw [e]; show U β α * t < _; omega), e]
  rw [add_toNat (by omega), h1, hx, Nat.mul_add]

omit [Add α] [Mul α] in
theorem Pos.colOk {a b : β} {p r q i j : Nat} {w s e x y : USize} (h : Pos α a b p r q i j w s e x y) (hx : x < e) (t : Nat)
    (ht : j + t < r ∧ t < 16) : y.toNat + U β α * t + U β α ≤ Src.units α b ∧ Src.units α b < 4294967296 ∧ t < 16 := by
  obtain ⟨k, h⟩ := h
  have h3 := fit h.fits.right (index_lt (h.lt hx) ht.1)
  rw [h.hy (h.lt hx), ← Nat.mul_add, Nat.add_assoc]
  exact ⟨h3, h.fits.rightSmall, ht.2⟩

omit [Add α] [Mul α] in
/-- The position `m` rows further down. -/
theorem At.down {a b : β} {p r q i j k : Nat} {w s e x y : USize} (h : At (α := α) a b p r q i j w s e x y k) (hx : x < e) (m : Nat)
    (hm : i + m < p ∧ m < 16) : (x + USize.ofNat m * w).toNat = U β α * ((i + m) * q + k) := by
  have h1 := fit h.fits.left (index_lt hm.1 (h.lt hx))
  have h2 := h.fits.leftSmall
  have e0 := toNat_small (n := m) (by omega)
  have e : U β α * ((i + m) * q + k) = U β α * (i * q + k) + m * (U β α * q) := by
    rw [Nat.mul_left_comm m, ← Nat.mul_add, Nat.add_mul]; congr 1; omega
  have e2 : (USize.ofNat m * w).toNat = m * (U β α * q) := by rw [mul_toNat (by rw [e0, h.hw]; omega), e0, h.hw]
  rw [add_toNat (by rw [h.hx, e2]; omega), h.hx, e2, e]

omit [Add α] [Mul α] in
theorem Pos.rowOk {a b : β} {p r q i j : Nat} {w s e x y : USize} (h : Pos α a b p r q i j w s e x y) (hx : x < e) (m : Nat)
    (hm : i + m < p ∧ m < 16) :
    (x + USize.ofNat m * w).toNat + U β α * 0 + U β α ≤ Src.units α a ∧ Src.units α a < 4294967296 ∧ 0 < 16 := by
  obtain ⟨k, h⟩ := h
  rw [h.down hx m hm]
  exact ⟨fit h.fits.left (index_lt hm.1 (h.lt hx)), h.fits.leftSmall, by omega⟩

omit [Add α] [Mul α] in
theorem Pos.next {a b : β} {p r q i j : Nat} {w s e x y : USize} (h : Pos α a b p r q i j w s e x y) (hx : x < e) (hj : j < r) :
    Pos α a b p r q i j w s e (x + Src.unit β α) (y + s) := by
  obtain ⟨k, h⟩ := h
  exact ⟨k + 1, h.next hx hj⟩

omit [Add α] [Mul α] in
theorem Pos.decreasing {a b : β} {p r q i j : Nat} {w s e x y : USize} (h : Pos α a b p r q i j w s e x y) (hx : x < e) (hj : j < r) :
    e.toNat - (x + Src.unit β α).toNat < e.toNat - x.toNat := by
  obtain ⟨k, h⟩ := h
  have h1 := (h.next hx hj).hx
  have h2 := USize.lt_iff_toNat_lt.mp hx
  have h3 := unit_pos (β := β) (α := α)
  have h4 := h.hx
  rw [← Nat.add_assoc, Nat.mul_succ] at h1
  omega

/-- One entry. -/
@[specialize] def cell (a b : β) {p r q i j : Nat} (w s e x y : USize) (h : Pos α a b p r q i j w s e x y) (hj : j < r) (c : α) : α :=
  if hk : x < e then
    cell a b w s e (x + Src.unit β α) (y + s) (h.next hk hj) hj
      (c + at' a (x + USize.ofNat 0 * w) 0 (h.rowOk hk 0 (by have ⟨_, h⟩ := h; exact ⟨h.row, by omega⟩)) * at' b y 0 (h.colOk hk 0 ⟨hj, by omega⟩))
  else c
termination_by e.toNat - x.toNat
decreasing_by exact h.decreasing hk hj

theorem entry_succ (a b : β) (r q : Nat) (z : α) (i j k : Nat) :
    entry a b r q z i j (k + 1) = entry a b r q z i j k + Src.val a (i * q + k) * Src.val b (k * r + j) := by
  unfold entry; rw [Nat.fold_succ]

theorem cell_eq (a b : β) {p r q i j : Nat} (z : α) (w s e x y : USize) (h : Pos α a b p r q i j w s e x y) (hj : j < r) (c : α) (k : Nat)
    (hk : At (α := α) a b p r q i j w s e x y k) (hc : c = entry a b r q z i j k) :
    cell a b w s e x y h hj c = entry a b r q z i j q := by
  fun_induction cell a b w s e x y h hj c generalizing k with
  | case1 x y h c hx ih =>
    refine ih (k + 1) (hk.next hx hj) ?_
    rw [entry_succ, hc, at'_val a _ 0 _ _ (hk.down hx 0 ⟨hk.row, by omega⟩), at'_val b y 0 _ _ (hk.hy (hk.lt hx))]
    rfl
  | case2 x y h c hx =>
    have : k = q := by
      have h1 := hk.hx; have h2 := hk.he
      have h3 := fun h => hx (USize.lt_iff_toNat_lt.mpr h)
      rw [h1, h2] at h3
      have h4 := hk.le
      by_cases e : k = q
      · exact e
      · exact absurd (Nat.mul_lt_mul_of_pos_left (show i * q + k < i * q + q by omega) unit_pos) h3
    rw [hc, this]

set_option maxRecDepth 8000 in
/-- Entries `(i, j)` to `(i + 3, j + 15)`, `z` in all accumulators at the start. The test before the read in the third row
is always true. It keeps clang from collecting the four reads into a gather instruction, which costs more than the rest of
the loop. -/
@[specialize] def block (a b : β) {p r q i j : Nat} [Nonempty (Out α (p * r))] (w s e x y : USize) (h : Pos α a b p r q i j w s e x y) (hi : i + 4 ≤ p) (hj : j + 16 ≤ r)
    (o d : USize) (ho : o.toNat = i * r + j) (hd : d.toNat = r)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aa ab ac ad ae af : α)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf : α)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ca cb cc cd ce cf : α)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 da db dc dd de df : α)
    (out : Out α (p * r)) : Out α (p * r) :=
  if hk : x < e then
    let x0 := at' a (x + USize.ofNat 0 * w) 0 (h.rowOk hk 0 (by omega))
    let x1 := at' a (x + USize.ofNat 1 * w) 0 (h.rowOk hk 1 (by omega))
    let x2 := if x + USize.ofNat 2 * w < e + USize.ofNat 3 * w then at' a (x + USize.ofNat 2 * w) 0 (h.rowOk hk 2 (by omega)) else a0
    let x3 := at' a (x + USize.ofNat 3 * w) 0 (h.rowOk hk 3 (by omega))
    let y0 := at' b y 0 (h.colOk hk 0 (by omega)); let y1 := at' b y 1 (h.colOk hk 1 (by omega))
    let y2 := at' b y 2 (h.colOk hk 2 (by omega)); let y3 := at' b y 3 (h.colOk hk 3 (by omega))
    let y4 := at' b y 4 (h.colOk hk 4 (by omega)); let y5 := at' b y 5 (h.colOk hk 5 (by omega))
    let y6 := at' b y 6 (h.colOk hk 6 (by omega)); let y7 := at' b y 7 (h.colOk hk 7 (by omega))
    let y8 := at' b y 8 (h.colOk hk 8 (by omega)); let y9 := at' b y 9 (h.colOk hk 9 (by omega))
    let ya := at' b y 10 (h.colOk hk 10 (by omega)); let yb := at' b y 11 (h.colOk hk 11 (by omega))
    let yc := at' b y 12 (h.colOk hk 12 (by omega)); let yd := at' b y 13 (h.colOk hk 13 (by omega))
    let ye := at' b y 14 (h.colOk hk 14 (by omega)); let yf := at' b y 15 (h.colOk hk 15 (by omega))
    block a b w s e (x + Src.unit β α) (y + s) (h.next hk (by omega)) hi hj o d ho hd
        (a0 + x0 * y0) (a1 + x0 * y1) (a2 + x0 * y2) (a3 + x0 * y3) (a4 + x0 * y4) (a5 + x0 * y5) (a6 + x0 * y6) (a7 + x0 * y7)
        (a8 + x0 * y8) (a9 + x0 * y9) (aa + x0 * ya) (ab + x0 * yb) (ac + x0 * yc) (ad + x0 * yd) (ae + x0 * ye) (af + x0 * yf)
        (b0 + x1 * y0) (b1 + x1 * y1) (b2 + x1 * y2) (b3 + x1 * y3) (b4 + x1 * y4) (b5 + x1 * y5) (b6 + x1 * y6) (b7 + x1 * y7)
        (b8 + x1 * y8) (b9 + x1 * y9) (ba + x1 * ya) (bb + x1 * yb) (bc + x1 * yc) (bd + x1 * yd) (be + x1 * ye) (bf + x1 * yf)
        (c0 + x2 * y0) (c1 + x2 * y1) (c2 + x2 * y2) (c3 + x2 * y3) (c4 + x2 * y4) (c5 + x2 * y5) (c6 + x2 * y6) (c7 + x2 * y7)
        (c8 + x2 * y8) (c9 + x2 * y9) (ca + x2 * ya) (cb + x2 * yb) (cc + x2 * yc) (cd + x2 * yd) (ce + x2 * ye) (cf + x2 * yf)
        (d0 + x3 * y0) (d1 + x3 * y1) (d2 + x3 * y2) (d3 + x3 * y3) (d4 + x3 * y4) (d5 + x3 * y5) (d6 + x3 * y6) (d7 + x3 * y7)
        (d8 + x3 * y8) (d9 + x3 * y9) (da + x3 * ya) (db + x3 * yb) (dc + x3 * yc) (dd + x3 * yd) (de + x3 * ye) (df + x3 * yf)
        out
  else
    have hb (m : Nat) (hm : m < 4) : (o + USize.ofNat m * d).toNat + 16 ≤ p * r := by
      rw [down_out ho hd (by omega) (by omega) hm out.2.2]
      have := Nat.mul_le_mul_right r (show i + m + 1 ≤ p by omega)
      rw [Nat.succ_mul] at this; omega
    put16 (put16 (put16 (put16 out
      (o + USize.ofNat 0 * d) (hb 0 (by omega)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aa ab ac ad ae af)
      (o + USize.ofNat 1 * d) (hb 1 (by omega)) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf)
      (o + USize.ofNat 2 * d) (hb 2 (by omega)) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ca cb cc cd ce cf)
      (o + USize.ofNat 3 * d) (hb 3 (by omega)) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 da db dc dd de df
partial_fixpoint

omit [Add α] [Mul α] in
theorem At.last {a b : β} {p r q i j : Nat} {w s e x y : USize} (h : At (α := α) a b p r q i j w s e x y q) : ¬ x < e := by
  intro hx; have := h.lt hx; omega

omit [Add α] [Mul α] in
theorem At.first {a b : β} {p r q i j k : Nat} {w s e x y : USize} (h : At (α := α) a b p r q i j w s e x y k) (hk : k < q) : x < e := by
  rw [USize.lt_iff_toNat_lt, h.hx, h.he]
  exact Nat.mul_lt_mul_of_pos_left (by omega) unit_pos

set_option maxRecDepth 8000 in
theorem block_done (a b : β) {p r q i j : Nat} [Nonempty (Out α (p * r))] (z : α) (w s e : USize) (hi : i + 4 ≤ p) (hj : j + 16 ≤ r)
    (o d : USize) (ho : o.toNat = i * r + j) (hd : d.toNat = r) (out : Out α (p * r)) {D D' : Nat → Nat → Prop}
    (hout : Done a b p r q z out D) (hD : ∀ i' j', D' i' j' → D i' j' ∨ (i ≤ i' ∧ i' < i + 4 ∧ j ≤ j' ∧ j' < j + 16)) :
    ∀ (n k : Nat) (x y : USize) (h : Pos α a b p r q i j w s e x y) (c : Nat → Nat → α), k + n = q →
      At (α := α) a b p r q i j w s e x y k → (∀ m t, m < 4 → t < 16 → c m t = entry a b r q z (i + m) (j + t) k) →
      Done a b p r q z (block a b w s e x y h hi hj o d ho hd
      (c 0 0) (c 0 1) (c 0 2) (c 0 3) (c 0 4) (c 0 5) (c 0 6) (c 0 7) (c 0 8) (c 0 9) (c 0 10) (c 0 11) (c 0 12) (c 0 13) (c 0 14) (c 0 15)
      (c 1 0) (c 1 1) (c 1 2) (c 1 3) (c 1 4) (c 1 5) (c 1 6) (c 1 7) (c 1 8) (c 1 9) (c 1 10) (c 1 11) (c 1 12) (c 1 13) (c 1 14) (c 1 15)
      (c 2 0) (c 2 1) (c 2 2) (c 2 3) (c 2 4) (c 2 5) (c 2 6) (c 2 7) (c 2 8) (c 2 9) (c 2 10) (c 2 11) (c 2 12) (c 2 13) (c 2 14) (c 2 15)
      (c 3 0) (c 3 1) (c 3 2) (c 3 3) (c 3 4) (c 3 5) (c 3 6) (c 3 7) (c 3 8) (c 3 9) (c 3 10) (c 3 11) (c 3 12) (c 3 13) (c 3 14) (c 3 15) out) D' := by
  intro n
  induction n with
  | zero =>
    intro k x y h c hn hk hc
    obtain rfl : k = q := by omega
    rw [block, dite_eq_right hk.last]
    have step : ∀ (out : Out α (p * r)) m (hm : m < 4) (hb),
        Done a b p r k z out (fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + m ∧ j ≤ j' ∧ j' < j + 16)) →
        Done a b p r k z (put16 out (o + USize.ofNat m * d) hb (c m 0) (c m 1) (c m 2) (c m 3) (c m 4) (c m 5) (c m 6) (c m 7) (c m 8) (c m 9) (c m 10) (c m 11) (c m 12) (c m 13) (c m 14) (c m 15))
          (fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + (m + 1) ∧ j ≤ j' ∧ j' < j + 16)) := by
      intro out m hm hb h
      refine h.set16 (i + m) j _ (c m) hj (down_out ho hd hi (by omega) hm out.2.2) hb (fun t ht => hc m t hm ht) ?_
      intro i' j' h'
      rcases h' with h' | h'
      · exact Or.inl (Or.inl h')
      · by_cases e : i' = i + m
        · exact Or.inr ⟨e, h'.2.2⟩
        · exact Or.inl (Or.inr (by omega))
    have h0 : Done a b p r k z out (fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + 0 ∧ j ≤ j' ∧ j' < j + 16)) :=
      fun i' j' hi' hj' hd => hout i' j' hi' hj' (hd.elim id (by omega))
    have h4 := fun h0' h1 h2 h3 => step _ 3 (by omega) h3 <| step _ 2 (by omega) h2 <| step _ 1 (by omega) h1 <| step _ 0 (by omega) h0' h0
    exact fun i' j' hi' hj' hd => h4 _ _ _ _ i' j' hi' hj' (hD i' j' hd)
  | succ n ih =>
    intro k x y h c hn hk hc
    have hx := hk.first (by omega)
    have hyy := hk.hy (by omega)
    have h2 : x + USize.ofNat 2 * w < e + USize.ofNat 3 * w := by
      have h1 := fit hk.fits.left (index_lt (show i + 3 < p by omega) (show q - 1 < q by omega))
      have h3 := hk.fits.leftSmall
      have e3 : (USize.ofNat 3 * w).toNat = 3 * (U β α * q) := by
        have hw := Nat.le_trans (Nat.mul_le_mul_left (U β α) (Nat.mul_le_mul_right q (show 3 ≤ p by omega))) hk.fits.left
        rw [Nat.mul_left_comm] at hw
        rw [mul_toNat (by rw [toNat_small (by omega), hk.hw]; omega), toNat_small (by omega), hk.hw]
      have e4 : U β α * ((i + 3) * q + (q - 1)) + U β α = U β α * (i * q + q) + 3 * (U β α * q) := by
        rw [← Nat.mul_succ, Nat.mul_left_comm 3, ← Nat.mul_add, Nat.add_mul]; congr 1; omega
      rw [USize.lt_iff_toNat_lt, hk.down hx 2 (by omega), add_toNat (by rw [hk.he, e3]; omega), hk.he, e3, ← e4, ← Nat.mul_succ]
      refine Nat.mul_lt_mul_of_pos_left ?_ unit_pos
      rw [Nat.add_mul, Nat.add_mul]; omega
    rw [block, dite_eq_left hx]
    dsimp only
    rw [ite_eq_left h2]
    rw [at'_val a _ 0 _ _ (hk.down hx 0 (by omega)), at'_val a _ 0 _ _ (hk.down hx 1 (by omega)), at'_val a _ 0 _ _ (hk.down hx 2 (by omega)), at'_val a _ 0 _ _ (hk.down hx 3 (by omega)),
      at'_val b y 0 _ _ hyy, at'_val b y 1 _ _ hyy, at'_val b y 2 _ _ hyy, at'_val b y 3 _ _ hyy,
      at'_val b y 4 _ _ hyy, at'_val b y 5 _ _ hyy, at'_val b y 6 _ _ hyy, at'_val b y 7 _ _ hyy,
      at'_val b y 8 _ _ hyy, at'_val b y 9 _ _ hyy, at'_val b y 10 _ _ hyy, at'_val b y 11 _ _ hyy,
      at'_val b y 12 _ _ hyy, at'_val b y 13 _ _ hyy, at'_val b y 14 _ _ hyy, at'_val b y 15 _ _ hyy]
    refine ih (k + 1) _ _ _ (fun m t => c m t + Src.val a ((i + m) * q + k + 0) * Src.val b (k * r + j + t)) (by omega)
      (hk.next hx (by omega)) ?_
    intro m t hm ht
    show c m t + _ = _
    rw [entry_succ, hc m t hm ht, Nat.add_assoc (k * r)]
    rfl

/-! ## The outer loops -/

omit [Add α] [Mul α] in
theorem scaled {n c : Nat} (h : U β α * n ≤ c) (hc : c < 4294967296) : (Src.unit β α * USize.ofNat n).toNat = U β α * n := by
  have h1 : n ≤ U β α * n := Nat.le_mul_of_pos_left n unit_pos
  have e := toNat_small (n := n) (by omega)
  rw [mul_toNat (by rw [e]; show U β α * n < _; omega), e]

omit [Add α] [Mul α] in
theorem start {a b : β} {p r q i j : Nat} (f : Fits α a b p r q) (hi : i < p) (hj : j < r) :
    At (α := α) a b p r q i j (Src.unit β α * USize.ofNat q) (Src.unit β α * USize.ofNat r)
      (Src.unit β α * USize.ofNat (i * q + q)) (Src.unit β α * USize.ofNat (i * q)) (Src.unit β α * USize.ofNat j) 0 := by
  have h1 : i * q + q ≤ p * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hi
  have l {n : Nat} (h : n ≤ p * q) := scaled (Nat.le_trans (Nat.mul_le_mul_left (U β α) h) f.left) f.leftSmall
  have m {n : Nat} (h : n ≤ q * r) := scaled (Nat.le_trans (Nat.mul_le_mul_left (U β α) h) f.right) f.rightSmall
  have hr : 0 < q → r ≤ q * r := Nat.le_mul_of_pos_left r
  exact {
    fits := f, row := hi, le := Nat.zero_le q, hx := l (by omega), he := l h1, hw := l (by omega)
    hy := fun hq => by rw [m (by have := hr hq; omega), Nat.zero_mul, Nat.zero_add]
    hs := fun hq => m (hr hq) }

theorem out_lt {p r i j : Nat} (hs : p * r < 4294967296) (hi : i < p) (hj : j < r) :
    (USize.ofNat (i * r + j)).toNat = i * r + j := toNat_small (Nat.lt_trans (index_lt hi hj) hs)

/-- Row `i` from column `j`, one entry at a time. -/
@[specialize] def cells (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (i : Nat) (hi : i < p) (j : Nat)
    (out : Out α (p * r)) : Out α (p * r) :=
  if hj : j < r then
    cells a b z f i hi (j + 1) (put out (USize.ofNat (i * r + j)) 0
      (cell a b _ _ _ _ _ ⟨0, start f hi hj⟩ hj z) (by rw [out_lt f.outSmall hi hj]; exact index_lt hi hj))
  else out
termination_by r - j

/-- Rows `i` to `i + 3` from column `j`. -/
@[specialize] def blocks (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (i : Nat) (hi : i + 4 ≤ p) (j : Nat)
    (out : Out α (p * r)) : Out α (p * r) :=
  if hj : j + 16 ≤ r then
    have : Nonempty (Out α (p * r)) := ⟨out⟩
    blocks a b z f i hi (j + 16) (block a b _ _ _ _ _ ⟨0, start f (by omega) (by omega)⟩ hi hj
        (USize.ofNat (i * r + j)) (USize.ofNat r) (out_lt f.outSmall (by omega) (by omega))
        (toNat_small (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left r (by omega)) f.outSmall))
        z z z z z z z z z z z z z z z z
        z z z z z z z z z z z z z z z z
        z z z z z z z z z z z z z z z z
        z z z z z z z z z z z z z z z z out)
  else
    cells a b z f (i + 3) (by omega) j <| cells a b z f (i + 2) (by omega) j <|
      cells a b z f (i + 1) (by omega) j <| cells a b z f i (by omega) j out
termination_by r - j

@[specialize] def rows (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (i : Nat) (out : Out α (p * r)) : Out α (p * r) :=
  if hi : i + 4 ≤ p then rows a b z f (i + 4) (blocks a b z f i hi 0 out)
  else if hi : i < p then rows a b z f (i + 1) (cells a b z f i hi 0 out)
  else out
termination_by p - i

theorem cells_done (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (i : Nat) (hi : i < p) (j : Nat)
    (out : Out α (p * r)) {D D' : Nat → Nat → Prop} (hout : Done a b p r q z out D)
    (hD : ∀ i' j', D' i' j' → D i' j' ∨ (i' = i ∧ j ≤ j')) : Done a b p r q z (cells a b z f i hi j out) D' := by
  fun_induction cells a b z f i hi j out generalizing D with
  | case1 j out hj ih =>
    refine ih (D := fun i' j' => D i' j' ∨ (i' = i ∧ j' = j)) ?_ ?_
    · refine hout.set i j 0 _ _ hj (out_lt f.outSmall hi hj) _ ?_ (fun _ _ h => h)
      exact cell_eq a b z _ _ _ _ _ _ hj z 0 (start f hi hj) rfl
    · intro i' j' h
      rcases hD i' j' h with h | h
      · exact Or.inl (Or.inl h)
      · by_cases e : j' = j
        · exact Or.inl (Or.inr ⟨h.1, e⟩)
        · exact Or.inr (by omega)
  | case2 j out hj =>
    intro i' j' hi' hj' h
    exact hout i' j' hi' hj' ((hD i' j' h).elim id (by omega))

theorem blocks_done (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (i : Nat) (hi : i + 4 ≤ p) (j : Nat)
    (out : Out α (p * r)) {D D' : Nat → Nat → Prop} (hout : Done a b p r q z out D)
    (hD : ∀ i' j', D' i' j' → D i' j' ∨ (i ≤ i' ∧ i' < i + 4 ∧ j ≤ j')) : Done a b p r q z (blocks a b z f i hi j out) D' := by
  fun_induction blocks a b z f i hi j out generalizing D with
  | case1 j out hj ne ih =>
    refine ih (D := fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + 4 ∧ j ≤ j' ∧ j' < j + 16)) ?_ ?_
    · exact block_done a b z _ _ _ hi hj _ _ _ _ out hout (fun _ _ h => h) q 0 _ _ _ (fun _ _ => z) (Nat.zero_add q)
        (start f (by omega) (by omega)) (fun _ _ _ _ => rfl)
    · intro i' j' h
      rcases hD i' j' h with h | h
      · exact Or.inl (Or.inl h)
      · by_cases e : j' < j + 16
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr (by omega)
  | case2 j out hj =>
    refine cells_done a b z f (i + 3) _ j _ (D := fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + 3 ∧ j ≤ j')) ?_ ?_
    · refine cells_done a b z f (i + 2) _ j _ (D := fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + 2 ∧ j ≤ j')) ?_ ?_
      · refine cells_done a b z f (i + 1) _ j _ (D := fun i' j' => D i' j' ∨ (i ≤ i' ∧ i' < i + 1 ∧ j ≤ j')) ?_ ?_
        · refine cells_done a b z f i _ j _ hout ?_
          intro i' j' h
          exact h.elim Or.inl fun h => Or.inr (by omega)
        all_goals intro i' j' h; rcases h with h | h
        · exact Or.inl (Or.inl h)
        · by_cases e : i' = i + 1
          · exact Or.inr ⟨e, h.2.2⟩
          · exact Or.inl (Or.inr (by omega))
      all_goals intro i' j' h; rcases h with h | h
      · exact Or.inl (Or.inl h)
      · by_cases e : i' = i + 2
        · exact Or.inr ⟨e, h.2.2⟩
        · exact Or.inl (Or.inr (by omega))
    · intro i' j' h
      rcases hD i' j' h with h | h
      · exact Or.inl (Or.inl h)
      · by_cases e : i' = i + 3
        · exact Or.inr ⟨e, h.2.2⟩
        · exact Or.inl (Or.inr (by omega))

theorem rows_done (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (i : Nat) (out : Out α (p * r))
    (hout : Done a b p r q z out (fun i' _ => i' < i)) : Done a b p r q z (rows a b z f i out) (fun _ _ => True) := by
  fun_induction rows a b z f i out with
  | case1 i out hi ih => exact ih (blocks_done a b z f i hi 0 out hout (fun i' j' h => by omega))
  | case2 i out _ hi ih => exact ih (cells_done a b z f i hi 0 out hout (fun i' j' h => by omega))
  | case3 i out _ hi => exact fun i' j' hi' hj' _ => hout i' j' hi' hj' (by omega)

@[inline] def fast (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) : Array α :=
  (rows a b z f 0 ⟨Array.replicate (p * r) z, Array.size_replicate, f.outSmall⟩).1

omit [Src β α] [Add α] [Mul α] in
theorem fold_push {p r : Nat} (g : Nat → Nat → α) (c : Nat) :
    let x := p.fold (fun i _ out => r.fold (fun j _ out => out.push (g i j)) out) (Array.emptyWithCapacity c)
    x.size = p * r ∧ ∀ i j, i < p → j < r → x[i * r + j]? = some (g i j) := by
  induction p with
  | zero => exact ⟨by simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ p ih =>
    rw [Nat.fold_succ]
    generalize p.fold _ (Array.emptyWithCapacity c) = x at ih
    have h : ∀ r', let y := r'.fold (fun j _ out => out.push (g p j)) x
        y.size = p * r + r' ∧ (∀ m, m < p * r → y[m]? = x[m]?) ∧ ∀ j, j < r' → y[p * r + j]? = some (g p j) := by
      intro r'
      induction r' with
      | zero => exact ⟨ih.1, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ r' ih' =>
        rw [Nat.fold_succ]
        obtain ⟨h1, h2, h3⟩ := ih'
        refine ⟨by rw [Array.size_push, h1]; rfl, fun m hm => ?_, fun j hj => ?_⟩
        · rw [Array.getElem?_push, ite_eq_right (by omega), h2 m hm]
        · rw [Array.getElem?_push, h1]
          by_cases e : j = r'
          · rw [ite_eq_left (by omega), e]
          · rw [ite_eq_right (by omega), h3 j (by omega)]
    obtain ⟨h1, h2, h3⟩ := h r
    refine ⟨by rw [h1, Nat.succ_mul], fun i j hi hj => ?_⟩
    by_cases e : i = p
    · rw [e]; exact h3 j hj
    · rw [h2 _ (index_lt (by omega) hj)]; exact ih.2 i j (by omega) hj

theorem fast_eq (a b : β) {p r q : Nat} (z : α) (f : Fits α a b p r q) (c : Nat) :
    p.fold (fun i _ out => r.fold (fun j _ out => out.push (entry a b r q z i j q)) out) (Array.emptyWithCapacity c) = fast a b z f := by
  obtain ⟨h1, h2⟩ := fold_push (p := p) (r := r) (entry a b r q z · · q) c
  have h3 := rows_done a b z f 0 ⟨Array.replicate (p * r) z, Array.size_replicate, f.outSmall⟩ (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))
  have h4 : (fast a b z f).size = p * r := (rows a b z f 0 _).2.1
  apply Array.ext (by rw [h1, h4])
  intro m hm hm'
  rw [h1] at hm
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h] at hm; omega
  have e : m / r * r + m % r = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m r
  have hi : m / r < p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj := Nat.mod_lt m hr
  have := (h2 _ _ hi hj).trans (h3 _ _ hi hj trivial).symm
  rw [e] at this
  change _ = (fast a b z f)[m]? at this
  rwa [Array.getElem?_eq_getElem, Array.getElem?_eq_getElem hm', Option.some.injEq] at this

instance (a b : β) (p r q : Nat) : Decidable (Fits α a b p r q) :=
  decidable_of_iff (U β α * (p * q) ≤ Src.units α a ∧ U β α * (q * r) ≤ Src.units α b ∧ Src.units α a < 4294967296 ∧
    Src.units α b < 4294967296 ∧ p * r < 4294967296)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
end

/-! ## Arrays and packed arrays -/

variable {α : Type} [Inhabited α]

instance srcArray : Src (Array α) α where
  unit := 1
  unit_ok := Or.inl USize.toNat_one
  units a := a.size
  get a j h := a.uget j (by rw [USize.toNat_one] at h; omega)
  val a m := a[m]!
  get_val a j h m e := by
    rw [USize.toNat_one] at h
    rw [USize.toNat_one, Nat.one_mul] at e
    subst e
    exact (getElem!_pos a j.toNat (by omega)).symm

theorem four : (4 : USize).toNat = 4 := toNat_small (n := 4) (by omega)

/-- The word at byte `j`. A function of its own: clang then joins the four loads before it looks at the loop around them. -/
@[noinline] def word (b : ByteArray) (j : USize) (h : j.toNat + 4 ≤ b.size) (hs : b.size < 4294967296) : UInt32 :=
  have e (t : Nat) (ht : t < 4) : (j + USize.ofNat t).toNat < b.size := by
    have e := toNat_small (n := t) (by omega); rw [add_toNat (by omega), e]; omega
  (b.uget (j + USize.ofNat 0) (e 0 (by omega))).toUInt32 ||| ((b.uget (j + USize.ofNat 1) (e 1 (by omega))).toUInt32 <<< 8) |||
    ((b.uget (j + USize.ofNat 2) (e 2 (by omega))).toUInt32 <<< 16) ||| ((b.uget (j + USize.ofNat 3) (e 3 (by omega))).toUInt32 <<< 24)

/-- Word `m`; what is there beyond the end does not matter. -/
def wordAt (b : ByteArray) (m : Nat) : UInt32 := if h : 4 * m + 3 < b.size then rdNat b m h else 0

theorem word_eq (b : ByteArray) (j : USize) (h) (hs) (m : Nat) (e : j.toNat = 4 * m) : word b j h hs = wordAt b m := by
  have g (t : Nat) (ht : t < 4) (h1) (h2 : 4 * m + t < b.size) : b.uget (j + USize.ofNat t) h1 = b[4 * m + t] := by
    have e1 : (j + USize.ofNat t).toNat = 4 * m + t := by
      have e2 := toNat_small (n := t) (by omega); rw [add_toNat (by omega), e2, e]
    show b[(j + USize.ofNat t).toNat] = _
    simp only [e1]
  unfold word wordAt rdNat
  rw [dite_eq_left (by omega)]
  simp only [g 0 (by omega) _ (by omega), g 1 (by omega) _ (by omega), g 2 (by omega) _ (by omega), g 3 (by omega) _ (by omega)]
  rfl

/-- A packed array that is small enough for `word`. -/
abbrev Small := { b : ByteArray // b.size < 4294967296 }

instance srcPacked [Word α] : Src Small α where
  unit := 4
  unit_ok := Or.inr four
  units b := b.1.size
  get b j h := Word.ofWord (word b.1 j (by rw [four] at h; exact h) b.2)
  val b m := Word.ofWord (wordAt b.1 m)
  get_val b j h m e := by rw [word_eq b.1 j _ _ m (by rw [four] at e; exact e)]

/-- The form in the program. -/
@[specialize] def naive [Add α] [Mul α] (p r q c : Nat) (z : α) (a b : Array α) : Array α :=
  p.fold (fun i _ out => r.fold (fun j _ out => out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) z)) out)
    (Array.emptyWithCapacity c)

@[inline] def product [Add α] [Mul α] (p r q c : Nat) (z : α) (a b : Array α) : Array α :=
  if f : Fits α a b p r q then fast a b z f else naive p r q c z a b

theorem rule [Add α] [Mul α] {p r q c : Nat} {z : α} {a b : Array α} :
    p.fold (fun i _ out => r.fold (fun j _ out => out.push (q.fold (fun k _ acc => acc + a[i * q + k]! * b[k * r + j]!) z)) out)
      (Array.emptyWithCapacity c) = product p r q c z a b := by
  unfold product
  split
  · rename_i f; exact fast_eq a b z f c
  · rfl

/-- `product` on packed arrays. The naive form needs its arrays, which are then rebuilt: only for sizes that make it panic
and for more than 2^30 elements. -/
@[inline] def productPacked [Word α] [Add α] [Mul α] (p r q c : Nat) (z : α) (a b : ByteArray) : Array α :=
  if h : a.size < 4294967296 ∧ b.size < 4294967296 then
    if f : Fits α (⟨a, h.1⟩ : Small) (⟨b, h.2⟩ : Small) p r q then fast (⟨a, h.1⟩ : Small) (⟨b, h.2⟩ : Small) z f
    else naive p r q c z ((unpack a).map Word.ofWord) ((unpack b).map Word.ofWord)
  else naive p r q c z ((unpack a).map Word.ofWord) ((unpack b).map Word.ofWord)

omit [Inhabited α] in
theorem unpack_of [Word α] (a : Array α) : (unpack (pack a)).map Word.ofWord = a := by
  rw [unpack_pack, Array.map_map]
  have : (Word.ofWord ∘ Word.toWord : α → α) = id := funext Word.of_to
  rw [this, Array.map_id]

theorem val_pack [Word α] (a : Array α) (h) (m : Nat) (hm : m < a.size) :
    Src.val (⟨pack a, h⟩ : Small) m = a[m]! := by
  have hs := pack_size a
  show Word.ofWord (wordAt (pack a) m) = _
  unfold wordAt
  rw [dite_eq_left (by omega), rdNat_pack a m _ hm, Word.of_to, getElem!_pos a m hm]

omit [Inhabited α] in
theorem entry_congr {β γ : Type} [Src β α] [Src γ α] [Add α] [Mul α] {a b : β} {a' b' : γ} {r q : Nat} (z : α) (i j k : Nat)
    (h : ∀ n, n < k → Src.val a (i * q + n) = (Src.val a' (i * q + n) : α) ∧ Src.val b (n * r + j) = (Src.val b' (n * r + j) : α)) :
    entry a b r q z i j k = entry a' b' r q z i j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [entry_succ, entry_succ, ih fun n hn => h n (by omega), (h k (by omega)).1, (h k (by omega)).2]

omit [Inhabited α] in
theorem done_unique [Add α] [Mul α] {β γ : Type} [Src β α] [Src γ α] {a b : β} {a' b' : γ} {p r q : Nat} (z : α)
    (f : Fits α a b p r q) (f' : Fits α a' b' p r q)
    (h : ∀ i j, i < p → j < r → entry a b r q z i j q = entry a' b' r q z i j q) : fast a b z f = fast a' b' z f' := by
  rw [← fast_eq a b z f 0, ← fast_eq a' b' z f' 0]
  have h1 := fold_push (p := p) (r := r) (entry a b r q z · · q) 0
  have h2 := fold_push (p := p) (r := r) (entry a' b' r q z · · q) 0
  dsimp only at h1 h2
  revert h1 h2
  generalize Nat.fold p _ _ = x
  generalize Nat.fold p _ _ = y
  intro h1 h2
  apply Array.ext (by rw [h1.1, h2.1])
  intro m hm hm'
  rw [h1.1] at hm
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h] at hm; omega
  have e : m / r * r + m % r = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m r
  have hi : m / r < p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj := Nat.mod_lt m hr
  have := (h1.2 _ _ hi hj).trans ((congrArg some (h _ _ hi hj)).trans (h2.2 _ _ hi hj).symm)
  rw [e] at this
  rwa [Array.getElem?_eq_getElem, Array.getElem?_eq_getElem hm', Option.some.injEq] at this

theorem rule_pack [Word α] [Add α] [Mul α] {p r q c : Nat} {z : α} {a b : Array α} :
    product p r q c z a b = productPacked p r q c z (pack a) (pack b) := by
  have n1 : naive p r q c z ((unpack (pack a)).map Word.ofWord) ((unpack (pack b)).map Word.ofWord) = product p r q c z a b := by
    rw [unpack_of, unpack_of]; exact rule
  have ha := pack_size a
  have hb := pack_size b
  unfold productPacked
  split
  · split
    · rename_i h f
      have f1 : 4 * (p * q) ≤ (pack a).size := by have := f.left; rwa [show U Small α = 4 from four] at this
      have f2 : 4 * (q * r) ≤ (pack b).size := by have := f.right; rwa [show U Small α = 4 from four] at this
      have u1 : U (Array α) α = 1 := USize.toNat_one
      have f' : Fits α a b p r q := {
        left := by rw [u1]; show _ ≤ a.size; omega
        right := by rw [u1]; show _ ≤ b.size; omega
        leftSmall := by show a.size < _; omega
        rightSmall := by show b.size < _; omega
        outSmall := f.outSmall }
      unfold product
      rw [dite_eq_left f']
      refine done_unique z f' f fun i j hi hj => entry_congr z i j q fun n hn => ?_
      have i1 := index_lt hi hn
      have i2 := index_lt hn hj
      exact ⟨(val_pack a h.1 _ (by omega)).symm, (val_pack b h.2 _ (by omega)).symm⟩
    · exact n1.symm
  · exact n1.symm

end LeanNative.Rules.Matmul
