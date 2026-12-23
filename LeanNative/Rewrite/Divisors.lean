/-! # Divisors in pairs, odd part only, candidates sieved by modular inverses -/
namespace LeanNative.Rules.Divisors

universe u w
variable {β : Type u}

/-! ## General naive form -/

@[inline] def overDivisors (op : β → UInt64 → β) (b0 : β) (n : UInt64) : β :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then op acc d else acc) b0

/-! ## General fast form -/

/-- `m * d⁻¹` modulo `2^32`, for odd `d`; it is the quotient when `d` divides `m` and the quotient is small. -/
@[inline] def quot32 (m d : UInt32) : UInt32 :=
  let e := 1 - d * d
  let e2 := e * e
  let e4 := e2 * e2
  let e8 := e4 * e4
  m * (d * (1 + e) * ((1 + e2) * ((1 + e4) * (1 + e8))))

@[inline] def quot64 (m d : UInt64) : UInt64 :=
  let e := 1 - d * d
  let e2 := e * e
  let e4 := e2 * e2
  let e8 := e4 * e4
  let e16 := e8 * e8
  m * (d * (1 + e) * ((1 + e2) * ((1 + e4) * ((1 + e8) * (1 + e16)))))

/-- Nonzero if `p` holds for one of `d, d + 2, …` (`k` candidates). -/
@[specialize] def scan32 (p : UInt32 → Bool) (d k acc : UInt32) : UInt32 :=
  if h : k = 0 then acc
  else scan32 p (d + 2) (k - 1) (acc ||| if p d then 1 else 0)
termination_by k.toNat
decreasing_by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt32.toNat_inj.mp h')
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

@[specialize] def scan64 (p : UInt64 → Bool) (d k acc : UInt64) : UInt64 :=
  if h : k = 0 then acc
  else scan64 p (d + 2) (k - 1) (acc ||| if p d then 1 else 0)
termination_by k.toNat
decreasing_by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

@[specialize] def step (op : β → UInt64 → β) (m d : UInt64) (acc : β) : β :=
  let q := m / d
  if d ≤ q then
    if q * d == m then
      let acc := op acc d
      if q == d then acc else op acc q
    else acc
  else acc

@[specialize] def steps (op : β → UInt64 → β) (m d k : UInt64) (acc : β) : β :=
  if h : k = 0 then acc else steps op m (d + 2) (k - 1) (step op m d acc)
termination_by k.toNat
decreasing_by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- `k` candidates one by one, with the cheap test before the exact one. -/
@[specialize] def tries (op : β → UInt64 → β) (m d : UInt64) (m' hi d' k : UInt32) (acc : β) : β :=
  if h : k = 0 then acc
  else tries op m (d + 2) m' hi (d' + 2) (k - 1) (if quot32 m' d' ≤ hi then step op m d acc else acc)
termination_by k.toNat
decreasing_by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt32.toNat_inj.mp h')
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- `k` blocks of 16 candidates; `hi` bounds the quotients. -/
@[specialize] def blocks (op : β → UInt64 → β) (m hi d k : UInt64) (acc : β) : β :=
  if h : k = 0 then acc
  else blocks op m hi (d + 32) (k - 1) (if scan64 (fun e => quot64 m e ≤ hi) d 16 0 == 0 then acc else steps op m d 16 acc)
termination_by k.toNat
decreasing_by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- `k` blocks of 16 candidates in 32-bit arithmetic. -/
@[specialize] def blocks32 (op : β → UInt64 → β) (m d : UInt64) (m' hi d' k : UInt32) (acc : β) : β :=
  if h : k = 0 then acc
  else blocks32 op m (d + 32) m' hi (d' + 32) (k - 1)
    (if scan32 (fun e => quot32 m' e ≤ hi) d' 16 0 == 0 then acc else tries op m d m' hi d' 16 acc)
termination_by k.toNat
decreasing_by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt32.toNat_inj.mp h')
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

theorem lt_of_le_div {n d : UInt64} (h : d ≤ n / d) : d.toNat < 2 ^ 32 := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_div] at h1
  rcases Nat.eq_zero_or_pos d.toNat with h0 | h0
  · omega
  rw [Nat.le_div_iff_mul_le h0] at h1
  have h2 := n.toNat_lt
  apply Nat.lt_of_not_le
  intro h4
  have := Nat.mul_le_mul h4 h4
  omega

theorem add_lit {d : UInt64} (h : d.toNat < 2 ^ 32) (c : Nat) (hc : c < 2 ^ 32) :
    (d + UInt64.ofNat c).toNat = d.toNat + c := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega

/-- 64 candidates per round. -/
@[specialize] def pairs (op : β → UInt64 → β) (m d : UInt64) (acc : β) : β :=
  let q := m / d
  if hq : d ≤ q then
    pairs op m (d + 128)
      (if q < 0x100000000 then
        if scan32 (fun e => quot32 m.toUInt32 e ≤ q.toUInt32) d.toUInt32 64 0 == 0 then acc
        else blocks32 op m d m.toUInt32 q.toUInt32 d.toUInt32 4 acc
      else blocks op m q d 4 acc)
  else acc
termination_by 2 ^ 33 - d.toNat
decreasing_by
  have h1 := lt_of_le_div hq
  have := add_lit h1 128 (by omega)
  have : (d + 128).toNat = d.toNat + 128 := this
  omega

/-- `op` on `e, 2 e, …, 2^t e`. -/
@[specialize] def twos (op : β → UInt64 → β) (e t : UInt64) (acc : β) : β :=
  if ht : t = 0 then op acc e else twos op (e * 2) (t - 1) (op acc e)
termination_by t.toNat
decreasing_by
  have h1 : t.toNat ≠ 0 := fun h' => ht (UInt64.toNat_inj.mp h')
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- Add `k` to `t` if the `k` bits of `n` above bit `t` are zero. -/
@[inline] def shed (n k t : UInt64) : UInt64 := if (n >>> t) &&& ((1 <<< k) - 1) == 0 then t + k else t

/-- The number of trailing zero bits. The result is not trusted: `oddPairs` tests it. -/
@[inline] def zeros (n : UInt64) : UInt64 :=
  shed n 1 (shed n 2 (shed n 4 (shed n 8 (shed n 16 (shed n 32 0)))))

@[inline] def oddPairs (op : β → UInt64 → β) (b0 : β) (n : UInt64) : β :=
  let t := zeros n
  let m := n >>> t
  if m % 2 == 1 && t < 64 && m <<< t == n then pairs (fun acc e => twos op e t acc) m 1 b0
  else overDivisors op b0 n

/-! ## The sieve never drops a divisor -/

theorem sq32 (x : UInt32) : (1 - x) * (1 + x) = 1 - x * x := by grind
theorem sq64 (x : UInt64) : (1 - x) * (1 + x) = 1 - x * x := by grind
theorem dd32 (d : UInt32) : d * d = 1 - (1 - d * d) := by grind
theorem dd64 (d : UInt64) : d * d = 1 - (1 - d * d) := by grind
theorem start32 (d j : UInt32) (h : d * d = 1 + 8 * j) : 1 - d * d = 8 * (0 - j) := by grind
theorem start64 (d j : UInt64) (h : d * d = 1 + 8 * j) : 1 - d * d = 8 * (0 - j) := by grind
theorem pow32 (j : UInt32) : (8*j)*(8*j)*((8*j)*(8*j))*((8*j)*(8*j)*((8*j)*(8*j)))*
    ((8*j)*(8*j)*((8*j)*(8*j))*((8*j)*(8*j)*((8*j)*(8*j)))) = 0 := by grind
theorem pow64 (j : UInt64) : (8*j)*(8*j)*((8*j)*(8*j))*((8*j)*(8*j)*((8*j)*(8*j)))*
    ((8*j)*(8*j)*((8*j)*(8*j))*((8*j)*(8*j)*((8*j)*(8*j)))) = (0x1000000000000 : UInt64) * ((j*j*(j*j)*(j*j*(j*j)))*(j*j*(j*j)*(j*j*(j*j)))) := by grind
theorem pow64' (x : UInt64) : (0x1000000000000 * x) * (0x1000000000000 * x) = 0 := by grind

theorem odd_sq {d : Nat} (h : d % 2 = 1) : ∃ j, d * d = 1 + 8 * j := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  have : k * (k + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [Nat.mul_mod, h]; simp
    · rw [Nat.mul_mod, show (k + 1) % 2 = 0 by omega]; simp
  refine ⟨k * (k + 1) / 2, ?_⟩
  have e : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have : 2 * k * (2 * k) = 4 * (k * k) := by rw [Nat.mul_mul_mul_comm]
    omega
  omega

theorem quot32_mul {d : Nat} (h : d % 2 = 1) (k : UInt32) : quot32 (UInt32.ofNat d * k) (UInt32.ofNat d) = k := by
  obtain ⟨j, hj⟩ := odd_sq h
  have hj : UInt32.ofNat d * UInt32.ofNat d = 1 + 8 * UInt32.ofNat j := by
    rw [← UInt32.ofNat_mul, hj, UInt32.ofNat_add, UInt32.ofNat_mul]; rfl
  generalize UInt32.ofNat d = x at *
  have he := start32 x _ hj
  have h0 := pow32 (0 - UInt32.ofNat j)
  rw [← he] at h0
  have hd := dd32 x
  unfold quot32
  simp only
  generalize 1 - x * x = e at *
  have : x * k * (x * (1 + e) * ((1 + e*e) * ((1 + e*e*(e*e)) * (1 + e*e*(e*e)*(e*e*(e*e)))))) =
      k * ((x * x) * (1 + e) * (1 + e*e) * (1 + e*e*(e*e)) * (1 + e*e*(e*e)*(e*e*(e*e)))) := by ac_rfl
  rw [this, hd, sq32, sq32, sq32, sq32, h0]
  simp

theorem shuffle64 (x k a b c d e : UInt64) : x * k * (x * a * (b * (c * (d * e)))) = k * (x * x * a * b * c * d * e) := by ac_rfl

theorem quot64_mul {d : Nat} (h : d % 2 = 1) (k : UInt64) : quot64 (UInt64.ofNat d * k) (UInt64.ofNat d) = k := by
  obtain ⟨j, hj⟩ := odd_sq h
  have hj : UInt64.ofNat d * UInt64.ofNat d = 1 + 8 * UInt64.ofNat j := by
    rw [← UInt64.ofNat_mul, hj, UInt64.ofNat_add, UInt64.ofNat_mul]; rfl
  generalize UInt64.ofNat d = x at *
  have he := start64 x _ hj
  have h0 := pow64 (0 - UInt64.ofNat j)
  rw [← he] at h0
  have h1 := pow64' ((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j)*((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j))*((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j)*((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j)))*
    ((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j)*((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j))*((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j)*((0 - UInt64.ofNat j)*(0 - UInt64.ofNat j)))))
  rw [← h0] at h1
  have hd := dd64 x
  unfold quot64
  simp only
  generalize 1 - x * x = e at *
  have : x * k * (x * (1 + e) * ((1 + e*e) * ((1 + e*e*(e*e)) * ((1 + e*e*(e*e)*(e*e*(e*e))) *
        (1 + e*e*(e*e)*(e*e*(e*e))*(e*e*(e*e)*(e*e*(e*e)))))))) =
      k * ((x * x) * (1 + e) * (1 + e*e) * (1 + e*e*(e*e)) * (1 + e*e*(e*e)*(e*e*(e*e))) *
        (1 + e*e*(e*e)*(e*e*(e*e))*(e*e*(e*e)*(e*e*(e*e))))) :=
    shuffle64 x k (1 + e) (1 + e*e) (1 + e*e*(e*e)) (1 + e*e*(e*e)*(e*e*(e*e))) _
  rw [this, hd, sq64, sq64, sq64, sq64, sq64, h1]
  simp

/-- A divisor passes the 64-bit test. -/
theorem pass64 {m hi : UInt64} {e : Nat} (he : e % 2 = 1) (hd : e ∣ m.toNat) (hhi : m.toNat / e ≤ hi.toNat) :
    quot64 m (UInt64.ofNat e) ≤ hi := by
  obtain ⟨k, hk⟩ := hd
  have hk' : m.toNat / e = k := by rw [hk]; exact Nat.mul_div_cancel_left _ (by omega)
  have hm : m = UInt64.ofNat e * UInt64.ofNat k := by rw [← UInt64.ofNat_mul, ← hk, UInt64.ofNat_toNat]
  rw [hm, quot64_mul he, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by have := hi.toNat_lt; unfold UInt64.size; omega)]
  omega

theorem pass32 {m hi : UInt64} {e : Nat} (he : e % 2 = 1) (hd : e ∣ m.toNat) (hhi : m.toNat / e ≤ hi.toNat)
    (hs : hi.toNat < 2 ^ 32) : quot32 m.toUInt32 (UInt32.ofNat e) ≤ hi.toUInt32 := by
  obtain ⟨k, hk⟩ := hd
  have hk' : m.toNat / e = k := by rw [hk]; exact Nat.mul_div_cancel_left _ (by omega)
  have hm : m.toUInt32 = UInt32.ofNat e * UInt32.ofNat k := by
    rw [← UInt32.ofNat_mul, ← hk]
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt32.toNat_ofNat']
  rw [hm, quot32_mul he, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega), UInt64.toNat_toUInt32]
  omega

theorem pred32 {k : UInt32} (h : ¬ k = 0) : k.toNat = (k - 1).toNat + 1 := by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt32.toNat_inj.mp h')
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

theorem pred64 {k : UInt64} (h : ¬ k = 0) : k.toNat = (k - 1).toNat + 1 := by
  have h1 : k.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

theorem scan32_spec (p : UInt32 → Bool) (d k acc : UInt32) (h : scan32 p d k acc = 0) :
    acc = 0 ∧ ∀ i, i < k.toNat → ¬ p (d + UInt32.ofNat (2 * i)) := by
  fun_induction scan32 p d k acc with
  | case1 d acc => exact ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | case2 d k acc hk ih =>
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨h1, h3⟩ := UInt32.or_eq_zero_iff.mp h1
    refine ⟨h1, fun i hi => ?_⟩
    have := pred32 hk
    match i with
    | 0 => intro hq; rw [show d + UInt32.ofNat (2 * 0) = d by simp] at hq; simp [hq] at h3
    | i + 1 =>
      have := h2 i (by omega)
      rw [UInt32.add_assoc, show (2 : UInt32) = UInt32.ofNat 2 from rfl, ← UInt32.ofNat_add] at this
      rwa [show 2 * (i + 1) = 2 + 2 * i by omega]

theorem scan64_spec (p : UInt64 → Bool) (d k acc : UInt64) (h : scan64 p d k acc = 0) :
    acc = 0 ∧ ∀ i, i < k.toNat → ¬ p (d + UInt64.ofNat (2 * i)) := by
  fun_induction scan64 p d k acc with
  | case1 d acc => exact ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | case2 d k acc hk ih =>
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨h1, h3⟩ := UInt64.or_eq_zero_iff.mp h1
    refine ⟨h1, fun i hi => ?_⟩
    have := pred64 hk
    match i with
    | 0 => intro hq; rw [show d + UInt64.ofNat (2 * 0) = d by simp] at hq; simp [hq] at h3
    | i + 1 =>
      have := h2 i (by omega)
      rw [UInt64.add_assoc, show (2 : UInt64) = UInt64.ofNat 2 from rfl, ← UInt64.ofNat_add] at this
      rwa [show 2 * (i + 1) = 2 + 2 * i by omega]

/-! ## Divisors as a list -/

/-- Divisors `e` of `n` with `d ≤ e` and `d ≤ n / e`: what is left when the loop has reached `d`. -/
def rest (n d : Nat) : List Nat := (List.range' 1 n).filter fun e => decide (e ∣ n ∧ d ≤ e ∧ d ≤ n / e)

theorem nodup_rest (n d : Nat) : (rest n d).Nodup := List.Pairwise.filter _ List.nodup_range'

theorem mem_rest {n d e : Nat} : e ∈ rest n d ↔ 0 < n ∧ e ∣ n ∧ d ≤ e ∧ d ≤ n / e := by
  simp only [rest, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨by omega, h.2⟩
  · intro h
    have := Nat.le_of_dvd h.1 h.2.1
    have := Nat.pos_of_dvd_of_pos h.2.1 h.1
    exact ⟨by omega, h.2⟩

theorem rest_nil {n d : Nat} (hd : 0 < d) (h : n / d < d) : rest n d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨_, _, h2, h3⟩ := mem_rest.mp he
  have := Nat.div_le_div_left (a := n) h2 hd
  omega

/-- A divisor that leaves the range at step `d` is `d` or its partner. -/
theorem leaves {n d e : Nat} (hn : 0 < n) (h1 : e ∣ n) (h4 : ¬ (d + 1 ≤ e ∧ d + 1 ≤ n / e)) (h2 : d ≤ e)
    (h3 : d ≤ n / e) : d ∣ n ∧ (e = d ∨ e = n / d) := by
  by_cases h : e = d
  · exact ⟨h ▸ h1, Or.inl h⟩
  · have h5 : n / e = d := by omega
    have h6 := Nat.div_mul_cancel h1
    rw [h5] at h6
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at h6; omega
    exact ⟨⟨e, h6.symm⟩, Or.inr (by rw [← h6, Nat.mul_div_cancel_left _ hd])⟩

theorem rest_skip {n d : Nat} (h : ¬ d ∣ n) : (rest n d).Perm (rest n (d + 1)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_rest _ _) (nodup_rest _ _)).mpr fun e => ?_
  rw [mem_rest, mem_rest]
  constructor
  · intro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, h1, Decidable.byContradiction fun h4 => h (leaves h0 h1 h4 h2 h3).1⟩
  · intro ⟨h0, h1, h2, h3⟩; exact ⟨h0, h1, by omega, by omega⟩

theorem rest_square {n d : Nat} (hn : 0 < n) (h : d ∣ n) (hq : n / d = d) :
    (rest n d).Perm (d :: rest n (d + 1)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_rest _ _) (List.nodup_cons.mpr ⟨?_, nodup_rest _ _⟩)).mpr fun e => ?_
  · rw [mem_rest]; omega
  · rw [List.mem_cons, mem_rest, mem_rest]
    constructor
    · intro ⟨h0, h1, h2, h3⟩
      by_cases h4 : d + 1 ≤ e ∧ d + 1 ≤ n / e
      · exact Or.inr ⟨h0, h1, h4⟩
      · have := (leaves h0 h1 h4 h2 h3).2
        left; omega
    · rintro (rfl | ⟨h0, h1, h2, h3⟩)
      · exact ⟨hn, h, Nat.le_refl _, by omega⟩
      · exact ⟨h0, h1, by omega, by omega⟩

theorem rest_pair {n d : Nat} (hn : 0 < n) (h : d ∣ n) (hq : d < n / d) :
    (rest n d).Perm (d :: n / d :: rest n (d + 1)) := by
  have hdd : n / (n / d) = d := Nat.div_div_self h (by omega)
  refine (List.perm_ext_iff_of_nodup (nodup_rest _ _)
    (List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_rest _ _⟩⟩)).mpr fun e => ?_
  · rw [List.mem_cons, mem_rest]; omega
  · rw [mem_rest, hdd]; omega
  · rw [List.mem_cons, List.mem_cons, mem_rest, mem_rest]
    constructor
    · intro ⟨h0, h1, h2, h3⟩
      by_cases h4 : d + 1 ≤ e ∧ d + 1 ≤ n / e
      · exact Or.inr (Or.inr ⟨h0, h1, h4⟩)
      · rcases (leaves h0 h1 h4 h2 h3).2 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr (Or.inl h5)
    · rintro (rfl | rfl | ⟨h0, h1, h2, h3⟩)
      · exact ⟨hn, h, Nat.le_refl _, by omega⟩
      · exact ⟨hn, Nat.div_dvd_of_dvd h, by omega, by omega⟩
      · exact ⟨h0, h1, by omega, by omega⟩

section
variable {α : Type w} {op : β → α → β} {h : UInt64 → α}

theorem perm_foldl (hop : ∀ b x y, op (op b x) y = op (op b y) x) {l l' : List Nat} (p : l.Perm l') (b : β) :
    l.foldl (fun b e => op b (h e.toUInt64)) b = l'.foldl (fun b e => op b (h e.toUInt64)) b :=
  p.foldl_eq' (fun _ _ _ _ _ => hop _ _ _) b

theorem overDivisors_foldl {op : β → UInt64 → β} (b0 : β) (n : UInt64) :
    overDivisors op b0 n = (rest n.toNat 1).foldl (fun b e => op b e.toUInt64) b0 := by
  have hr : rest n.toNat 1 = (List.range' 1 n.toNat).filter fun e => decide (e ∣ n.toNat) := by
    unfold rest
    apply List.filter_congr
    intro e he
    rw [List.mem_range'_1] at he
    refine decide_eq_decide.mpr ⟨fun h => h.1, fun h => ⟨h, he.1, ?_⟩⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [hr, List.foldl_filter]
  have key : ∀ m, m ≤ n.toNat →
      m.fold (fun i _ acc => let d := i.toUInt64 + 1; if n % d == 0 then op acc d else acc) b0 =
        (List.range' 1 m).foldl (fun b e => if decide (e ∣ n.toNat) = true then op b e.toUInt64 else b) b0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.fold_succ, ih (by omega), List.range'_1_concat, List.foldl_append]
      have h2 := n.toNat_lt
      have h3 : m.toUInt64 + 1 = (1 + m).toUInt64 := by rw [Nat.add_comm 1 m]; exact (UInt64.ofNat_add m 1).symm
      have h4 : (1 + m).toUInt64.toNat = 1 + m := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
      have h5 : (n % (1 + m).toUInt64 == 0) = decide (1 + m ∣ n.toNat) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, h4,
          UInt64.toNat_zero, Nat.dvd_iff_mod_eq_zero]
      simp only [h3, h5, List.foldl_cons, List.foldl_nil]
  exact key _ (Nat.le_refl _)

end

/-! ## The fast loops fold over the divisors in pairs -/

/-- What is left to do for the odd number `m` when the loop has reached `d`. -/
def todo (op : β → UInt64 → β) (m d : Nat) (acc : β) : β := (rest m d).foldl (fun b e => op b e.toUInt64) acc

section
variable {op : β → UInt64 → β} (hop : ∀ b x y, op (op b x) y = op (op b y) x)
include hop

theorem todo_perm {l : List Nat} {m d : Nat} (p : (rest m d).Perm l) (acc : β) :
    todo op m d acc = l.foldl (fun b e => op b e.toUInt64) acc := perm_foldl (h := id) hop p acc

theorem todo_skip {m d : Nat} (h : ¬ d ∣ m) (acc : β) : todo op m d acc = todo op m (d + 1) acc :=
  todo_perm hop (rest_skip h) acc

theorem step_eq (m d : UInt64) (h0 : 0 < d.toNat) (acc : β) :
    todo op m.toNat d.toNat acc = todo op m.toNat (d.toNat + 1) (step op m d acc) := by
  have hof : ∀ x : UInt64, x.toNat.toUInt64 = x := fun x => UInt64.ofNat_toNat
  have hqn : (m / d).toNat = m.toNat / d.toNat := UInt64.toNat_div _ _
  unfold step
  simp only
  split
  · rename_i hq
    have hle : d.toNat ≤ m.toNat / d.toNat := hqn ▸ UInt64.le_iff_toNat_le.mp hq
    have hn : 0 < m.toNat := by
      apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.zero_div] at hle; omega
    have hdvd : m / d * d = m ↔ d.toNat ∣ m.toNat := by
      have h3 := Nat.div_mul_le_self m.toNat d.toNat
      have h4 := m.toNat_lt
      rw [← UInt64.toNat_inj, UInt64.toNat_mul, hqn, Nat.mod_eq_of_lt (by omega)]
      exact ⟨fun h => ⟨_, (Nat.mul_comm _ _ ▸ h).symm⟩, Nat.div_mul_cancel⟩
    by_cases hdiv : m / d * d = m
    · by_cases hs : m / d = d
      · rw [todo_perm hop (rest_square hn (hdvd.mp hdiv) (by rw [← hqn, hs])), List.foldl_cons, hof]
        rw [hs] at hdiv; simp only [hdiv, hs, beq_self_eq_true, ite_true]; rfl
      · have hne : d.toNat ≠ m.toNat / d.toNat := fun h => hs (UInt64.toNat_inj.mp (by omega))
        rw [todo_perm hop (rest_pair hn (hdvd.mp hdiv) (by omega)), List.foldl_cons, List.foldl_cons, hof, ← hqn, hof]
        simp only [hdiv, beq_self_eq_true, ite_true, beq_iff_eq, hs, ite_false]; rfl
    · rw [todo_skip hop (fun h => hdiv (hdvd.mpr h))]
      simp only [beq_iff_eq, hdiv, ite_false]
  · rename_i hq
    have : m.toNat / d.toNat < d.toNat := by have := mt UInt64.le_iff_toNat_le.mpr hq; omega
    have h2 : m.toNat / (d.toNat + 1) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) h0
    unfold todo
    rw [rest_nil h0 this, rest_nil (by omega) (by omega)]

theorem todo_odd {m d : Nat} (hm : m % 2 = 1) (hd : d % 2 = 1) (acc : β) :
    todo op m (d + 1) acc = todo op m (d + 2) acc := by
  refine todo_skip hop (fun h => ?_) acc
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_mod, show (d + 1) % 2 = 0 by omega] at hm
  simp at hm

theorem steps_eq (m d k : UInt64) (acc : β) (hm : m.toNat % 2 = 1) (hd : d.toNat % 2 = 1)
    (hk : d.toNat + 2 * k.toNat < 2 ^ 64) :
    todo op m.toNat d.toNat acc = todo op m.toNat (d.toNat + 2 * k.toNat) (steps op m d k acc) := by
  fun_induction steps op m d k acc with
  | case1 d acc => simp
  | case2 d k acc hk0 ih =>
    have h1 := pred64 hk0
    have h2 : (d + 2).toNat = d.toNat + 2 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [step_eq hop m d (by omega), todo_odd hop hm hd]
    have ih := ih (by omega) (by omega)
    rw [h2] at ih
    rw [ih, show d.toNat + 2 + 2 * (k - 1).toNat = d.toNat + 2 * k.toNat by omega]

/-- Candidates that are no divisors may be skipped. -/
theorem todo_skips {m d : Nat} (hm : m % 2 = 1) (hd : d % 2 = 1) (k : Nat) (h : ∀ i, i < k → ¬ d + 2 * i ∣ m) (acc : β) :
    todo op m d acc = todo op m (d + 2 * k) acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih fun i hi => h i (by omega), todo_skip hop (h k (by omega)), todo_odd hop hm (by omega)]
    rfl

theorem tries_eq (m d : UInt64) (m' hi d' k : UInt32) (acc : β) (hm : m.toNat % 2 = 1) (hd : d.toNat % 2 = 1)
    (hm' : m' = m.toUInt32) (hd' : d' = UInt32.ofNat d.toNat) (hhi : m.toNat / d.toNat ≤ hi.toNat)
    (hk : d.toNat + 2 * k.toNat < 2 ^ 64) :
    todo op m.toNat d.toNat acc = todo op m.toNat (d.toNat + 2 * k.toNat) (tries op m d m' hi d' k acc) := by
  fun_induction tries op m d m' hi d' k acc with
  | case1 d d' acc => simp
  | case2 d d' k acc hk0 ih =>
    have h1 := pred32 hk0
    have h2 : (d + 2).toNat = d.toNat + 2 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have h3 : m.toNat / (d.toNat + 2) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) (by omega)
    have ih := ih (by omega) (by rw [h2, hd', UInt32.ofNat_add]; rfl) (by rw [h2]; omega) (by omega)
    simp only [dite_eq_ite] at ih
    rw [h2, show d.toNat + 2 + 2 * (k - 1).toNat = d.toNat + 2 * k.toNat by omega] at ih
    rw [← ih]
    split
    · rw [step_eq hop m d (by omega), todo_odd hop hm hd]
    · rename_i hq
      rw [todo_skip hop (fun hdiv => hq ?_), todo_odd hop hm hd]
      have hs := hi.toNat_lt
      have := pass32 (m := m) (hi := hi.toUInt64) hd hdiv (by simpa using hhi) (by simpa using hs)
      rw [hm', hd']
      simpa using this

theorem blocks_eq (m hi d k : UInt64) (acc : β) (hm : m.toNat % 2 = 1) (hd : d.toNat % 2 = 1)
    (hhi : m.toNat / d.toNat ≤ hi.toNat) (hk : d.toNat + 32 * k.toNat < 2 ^ 64) :
    todo op m.toNat d.toNat acc = todo op m.toNat (d.toNat + 32 * k.toNat) (blocks op m hi d k acc) := by
  fun_induction blocks op m hi d k acc with
  | case1 d acc => simp
  | case2 d k acc hk0 ih =>
    have h1 := pred64 hk0
    have h2 : (d + 32).toNat = d.toNat + 32 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have h3 : m.toNat / (d.toNat + 32) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) (by omega)
    have ih := ih (by omega) (by rw [h2]; omega) (by omega)
    simp only [dite_eq_ite] at ih
    rw [h2, show d.toNat + 32 + 32 * (k - 1).toNat = d.toNat + 32 * k.toNat by omega] at ih
    rw [← ih]
    split
    · rename_i hs
      have hs := (scan64_spec _ _ _ _ (beq_iff_eq.mp hs)).2
      refine todo_skips hop hm hd 16 (fun i hi hdiv => hs i hi ?_) acc
      have h4 : m.toNat / (d.toNat + 2 * i) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) (by omega)
      rw [show d + UInt64.ofNat (2 * i) = UInt64.ofNat (d.toNat + 2 * i) by rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
      exact decide_eq_true <| pass64 (by omega) hdiv (by omega)
    · exact steps_eq hop m d 16 acc hm hd (by simp; omega)

theorem blocks32_eq (m d : UInt64) (m' hi d' k : UInt32) (acc : β) (hm : m.toNat % 2 = 1) (hd : d.toNat % 2 = 1)
    (hm' : m' = m.toUInt32) (hd' : d' = UInt32.ofNat d.toNat) (hhi : m.toNat / d.toNat ≤ hi.toNat)
    (hk : d.toNat + 32 * k.toNat < 2 ^ 64) :
    todo op m.toNat d.toNat acc = todo op m.toNat (d.toNat + 32 * k.toNat) (blocks32 op m d m' hi d' k acc) := by
  fun_induction blocks32 op m d m' hi d' k acc with
  | case1 d d' acc => simp
  | case2 d d' k acc hk0 ih =>
    have h1 := pred32 hk0
    have h2 : (d + 32).toNat = d.toNat + 32 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have h3 : m.toNat / (d.toNat + 32) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) (by omega)
    have ih := ih (by omega) (by rw [h2, hd', UInt32.ofNat_add]; rfl) (by rw [h2]; omega) (by omega)
    simp only [dite_eq_ite] at ih
    rw [h2, show d.toNat + 32 + 32 * (k - 1).toNat = d.toNat + 32 * k.toNat by omega] at ih
    rw [← ih]
    split
    · rename_i hs
      have hs := (scan32_spec _ _ _ _ (beq_iff_eq.mp hs)).2
      refine todo_skips hop hm hd 16 (fun i hi' hdiv => hs i hi' ?_) acc
      have h4 : m.toNat / (d.toNat + 2 * i) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) (by omega)
      have hs := hi.toNat_lt
      rw [hd', hm', ← UInt32.ofNat_add]
      have := pass32 (m := m) (hi := hi.toUInt64) (e := d.toNat + 2 * i) (by omega) hdiv
        (by rw [UInt32.toNat_toUInt64]; omega) (by simpa using hs)
      simpa using this
    · exact tries_eq hop m d m' hi d' 16 acc hm hd hm' hd' hhi (by simp; omega)

theorem pairs_eq (m d : UInt64) (acc : β) (hm : m.toNat % 2 = 1) (hd : d.toNat % 2 = 1) :
    todo op m.toNat d.toNat acc = pairs op m d acc := by
  have hqn : ∀ d, (m / d).toNat = m.toNat / d.toNat := fun d => UInt64.toNat_div _ _
  fun_induction pairs op m d acc with
  | case1 d acc q hq ih =>
    have h1 := lt_of_le_div hq
    have h2 : (d + 128).toNat = d.toNat + 128 := add_lit h1 128 (by omega)
    have hqd : m.toNat / d.toNat = q.toNat := (hqn d).symm
    have hb : ∀ acc, todo op m.toNat d.toNat acc = todo op m.toNat (d.toNat + 128) (blocks op m q d 4 acc) :=
      fun acc => blocks_eq hop m q d 4 acc hm hd (Nat.le_of_eq hqd) (by simp; omega)
    simp only [dite_eq_ite] at ih
    rw [← ih (by omega), h2]
    split
    · rename_i hsmall
      have hsmall : q.toNat < 2 ^ 32 := UInt64.lt_iff_toNat_lt.mp hsmall
      split
      · rename_i hs
        have hs := (scan32_spec _ _ _ _ (beq_iff_eq.mp hs)).2
        refine todo_skips hop hm hd 64 (fun i hi hdiv => hs i hi ?_) acc
        have h4 : m.toNat / (d.toNat + 2 * i) ≤ m.toNat / d.toNat := Nat.div_le_div_left (by omega) (by omega)
        rw [show d.toUInt32 + UInt32.ofNat (2 * i) = UInt32.ofNat (d.toNat + 2 * i) by rw [UInt32.ofNat_add]; rfl]
        exact decide_eq_true <| pass32 (by omega) hdiv (by omega) hsmall
      · refine blocks32_eq hop m d _ _ _ 4 acc hm hd rfl rfl ?_ (by simp; omega)
        rw [hqd, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hsmall]; exact Nat.le_refl _
    · exact hb acc
  | case2 d acc q hq =>
    have : m.toNat / d.toNat < d.toNat := by have := mt UInt64.le_iff_toNat_le.mpr hq; have h' : m.toNat / d.toNat = q.toNat := (hqn d).symm; omega
    unfold todo; rw [rest_nil (by omega) this]; rfl

end

/-! ## Powers of two -/

theorem twos_eq (op : β → UInt64 → β) (t : UInt64) (e : Nat) (acc : β) :
    twos op e.toUInt64 t acc =
      ((List.range (t.toNat + 1)).map fun j => e * 2 ^ j).foldl (fun b x => op b x.toUInt64) acc := by
  generalize hx : e.toUInt64 = x
  fun_induction twos op x t acc generalizing e with
  | case1 x acc => subst hx; simp
  | case2 x t acc ht ih =>
    have h1 := pred64 ht
    rw [ih (e * 2) (by rw [← hx]; exact UInt64.ofNat_mul e 2), h1]
    conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
    subst hx
    simp only [Nat.pow_zero, Nat.mul_one]
    refine congrArg (fun l => List.foldl (fun b (x : Nat) => op b x.toUInt64) (op acc e.toUInt64) l) ?_
    apply List.map_congr_left
    intro j _
    simp only [Function.comp, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm 2]

theorem odd_split (d : Nat) (h : 0 < d) : ∃ j e, d = e * 2 ^ j ∧ e % 2 = 1 := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
    · obtain ⟨j, e, he, ho⟩ := ih (d / 2) (by omega) (by omega)
      exact ⟨j + 1, e, by rw [Nat.pow_succ, ← Nat.mul_assoc, ← he]; omega, ho⟩
    · exact ⟨0, d, by simp, h2⟩

theorem coprime_two {m : Nat} (h : m % 2 = 1) (j : Nat) : Nat.Coprime m (2 ^ j) := by
  apply Nat.Coprime.pow_right
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, h]
  rfl

/-- `e * 2^j` determines `e` and `j`. -/
theorem split_inj {e e' j j' : Nat} (h : e % 2 = 1) (h' : e' % 2 = 1) (he : e * 2 ^ j = e' * 2 ^ j') : e = e' ∧ j = j' := by
  have a : ∀ {e e' j j' : Nat}, e % 2 = 1 → e' % 2 = 1 → e * 2 ^ j = e' * 2 ^ j' → j ≤ j' := by
    intro e e' j j' h h' he
    have : 2 ^ j ∣ e' * 2 ^ j' := ⟨e, by rw [← he, Nat.mul_comm]⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by omega)).mp ((coprime_two h' j).symm.dvd_of_dvd_mul_left this)
  have hj : j = j' := Nat.le_antisymm (a h h' he) (a h' h he.symm)
  subst hj
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j) he, rfl⟩

theorem mem_rest_one {n e : Nat} : e ∈ rest n 1 ↔ 0 < n ∧ e ∣ n := by
  rw [mem_rest]
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, h2, Nat.pos_of_dvd_of_pos h2 h1, Nat.div_pos (Nat.le_of_dvd h1 h2) (Nat.pos_of_dvd_of_pos h2 h1)⟩

theorem rest_split {m t : Nat} (hm : m % 2 = 1) :
    (rest (2 ^ t * m) 1).Perm ((rest m 1).flatMap fun e => (List.range (t + 1)).map fun j => e * 2 ^ j) := by
  have hodd : ∀ {e}, e ∣ m → e % 2 = 1 := by
    intro e ⟨k, hk⟩
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [hk, Nat.mul_mod, h] at hm; simp at hm
    · exact h
  have hpos : 0 < 2 ^ t * m := Nat.mul_pos (Nat.two_pow_pos t) (by omega)
  refine (List.perm_ext_iff_of_nodup (nodup_rest _ _) ?_).mpr fun d => ?_
  · refine List.pairwise_flatMap.mpr ⟨fun e he => ?_, ?_⟩
    · have he := hodd (mem_rest_one.mp he).2
      refine List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range)
      intro a b hab h
      exact hab (split_inj he he h).2
    · refine List.Pairwise.imp_of_mem ?_ (nodup_rest m 1)
      intro a b ha hb hab x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact hab (split_inj (hodd (mem_rest_one.mp ha).2) (hodd (mem_rest_one.mp hb).2) hxy).1
  · rw [mem_rest_one, List.mem_flatMap]
    constructor
    · intro ⟨_, hd⟩
      obtain ⟨j, e, rfl, he⟩ := odd_split d (Nat.pos_of_dvd_of_pos hd hpos)
      refine ⟨e, mem_rest_one.mpr ⟨by omega, ?_⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr ?_, rfl⟩⟩
      · exact (coprime_two he t).dvd_of_dvd_mul_left (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)
      · have h1 : 2 ^ j ∣ m * 2 ^ t := Nat.mul_comm _ _ ▸ Nat.dvd_trans (Nat.dvd_mul_left _ _) hd
        have := (Nat.pow_dvd_pow_iff_le_right (by omega)).mp ((coprime_two hm j).symm.dvd_of_dvd_mul_left h1)
        omega
    · rintro ⟨e, he, hd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hj := List.mem_range.mp hj
      refine ⟨hpos, ?_⟩
      rw [Nat.mul_comm e]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (mem_rest_one.mp he).2

/-! ## General theorem -/

theorem foldl_comm {γ : Type w} {op : β → UInt64 → β} (hop : ∀ b x y, op (op b x) y = op (op b y) x) (g : γ → UInt64)
    (l : List γ) (b : β) (x : UInt64) :
    l.foldl (fun b e => op b (g e)) (op b x) = op (l.foldl (fun b e => op b (g e)) b) x := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, hop, ih]

theorem twos_comm {op : β → UInt64 → β} (hop : ∀ b x y, op (op b x) y = op (op b y) x) (t : UInt64)
    (b : β) (x y : UInt64) : twos op y t (twos op x t b) = twos op x t (twos op y t b) := by
  have e : ∀ x : UInt64, x = x.toNat.toUInt64 := fun x => UInt64.ofNat_toNat.symm
  rw [e x, e y, twos_eq, twos_eq, twos_eq, twos_eq]
  generalize (List.range (t.toNat + 1)).map (fun j => x.toNat * 2 ^ j) = l
  generalize (List.range (t.toNat + 1)).map (fun j => y.toNat * 2 ^ j) = l'
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, ih, foldl_comm hop]

/-- For any start value and any step whose applications commute, it is enough to look for the odd divisors up to the
square root of the odd part. -/
theorem overDivisors_eq {op : β → UInt64 → β} (hop : ∀ b x y, op (op b x) y = op (op b y) x) (b0 : β) (n : UInt64) :
    overDivisors op b0 n = oddPairs op b0 n := by
  unfold oddPairs
  generalize zeros n = t
  dsimp only
  generalize hr : n >>> t = m
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hm, ht⟩, hs⟩ := h
    have hm : m.toNat % 2 = 1 := by have := congrArg UInt64.toNat hm; rwa [UInt64.toNat_mod] at this
    have ht : t.toNat < 64 := UInt64.lt_iff_toNat_lt.mp ht
    have hs : n.toNat = 2 ^ t.toNat * m.toNat := by
      have h1 := congrArg UInt64.toNat hs
      have h2 := congrArg UInt64.toNat hr
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt ht, Nat.shiftLeft_eq] at h1
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ht, Nat.shiftRight_eq_div_pow] at h2
      have h3 : m.toNat * 2 ^ t.toNat ≤ n.toNat := by rw [← h2]; exact Nat.div_mul_le_self _ _
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h3 n.toNat_lt)] at h1
      rw [← h1, Nat.mul_comm]
    rw [← pairs_eq (fun b x y => twos_comm hop t b x y) m 1 b0 hm rfl, overDivisors_foldl, hs,
      (rest_split hm).foldl_eq' (fun _ _ _ _ _ => hop _ _ _), List.foldl_flatMap]
    simp only [todo, twos_eq]
    rfl
  · rfl

/-- The rule: the naive form is spelled out, so that it can be matched. -/
theorem rule {op : β → UInt64 → β} {b0 : β} {n : UInt64} (comm : ∀ b x y, op (op b x) y = op (op b y) x) :
    n.toNat.fold (fun i _ acc => if n % (i.toUInt64 + 1) == 0 then op acc (i.toUInt64 + 1) else acc) b0 =
      oddPairs op b0 n := overDivisors_eq comm b0 n

end LeanNative.Rules.Divisors
