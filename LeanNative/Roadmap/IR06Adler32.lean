/-
IR-06: Ordered Adler-32 chunk composition and the NMAX = 5552 overflow guard.
Standalone; imports only the Lean prelude (`Init`). Pinned toolchain: leanprover/lean4:v4.36.0.
Kernel-checked theorems only. The zlib differential driver is outside this module.
-/

namespace IR06

/-! ## Definitions -/

def MOD : Nat := 65521

/-- Summary of a byte chunk, relative to a zero starting state:
`a = Σ xᵢ`, `b = Σᵢ (x₁ + … + xᵢ)` (both mod `MOD`), `len` = number of bytes. -/
structure AdlerSummary where
  len : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- Normalized summaries: both residues are reduced. -/
def Normalized (s : AdlerSummary) : Prop := s.a < MOD ∧ s.b < MOD

def empty : AdlerSummary := ⟨0, 0, 0⟩

def ofByte (x : UInt8) : AdlerSummary := ⟨1, x.toNat % MOD, x.toNat % MOD⟩

/-- Ordered composition: `x` is the earlier chunk, `y` the later chunk. -/
def join (x y : AdlerSummary) : AdlerSummary :=
  ⟨x.len + y.len, (x.a + y.a) % MOD, (x.b + y.b + y.len * x.a) % MOD⟩

def summarize : List UInt8 → AdlerSummary
  | [] => empty
  | x :: xs => join (ofByte x) (summarize xs)

/-- Apply the standard Adler-32 initial state `a = 1, b = 0` and pack. -/
def finalize (s : AdlerSummary) : UInt32 :=
  UInt32.ofNat (((s.b + s.len) % MOD) * 65536 + (1 + s.a) % MOD)

/-- One sequential Adler-32 byte step (RFC 1950). -/
def step (p : Nat × Nat) (x : UInt8) : Nat × Nat :=
  ((p.1 + x.toNat) % MOD, (p.2 + (p.1 + x.toNat) % MOD) % MOD)

/-- Sequential byte-by-byte reference Adler-32. -/
def adler32Ref (xs : List UInt8) : UInt32 :=
  let p := xs.foldl step (1, 0)
  UInt32.ofNat (p.2 * 65536 + p.1)

/-! ## Modular helper -/

theorem mul_mod_inner (A c b : Nat) : (A + c * (b % MOD)) % MOD = (A + c * b) % MOD := by
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]

/-! ## (a) associativity -/

theorem join_assoc (x y z : AdlerSummary) :
    join (join x y) z = join x (join y z) := by
  cases x with | mk xl xa xb =>
  cases y with | mk yl ya yb =>
  cases z with | mk zl za zb =>
  simp only [join, AdlerSummary.mk.injEq]
  refine ⟨by omega, by unfold MOD; omega, ?_⟩
  rw [mul_mod_inner]
  simp only [Nat.mul_add, Nat.add_mul]
  unfold MOD
  omega

/-! ## (b) identity on normalized summaries -/

theorem join_empty_left (y : AdlerSummary) (hy : Normalized y) : join empty y = y := by
  cases y with | mk l a b =>
  simp only [Normalized, MOD] at hy
  simp only [join, empty, MOD, AdlerSummary.mk.injEq]
  omega

theorem join_empty_right (x : AdlerSummary) (hx : Normalized x) : join x empty = x := by
  cases x with | mk l a b =>
  simp only [Normalized, MOD] at hx
  simp only [join, empty, MOD, AdlerSummary.mk.injEq]
  omega

theorem summarize_normalized (xs : List UInt8) : Normalized (summarize xs) := by
  cases xs with
  | nil => simp only [Normalized, summarize, empty, MOD]; omega
  | cons x xs =>
    simp only [Normalized, summarize, join]
    exact ⟨Nat.mod_lt _ (by unfold MOD; omega), Nat.mod_lt _ (by unfold MOD; omega)⟩

/-! ## (c) homomorphism -/

theorem summarize_append (xs ys : List UInt8) :
    summarize (xs ++ ys) = join (summarize xs) (summarize ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, summarize]
    exact (join_empty_left _ (summarize_normalized ys)).symm
  | cons x xs ih =>
    simp only [List.cons_append, summarize]
    rw [ih, join_assoc]

/-! ## (d) agreement with the sequential reference -/

/-- One sequential step is exactly `join` with a single-byte summary (linear mod facts only). -/
theorem step_eq_join (s : AdlerSummary) (hs : Normalized s) (x : UInt8) :
    step (s.a, s.b) x = ((join s (ofByte x)).a, (join s (ofByte x)).b) := by
  cases s with | mk l a b =>
  simp only [Normalized, MOD] at hs
  simp only [step, join, ofByte, MOD, Prod.mk.injEq, Nat.one_mul]
  omega

theorem join_normalized (x y : AdlerSummary) : Normalized (join x y) :=
  ⟨Nat.mod_lt _ (by unfold MOD; omega), Nat.mod_lt _ (by unfold MOD; omega)⟩

/-- The sequential fold from any normalized state equals joining that state with the summary. -/
theorem foldl_step (xs : List UInt8) :
    ∀ s : AdlerSummary, Normalized s →
      xs.foldl step (s.a, s.b) = ((join s (summarize xs)).a, (join s (summarize xs)).b) := by
  induction xs with
  | nil =>
    intro s hs
    simp only [List.foldl, summarize]
    rw [join_empty_right s hs]
  | cons x xs ih =>
    intro s hs
    simp only [List.foldl]
    rw [step_eq_join s hs x, ih _ (join_normalized _ _), join_assoc]
    rfl

theorem finalize_summarize_eq_ref (xs : List UInt8) :
    finalize (summarize xs) = adler32Ref xs := by
  have h := foldl_step xs ⟨0, 1, 0⟩ (by simp only [Normalized, MOD]; omega)
  simp only at h
  simp only [finalize, adler32Ref, h, join, Nat.mul_one, Nat.zero_add]

/-- Chunked Adler-32 equals the sequential reference for any split. -/
theorem finalize_join_eq_ref (xs ys : List UInt8) :
    finalize (join (summarize xs) (summarize ys)) = adler32Ref (xs ++ ys) := by
  rw [← summarize_append, finalize_summarize_eq_ref]

/-! ## (e) order matters -/

theorem step_wraps_at_base : step (65520, 65520) 1 = (0, 65520) := by decide

theorem kat_empty : adler32Ref [] = 1 := by decide

theorem kat_wikipedia :
    adler32Ref [87, 105, 107, 105, 112, 101, 100, 105, 97] = 0x11E60398 := by decide

theorem join_not_comm : summarize [1, 2] ≠ summarize [2, 1] := by decide

theorem join_not_comm_finalized :
    finalize (join (summarize [1]) (summarize [2])) ≠
      finalize (join (summarize [2]) (summarize [1])) := by decide

/-! ## (f) NMAX = 5552 delayed-reduction overflow guard -/

/-- Delayed (unreduced) accumulation of `s1, s2` over byte values, as zlib does
between `% BASE` reductions. -/
def delayed : Nat × Nat → List Nat → Nat × Nat
  | p, [] => p
  | (a, b), x :: xs => delayed (a + x, b + a + x) xs

theorem delayed_bound (xs : List Nat) :
    ∀ a b, (∀ x ∈ xs, x ≤ 255) →
      (delayed (a, b) xs).1 ≤ a + 255 * xs.length ∧
      2 * (delayed (a, b) xs).2 ≤
        2 * b + 2 * (xs.length * a) + 255 * (xs.length * (xs.length + 1)) := by
  induction xs with
  | nil => intro a b _; simp only [delayed, List.length_nil]; omega
  | cons x xs ih =>
    intro a b hx
    have hx0 : x ≤ 255 := hx x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, y ≤ 255 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2⟩ := ih (a + x) (b + a + x) hrest
    simp only [delayed, List.length_cons]
    have hnx : xs.length * x ≤ xs.length * 255 := Nat.mul_le_mul_left _ hx0
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h1 h2 ⊢
    omega

theorem nmax_5552_no_u32_overflow (a b : Nat) (ha : a < MOD) (hb : b < MOD)
    (xs : List Nat) (hlen : xs.length ≤ 5552) (hx : ∀ x ∈ xs, x ≤ 255) :
    (delayed (a, b) xs).1 < 2 ^ 32 ∧ (delayed (a, b) xs).2 < 2 ^ 32 := by
  unfold MOD at ha hb
  obtain ⟨h1, h2⟩ := delayed_bound xs a b hx
  have hna : xs.length * a ≤ 5552 * 65520 := Nat.mul_le_mul hlen (by omega)
  have hnn : xs.length * (xs.length + 1) ≤ 5552 * 5553 :=
    Nat.mul_le_mul hlen (by omega)
  constructor <;> omega

/-- Closed form of delayed accumulation over `n` copies of byte `c`. -/
theorem delayed_replicate (n c : Nat) :
    ∀ a b, (delayed (a, b) (List.replicate n c)).1 = a + n * c ∧
      2 * (delayed (a, b) (List.replicate n c)).2 = 2 * b + 2 * (n * a) + c * (n * (n + 1)) := by
  induction n with
  | zero => intro a b; simp only [List.replicate, delayed]; omega
  | succ n ih =>
    intro a b
    simp only [List.replicate, delayed]
    obtain ⟨h1, h2⟩ := ih (a + c) (b + a + c)
    refine ⟨by rw [h1, Nat.succ_mul]; omega, ?_⟩
    rw [h2]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm]
    omega

/-- Worst case within NMAX: exact value with `s1 = s2 = 65520` and 5552 bytes of 255. -/
theorem nmax_5552_worst_case :
    (delayed (65520, 65520) (List.replicate 5552 255)).2 = 4294690200 := by
  have h := (delayed_replicate 5552 255 65520 65520).2
  omega

/-- One more byte (5553 bytes of 255 from `65520`) exceeds `2^32 - 1`. -/
theorem nmax_5553_overflows :
    (delayed (65520, 65520) (List.replicate 5553 255)).2 > 2 ^ 32 - 1 := by
  have h := (delayed_replicate 5553 255 65520 65520).2
  omega

/-! ## Axiom audit -/

/-- info: 'IR06.join_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms join_assoc
/-- info: 'IR06.join_empty_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_empty_left
/-- info: 'IR06.join_empty_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_empty_right
/-- info: 'IR06.summarize_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms summarize_normalized
/-- info: 'IR06.summarize_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms summarize_append
/-- info: 'IR06.step_eq_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_eq_join
/-- info: 'IR06.join_normalized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms join_normalized
/-- info: 'IR06.foldl_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldl_step
/-- info: 'IR06.finalize_summarize_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finalize_summarize_eq_ref
/-- info: 'IR06.finalize_join_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finalize_join_eq_ref
/-- info: 'IR06.step_wraps_at_base' does not depend on any axioms -/
#guard_msgs in #print axioms step_wraps_at_base
/-- info: 'IR06.kat_empty' does not depend on any axioms -/
#guard_msgs in #print axioms kat_empty
/-- info: 'IR06.kat_wikipedia' does not depend on any axioms -/
#guard_msgs in #print axioms kat_wikipedia
/-- info: 'IR06.join_not_comm' does not depend on any axioms -/
#guard_msgs in #print axioms join_not_comm
/-- info: 'IR06.join_not_comm_finalized' does not depend on any axioms -/
#guard_msgs in #print axioms join_not_comm_finalized
/-- info: 'IR06.delayed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delayed_bound
/-- info: 'IR06.nmax_5552_no_u32_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nmax_5552_no_u32_overflow
/-- info: 'IR06.delayed_replicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delayed_replicate
/-- info: 'IR06.nmax_5552_worst_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nmax_5552_worst_case
/-- info: 'IR06.nmax_5553_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nmax_5553_overflows

end IR06
