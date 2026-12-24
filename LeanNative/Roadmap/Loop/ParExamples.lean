import LeanNative.Roadmap.Loop.ParSource
import LeanNative.Roadmap.Loop.ParDemos

/-! # The source theorem on the demos: every premise is met by concrete inputs -/

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR

attribute [local irreducible] readLE

/-! ## Sums -/

theorem length_one {l : List (BitVec 64)} (h : l.length = 1) : ∃ x, l = [x] := by
  match l, h with
  | [x], _ => exact ⟨x, rfl⟩

theorem add_assoc1 {J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)}
    (h : ∀ x y, J [x] [y] = [x + y]) : Assoc 1 J [0] := by
  refine ⟨fun a b c ha hb hc => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨x, rfl⟩ := length_one ha; obtain ⟨y, rfl⟩ := length_one hb
    obtain ⟨z, rfl⟩ := length_one hc
    rw [h, h, h, h, BitVec.add_assoc]
  · obtain ⟨x, rfl⟩ := length_one ha; rw [h]; exact congrArg (· :: []) (BitVec.zero_add x)
  · obtain ⟨x, rfl⟩ := length_one ha; rw [h]; exact congrArg (· :: []) (BitVec.add_zero x)

/-- Sum of squares: any number of rounds, any number of threads; addition wraps. -/
theorem sumSquares_par (n : BitVec 64) {W : Nat} (h0 : 0 < W) (h1 : W * 8 < 2 ^ 63) :
    sumSquaresP.parDenote W [.word .i64 n] = sumSquaresP.seq.denote [.word .i64 n] :=
  Par.reduce_par rfl (by decide +kernel) rfl
    (Splits.of_assoc (add_assoc1 fun _ _ => rfl) rfl (fun _ _ => rfl) _ (fun _ => rfl) _) h0 h1

theorem sumWords_par (b : ByteArray) {W : Nat} (h0 : 0 < W) (h1 : W * 8 < 2 ^ 63) :
    sumWordsP.parDenote W [.bytes b] = sumWordsP.seq.denote [.bytes b] :=
  Par.reduce_par rfl (by decide +kernel) rfl
    (Splits.of_assoc (add_assoc1 fun _ _ => rfl) rfl (fun _ _ => rfl) _ (fun _ => rfl) _) h0 h1

/-! ## The four-word summary of max_subarray

With sums that wrap the join is not associative, so the theorem needs that no sum of the input can
leave the range. The summaries are then those over `Int`. -/

/-- Sum, best prefix, best suffix, best run. -/
structure Sm where
  s : Int
  p : Int
  q : Int
  b : Int
  deriving DecidableEq

namespace Sm

def join (x y : Sm) : Sm :=
  ⟨x.s + y.s, max x.p (x.s + y.p), max y.q (x.q + y.s), max (max x.b y.b) (x.q + y.p)⟩

def unit : Sm := ⟨0, -(2 ^ 62), -(2 ^ 62), -(2 ^ 62)⟩
def one (x : Int) : Sm := ⟨x, x, x, x⟩

/-- Of no round, or with all four numbers at most `m` in size. -/
def In (m : Int) (x : Sm) : Prop :=
  x = unit ∨ (-m ≤ x.s ∧ x.s ≤ m ∧ -m ≤ x.p ∧ x.p ≤ m ∧ -m ≤ x.q ∧ x.q ≤ m ∧ -m ≤ x.b ∧ x.b ≤ m)

theorem join_assoc (x y z : Sm) : (x.join y).join z = x.join (y.join z) := by
  simp only [join, mk.injEq]; omega

theorem join_unit {m : Int} (hm : m ≤ 2 ^ 61) {x : Sm} (h : x.In m) : x.join unit = x := by
  rcases h with rfl | h
  · decide
  · cases x; simp only [join, unit, mk.injEq] at *; omega

theorem join_in {m k : Int} (hm : m + k ≤ 2 ^ 61) (h0 : 0 ≤ m) (h1 : 0 ≤ k) {x y : Sm} (h : x.In m)
    (h' : y.In k) : (x.join y).In (m + k) := by
  rcases h with rfl | h <;> rcases h' with rfl | h'
  · exact .inl (by decide)
  · refine .inr ?_; simp only [join, unit]; omega
  · refine .inr ?_; simp only [join, unit]; omega
  · refine .inr ?_; simp only [join]; omega

def words (x : Sm) : List (BitVec 64) :=
  [BitVec.ofInt 64 x.s, BitVec.ofInt 64 x.p, BitVec.ofInt 64 x.q, BitVec.ofInt 64 x.b]

def fold (f : Nat → Int) (l : List Nat) : Sm := (l.map fun i => one (f i)).foldl join unit

theorem fold_in {f : Nat → Int} {B : Nat} {l : List Nat} (h : ∀ i ∈ l, -(B : Int) ≤ f i ∧ f i ≤ B)
    (hl : l.length * B ≤ 2 ^ 61) : (fold f l).In (l.length * B : Nat) := by
  have : ∀ (l : List Nat) (x : Sm) (m : Nat), (∀ i ∈ l, -(B : Int) ≤ f i ∧ f i ≤ B) → x.In m →
      m + l.length * B ≤ 2 ^ 61 →
      ((l.map fun i => one (f i)).foldl join x).In (m + l.length * B : Nat) := by
    intro l
    induction l with
    | nil => intro x m _ hx _; simpa using hx
    | cons i l ih =>
      intro x m h hx hm
      rw [List.length_cons, Nat.succ_mul] at hm ⊢
      have hi := h i (List.mem_cons_self)
      have := ih (x.join (one (f i))) (m + B) (fun j hj => h j (List.mem_cons_of_mem _ hj))
        (by
          have := join_in (m := m) (k := B) (by omega) (by omega) (by omega) hx
            (y := one (f i)) (.inr (by simp only [one]; omega))
          rwa [← Int.natCast_add] at this) (by omega)
      rw [show m + (l.length * B + B) = m + B + l.length * B by omega]; exact this
  have := this l unit 0 h (.inl rfl) (by omega)
  rwa [Nat.zero_add] at this

theorem fold_append {f : Nat → Int} {B : Nat} {l r : List Nat}
    (h : ∀ i ∈ l, -(B : Int) ≤ f i ∧ f i ≤ B) (hl : l.length * B ≤ 2 ^ 61) :
    (fold f l).join (fold f r) = fold f (l ++ r) := by
  have key : ∀ (r : List Nat) (x y : Sm),
      x.join ((r.map fun i => one (f i)).foldl join y) =
        (r.map fun i => one (f i)).foldl join (x.join y) := by
    intro r
    induction r with
    | nil => intro x y; rfl
    | cons i r ih => intro x y; simp only [List.map_cons, List.foldl_cons]; rw [ih, join_assoc]
  unfold fold
  rw [key, List.map_append, List.foldl_append]
  have := join_unit (by exact_mod_cast hl) (fold_in h hl)
  unfold fold at this
  rw [this]

end Sm

theorem toInt_small {x : Int} (h1 : -(2 ^ 63) ≤ x) (h2 : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := BitVec.toInt_ofInt_eq_self (by decide) h1 h2

theorem maxE_eval (env : Env) {a b : Exp .i64} {x y : Int} (ha : a.eval env = BitVec.ofInt 64 x)
    (hb : b.eval env = BitVec.ofInt 64 y) (h1 : -(2 ^ 63) ≤ x) (h2 : x < 2 ^ 63)
    (h3 : -(2 ^ 63) ≤ y) (h4 : y < 2 ^ 63) :
    (maxE a b).eval env = BitVec.ofInt 64 (max x y) := by
  have : (maxE a b).eval env =
      if truth (BitVec.ofBool ((a.eval env).slt (b.eval env))) then b.eval env else a.eval env := rfl
  rw [this, ha, hb]
  have e : (BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y) = decide (x < y) := by
    rw [BitVec.slt, toInt_small h1 h2, toInt_small h3 h4]
  show (if truth (BitVec.ofBool ((BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y))) then
    BitVec.ofInt 64 y else BitVec.ofInt 64 x) = _
  rw [e]
  by_cases h : x < y
  · rw [decide_eq_true h, Int.max_eq_right (by omega)]; rfl
  · rw [decide_eq_false h, Int.max_eq_left (by omega)]; rfl

/-- The four words. -/
def maxJoin : List (Exp .i64) := [v64 4 + v64 8, maxE (v64 5) (v64 4 + v64 9),
  maxE (v64 10) (v64 6 + v64 8), maxE (maxE (v64 7) (v64 11)) (v64 6 + v64 9)]

theorem maxJoin_words {m k : Int} (hm : m ≤ 2 ^ 61) (hk : k ≤ 2 ^ 61) {x y : Sm} (hx : x.In m)
    (hy : y.In k) :
    maxSubarrayP.joinW maxJoin x.words y.words = (x.join y).words := by
  have bx : -(2 ^ 62) ≤ x.s ∧ x.s ≤ 2 ^ 61 ∧ -(2 ^ 62) ≤ x.p ∧ x.p ≤ 2 ^ 61 ∧ -(2 ^ 62) ≤ x.q ∧
      x.q ≤ 2 ^ 61 ∧ -(2 ^ 62) ≤ x.b ∧ x.b ≤ 2 ^ 61 := by
    rcases hx with rfl | h
    · decide
    · omega
  have b_y : -(2 ^ 62) ≤ y.s ∧ y.s ≤ 2 ^ 61 ∧ -(2 ^ 62) ≤ y.p ∧ y.p ≤ 2 ^ 61 ∧ -(2 ^ 62) ≤ y.q ∧
      y.q ≤ 2 ^ 61 ∧ -(2 ^ 62) ≤ y.b ∧ y.b ≤ 2 ^ 61 := by
    rcases hy with rfl | h
    · decide
    · omega
  generalize he : envOf 4 (x.words ++ y.words) = env
  have g4 : (v64 4).eval env = BitVec.ofInt 64 x.s := by rw [← he]; rfl
  have g5 : (v64 5).eval env = BitVec.ofInt 64 x.p := by rw [← he]; rfl
  have g6 : (v64 6).eval env = BitVec.ofInt 64 x.q := by rw [← he]; rfl
  have g7 : (v64 7).eval env = BitVec.ofInt 64 x.b := by rw [← he]; rfl
  have g8 : (v64 8).eval env = BitVec.ofInt 64 y.s := by rw [← he]; rfl
  have g9 : (v64 9).eval env = BitVec.ofInt 64 y.p := by rw [← he]; rfl
  have g10 : (v64 10).eval env = BitVec.ofInt 64 y.q := by rw [← he]; rfl
  have g11 : (v64 11).eval env = BitVec.ofInt 64 y.b := by rw [← he]; rfl
  have add : ∀ {a b : Exp .i64} {u v : Int}, a.eval env = BitVec.ofInt 64 u →
      b.eval env = BitVec.ofInt 64 v → (a + b).eval env = BitVec.ofInt 64 (u + v) := by
    intro a b u v h1 h2
    have : (a + b).eval env = a.eval env + b.eval env := rfl
    rw [this, h1, h2]; exact (BitVec.ofInt_add _ _).symm
  have : maxSubarrayP.joinW maxJoin x.words y.words = maxJoin.map (·.eval env) := by
    rw [← he]; rfl
  rw [this]
  simp only [maxJoin, List.map_cons, List.map_nil, Sm.words, Sm.join]
  rw [add g4 g8, maxE_eval env g5 (add g4 g9), maxE_eval env g10 (add g6 g8),
    maxE_eval env (maxE_eval env g7 g11 (by omega) (by omega) (by omega) (by omega)) (add g6 g9)]
  all_goals first | omega | rfl

/-- Word `i` of the array, signed. -/
def wordAt (b : ByteArray) (i : Nat) : Int := (BitVec.ofNat 64 (readLE b (8 * i) 8)).toInt

/-- The summaries of max_subarray split, if the words are at most `B` in size and
`rounds * B ≤ 2^61`. -/
theorem maxSubarray_splits (b : ByteArray) {B : Nat}
    (hB : ∀ i, i < b.size / 8 → -(B : Int) ≤ wordAt b i ∧ wordAt b i ≤ B)
    (hs : b.size / 8 * B ≤ 2 ^ 61) :
    ∃ S, Splits (maxSubarrayP.joinW maxJoin) [0, low, low, low]
      (maxSubarrayP.value [v64 20, v64 20, v64 20, v64 20] [.bytes b])
      (maxSubarrayP.rounds [.bytes b]) S := by
  have hn : maxSubarrayP.rounds [.bytes b] ≤ b.size / 8 := by
    have : maxSubarrayP.rounds [.bytes b] = b.size % 2 ^ 64 / 8 := by
      show ((BitVec.ofNat 64 b.size) >>> 3).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [this]; exact Nat.div_le_div_right (Nat.mod_le _ _)
  have hn' : maxSubarrayP.rounds [.bytes b] ≤ 2 ^ 61 := by
    have : maxSubarrayP.rounds [.bytes b] = b.size % 2 ^ 64 / 8 := by
      show ((BitVec.ofNat 64 b.size) >>> 3).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    omega
  obtain ⟨n, hN⟩ : ∃ n, n = maxSubarrayP.rounds [.bytes b] := ⟨_, rfl⟩
  rw [← hN] at hn hn'
  have hv : ∀ i, i < n → maxSubarrayP.value [v64 20, v64 20, v64 20, v64 20] [.bytes b] i =
      (Sm.one (wordAt b i)).words := by
    intro i hi
    have e : ((BitVec.ofNat 64 i) <<< 3).toNat = 8 * i := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have : maxSubarrayP.value [v64 20, v64 20, v64 20, v64 20] [.bytes b] i =
      List.replicate 4 (BitVec.ofNat 64 (readLE b ((BitVec.ofNat 64 i) <<< 3).toNat 8)) := rfl
    rw [this, e]
    simp only [Sm.one, Sm.words, wordAt, BitVec.ofInt_toInt]; rfl
  have rng : ∀ {i j : Nat}, j ≤ n → ∀ k ∈ List.range' i (j - i),
      -(B : Int) ≤ wordAt b k ∧ wordAt b k ≤ B := fun hj k hk =>
    hB k (by have := List.mem_range'_1.mp hk; omega)
  have len : ∀ {i j : Nat}, j ≤ n → (List.range' i (j - i)).length * B ≤ 2 ^ 61 := fun hj =>
    Nat.le_trans (Nat.mul_le_mul_right B (by rw [List.length_range']; omega)) hs
  have key : Splits (maxSubarrayP.joinW maxJoin) [0, low, low, low]
      (maxSubarrayP.value [v64 20, v64 20, v64 20, v64 20] [.bytes b]) n
      fun i j => (Sm.fold (wordAt b) (List.range' i (j - i))).words := by
    refine ⟨fun i _ => ?_, fun i j h1 h2 => ?_, fun i j k h1 h2 h3 => ?_⟩
    · rw [Nat.sub_self]; exact (by decide +kernel : Sm.unit.words = [0, low, low, low])
    · have hB1 : (B : Int) ≤ 2 ^ 61 := by
        have : 1 * B ≤ b.size / 8 * B := Nat.mul_le_mul_right B (by omega)
        omega
      have hj := hB j (by omega)
      rw [hv j h2, maxJoin_words (by exact_mod_cast len (by omega)) hB1
        (Sm.fold_in (rng (by omega)) (len (by omega))) (.inr (by simp only [Sm.one]; omega)),
        show j + 1 - i = (j - i) + 1 by omega, List.range'_1_concat, show i + (j - i) = j by omega]
      simp only [Sm.fold, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil]
    · rw [maxJoin_words (by exact_mod_cast len (by omega)) (by exact_mod_cast len h3)
        (Sm.fold_in (rng (by omega)) (len (by omega))) (Sm.fold_in (rng h3) (len h3)),
        Sm.fold_append (rng (by omega)) (len (by omega))]
      have := List.range'_append (s := i) (m := j - i) (n := k - j) (step := 1)
      rw [Nat.one_mul, show i + (j - i) = j by omega,
        show j - i + (k - j) = k - i by omega] at this
      rw [this]
  exact ⟨_, by rw [← hN]; exact key⟩

/-- max_subarray under the same premise. -/
theorem maxSubarray_par (b : ByteArray) {B : Nat}
    (hB : ∀ i, i < b.size / 8 → -(B : Int) ≤ wordAt b i ∧ wordAt b i ≤ B)
    (hs : b.size / 8 * B ≤ 2 ^ 61) {W : Nat} (h0 : 0 < W) (h1 : W * 32 < 2 ^ 63) :
    maxSubarrayP.parDenote W [.bytes b] = maxSubarrayP.seq.denote [.bytes b] := by
  obtain ⟨S, h⟩ := maxSubarray_splits b hB hs
  exact Par.reduce_par (P := maxSubarrayP) (join := maxJoin) rfl (by decide +kernel) rfl h h0 h1

/-- Words of 8 bytes, least byte first. -/
def ofWords (ws : List (BitVec 64)) : ByteArray := enc ws

/-- Two words `-2^63`: the sum leaves the range, and two threads give another answer than one loop.
The premise on the size of the words is needed. -/
theorem maxSubarray_wraps :
    maxSubarrayP.parDenote 2 [.bytes (ofWords [-(2 ^ 63), -(2 ^ 63)])] ≠
      maxSubarrayP.seq.denote [.bytes (ofWords [-(2 ^ 63), -(2 ^ 63)])] := by decide +kernel

/-- Five words, three threads: chunks of 2, 2 and 1 rounds. -/
theorem maxSubarray_five :
    maxSubarrayP.parDenote 3 [.bytes (ofWords [3, -4, 5, -1, 7])] =
      maxSubarrayP.seq.denote [.bytes (ofWords [3, -4, 5, -1, 7])] :=
  maxSubarray_par _ (B := 7) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

/-! ## Slices -/

theorem primes_par (n : BitVec 64) (hn : n.toNat < 2 ^ 63) {W : Nat} (h0 : 0 < W) :
    primesP.parDenote W [.word .i64 n] = primesP.seq.denote [.word .i64 n] :=
  Par.slices_par rfl (by decide +kernel) rfl (by rw [Nat.mul_one]; exact hn) h0

theorem scale_par (a b : ByteArray) (c : BitVec 64) (ha : a.size < 2 ^ 63) {W : Nat} (h0 : 0 < W) :
    scaleP.parDenote W [.bytes a, .bytes b, .word .i64 c] =
      scaleP.seq.denote [.bytes a, .bytes b, .word .i64 c] :=
  Par.slices_par (s := 8) rfl (by decide +kernel) rfl (by
    have : scaleP.rounds [.bytes a, .bytes b, .word .i64 c] = a.size % 2 ^ 64 / 8 := by
      show ((BitVec.ofNat 64 a.size) >>> 3).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [this]; omega) h0

/-- No round, fewer rounds than threads, uneven slices: the premises hold for all three. -/
theorem primes_sizes :
    primesP.parDenote 4 [.word .i64 0] = primesP.seq.denote [.word .i64 0] ∧
    primesP.parDenote 5 [.word .i64 2] = primesP.seq.denote [.word .i64 2] ∧
    primesP.parDenote 4 [.word .i64 10] = primesP.seq.denote [.word .i64 10] :=
  ⟨primes_par 0 (by decide) (by decide), primes_par 2 (by decide) (by decide),
    primes_par 10 (by decide) (by decide)⟩

/-- The values themselves, and all chunks in contract. -/
theorem par_values :
    primesP.parDenote 4 [.word .i64 10] = .buf ⟨#[0, 0, 1, 1, 0, 1, 0, 1, 0, 0]⟩ ∧
    sumSquaresP.parDenote 3 [.word .i64 5] = .buf (ofWords [30]) ∧
    maxSubarrayP.parDenote 3 [.bytes (ofWords [3, -4, 5, -1, 7])] = .buf (ofWords [10, 10, 11, 11]) ∧
    primesP.seq.inBounds [.word .i64 10] = true ∧
    maxSubarrayP.seq.inBounds [.bytes (ofWords [3, -4, 5, -1, 7])] = true := by decide +kernel

end LeanNative.Loop.Demo
