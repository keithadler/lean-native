import LeanNative.Roadmap.Loop.DivisorPar
import LeanNative.Roadmap.Loop.SieveProof
import LeanNative.Roadmap.Loop.WrapStage

/-!
# The divisor sum on several threads: the obligation

`divisorS` computes the root of the odd part, folds the blocks on `W` threads if the root is at least
`payFrom W`, and otherwise calls `sieveK`. Both ways give the answer of the user's program, for every word.
-/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo
open _root_.DivisorSum
local notation "c64" => LeanNative.Loop.Demo.c64

/-- The root from which `W` threads pay. Measured on a Zen 5 with glibc 2.39 against `sieveK` (`experiments/sieve`):
the two are equal at a root of about 0.9, 1.15 and 2.1 million for 2, 4 and 8 threads, because each call creates its
threads. The limit is a little above. No theorem depends on it. -/
def payFrom (W : Nat) : Nat := max 1250000 (W * 300000)

def divisorS : Stage where
  name := "k1s_divisor_sum"
  whole := sieveK
  pre := rootK
  par := sievesP
  go W := .cmp .ule (c64 (payFrom W)) (v64 1)
  post := scaleK

/-! ## The terms

Every sum is over the odd candidates `2 * c + 1`, with the term 0 from the `B`-th on. -/

def cterm (M B c : Nat) : Nat := if c < B then both M (2 * c + 1) else 0

/-- The terms of `L` candidates from the `c`-th on. -/
def run (M B L c : Nat) : Nat := sum L fun j => cterm M B (c + j)

theorem sum_tile (f : Nat → Nat) (m : Nat) : ∀ n, sum (n * m) f = sum n fun k => sum m fun j => f (k * m + j)
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by rw [Nat.succ_mul, sum_append, sum_tile f m n]; rfl

theorem sum_swap (f : Nat → Nat → Nat) (m : Nat) : ∀ n,
    sum n (fun i => sum m fun j => f i j) = sum m fun j => sum n fun i => f i j
  | 0 => (sum_zero fun _ _ => rfl).symm
  | n + 1 => by simp only [sum]; rw [sum_swap f m n, ← sum_add]

/-- The candidates between two bounds that stop at `B`. -/
theorem bounds_eq (M B L c : Nat) :
    let a := if c < B then c else B
    let b := if a + L < B then a + L else B
    a ≤ b ∧ b ≤ B ∧ sum (b - a) (fun j => both M (2 * (a + j) + 1)) = run M B L c := by
  intro a b
  by_cases h : c < B
  · have ea : a = c := ite_eq_left h
    have hb : c ≤ b ∧ b ≤ B ∧ b - c ≤ L ∧ (b - c < L → b = B) := by
      show c ≤ (if a + L < B then a + L else B) ∧ _
      simp only [b]; rw [ea]; split <;> omega
    clear_value a b
    subst ea
    refine ⟨hb.1, hb.2.1, ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, L = (b - a) + n := ⟨L - (b - a), by omega⟩
    unfold run
    rw [hn, sum_append, sum_zero (f := fun i => cterm M B (a + ((b - a) + i))) fun i hi =>
      ite_eq_right (by omega), Nat.add_zero]
    exact sum_congr fun j hj => (ite_eq_left (by omega)).symm
  · have ea : a = B := ite_eq_right h
    have eb : b = B := by simp only [b]; rw [ea]; split <;> omega
    refine ⟨by omega, by omega, ?_⟩
    rw [ea, eb, Nat.sub_self]
    exact (sum_zero fun j _ => ite_eq_right (by omega)).symm

theorem sum_cterm {M r : Nat} (hodd : M = 0 ∨ M % 2 = 1) (hr : r * r ≤ M) : ∀ k, k ≤ (r + 1) / 2 →
    sum k (cterm M ((r + 1) / 2)) = part M (2 * k)
  | 0, _ => by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · rfl
    · rw [Nat.mul_zero, part_zero h]; rfl
  | k + 1, hk => by
    have hle : 2 * k + 1 ≤ r := by omega
    have hsq := Nat.le_trans (Nat.mul_le_mul hle hle) hr
    have h0 : 0 < (2 * k + 1) * (2 * k + 1) := Nat.mul_pos (by omega) (by omega)
    rw [sum, sum_cterm hodd hr k (by omega), part_two (by omega) hsq]
    exact congrArg _ (ite_eq_left (by omega))

/-- All candidates, and any number of zeros after them. -/
theorem sum_all {M r N : Nat} (hodd : M = 0 ∨ M % 2 = 1) (hr : r * r ≤ M) (hhi : M < (r + 1) * (r + 1))
    (hN : (r + 1) / 2 ≤ N) : sum N (cterm M ((r + 1) / 2)) = sigma M := by
  obtain ⟨n, rfl⟩ : ∃ n, N = (r + 1) / 2 + n := ⟨N - (r + 1) / 2, by omega⟩
  rw [sum_append, sum_zero (f := fun i => cterm M ((r + 1) / 2) ((r + 1) / 2 + i)) fun i _ =>
    ite_eq_right (by omega), Nat.add_zero, sum_cterm hodd hr _ (Nat.le_refl _),
    part_all (Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul (by omega) (by omega)))]

/-- What round `i` adds, for `R` rounds. -/
def share (M B R i : Nat) : Nat :=
  if M < 2 ^ blockLimit then sum stripes fun s => run M B 64 ((i + s * R) * 64)
  else run M B (64 * stripes) (i * (64 * stripes))

/-- **The stripes** and the runs both take every candidate once. -/
theorem sum_share (M B R : Nat) : sum R (share M B R) = sum (R * (64 * stripes)) (cterm M B) := by
  unfold share
  by_cases h : M < 2 ^ blockLimit
  · simp only [ite_eq_left h]
    rw [sum_swap, show R * (64 * stripes) = stripes * R * 64 by simp only [stripes]; omega, sum_tile _ 64,
      sum_tile _ R]
    exact sum_congr fun s _ => sum_congr fun i _ => by rw [Nat.add_comm i]; rfl
  · simp only [ite_eq_right h]
    rw [sum_tile]; rfl

/-! ## The statements of a round -/

theorem pairStepP_exec (inp : Nat → ByteArray) (t : St) {k M : Nat}
    (hk : (t.vars.get (.i64, 11)).toNat = k) (hm : (t.vars.get (.i64, 20)).toNat = M)
    (hd : 2 * k + 1 < 2 ^ 32) :
    (pairStepP.exec inp t).ok = t.ok ∧ (pairStepP.exec inp t).vars.get (.i64, 25) =
      (show BitVec 64 from t.vars.get (.i64, 25)) + BitVec.ofNat 64 (both M (2 * k + 1)) := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp pairStepP (by decide) t
  refine ⟨h2, ?_⟩
  rw [h1]
  generalize t.vars.get = r at hk hm ⊢
  let i : BitVec 64 := r (.i64, 11)
  let m : BitVec 64 := r (.i64, 20)
  have hk : i.toNat = k := hk
  have hm : m.toNat = M := hm
  let d := i + i + 1#64
  let q := m * inv d
  have hd' : d.toNat = 2 * k + 1 := by
    show ((i + i) + 1#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, hk]
    show ((k + k) % 2 ^ 64 + 1) % 2 ^ 64 = _
    omega
  have hinv := mul_inv (d := d) (by omega)
  obtain ⟨q1, q2⟩ := quotient (m := m) (q := q) hinv rfl (by omega)
  let c := (((q >>> 32) * (d &&& 4294967295#64) +
    ((q &&& 4294967295#64) * (d &&& 4294967295#64)) >>> 32) >>> 32 == 0#64)
  have e : pairStepP.regs r (.i64, 25) = (show BitVec 64 from r (.i64, 25)) + if truth (BitVec.ofBool c) then
      d + (if truth (BitVec.ofBool (q == d)) then 0#64 else q) else 0#64 := rfl
  have hc : c = decide (2 * k + 1 ∣ M) :=
    (test_eq (by omega)).trans (decide_eq_decide.2 (by rw [← hd', ← hm]; exact q1))
  rw [e, truth_ofBool, truth_ofBool, hc]
  congr 1
  unfold both
  by_cases h : 2 * k + 1 ∣ M
  · have hq : M / (2 * k + 1) = q.toNat := by rw [← hd', ← hm]; exact (q2 (by rwa [hd', hm])).symm
    rw [ite_eq_left (decide_eq_true h), ite_eq_left h, hq, ← hd']
    exact pair_eq d q
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]

/-- The exact steps from `a` to `b`. -/
theorem stepsP_ok {inp : Nat → ByteArray} {s : St} {M a b : Nat} (ok : s.ok = true)
    (hm : (s.vars.get (.i64, 20)).toNat = M) (h13 : (s.vars.get (.i64, 13)).toNat = a)
    (h38 : (s.vars.get (.i64, 38)).toNat = b) (hb : b ≤ 2 ^ 31) :
    (stepsP.exec inp s).ok = true ∧ (stepsP.exec inp s).vars.get (.i64, 25) =
      (show BitVec 64 from s.vars.get (.i64, 25)) +
        BitVec.ofNat 64 (sum (b - a) fun j => both M (2 * (a + j) + 1)) := by
  have key := for_rule (inp := inp) (x := 11) (step := c64 1) (body := pairStepP) (s := s)
    (fun k t => t.vars.get (.i64, 25) = (show BitVec 64 from s.vars.get (.i64, 25)) +
      BitVec.ofNat 64 (sum k fun j => both M (2 * (a + j) + 1)))
    (.var h13) (.var h38) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t c h => (setVar_ne t c (by simp)).trans h) (BitVec.add_zero _).symm ?_
  · rwa [trip_from] at key
  · intro k t hk P ht A h11
    rw [Nat.mul_one] at hk h11
    obtain ⟨r1, r2⟩ := pairStepP_exec inp t h11
      ((congrArg _ (A.vars _ (by simp) (by decide))).trans hm) (by omega)
    refine ⟨r1.trans ht, r2.trans ?_⟩
    rw [P, sum, BitVec.ofNat_add, BitVec.add_assoc]

theorem limitP_exec (inp : Nat → ByteArray) (s : St) {M a : Nat}
    (h1 : (s.vars.get (.i64, 20)).toNat = M) (h13 : (s.vars.get (.i64, 13)).toNat = a)
    (ha : 2 * a + 1 < 2 ^ 64) :
    let t := limitP.exec inp s
    t.ok = s.ok ∧ (t.vars.get (.i64, 15)).toNat = M / (2 * a + 1) ∧
      (t.vars.get (.int .i32, 24)).toNat = M / (2 * a + 1) % 2 ^ 32 ∧
      t.vars.get (.int .i32, 25) = 0#32 ∧
      t.vars.get (.int .i32, 26) = BitVec.ofNat 32 (2 * a + 1) := by
  obtain ⟨g, ok, _⟩ := exec_straight inp limitP (by decide) s
  dsimp only
  rw [g]
  generalize s.vars.get = r at *
  let m : BitVec 64 := r (.i64, 20)
  let A : BitVec 64 := r (.i64, 13)
  have hm : m.toNat = M := h1
  have hA : A.toNat = a := h13
  have hd : (A + A + 1#64).toNat = 2 * a + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hA]
    show ((a + a) % 2 ^ 64 + 1) % 2 ^ 64 = _
    omega
  have hq : (m / (A + A + 1#64)).toNat = M / (2 * a + 1) := by rw [BitVec.toNat_udiv, hd, hm]
  refine ⟨ok, hq, ?_, rfl, ?_⟩
  · show ((m / (A + A + 1#64)).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, hq]
  · show (A + A + 1#64).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hd, BitVec.toNat_ofNat]

/-- **The sieve of a block.** If variable 25 is 0 after it, the block has no divisor. -/
theorem sieveP_ok {inp : Nat → ByteArray} {s : St} {M a : Nat} (ok : s.ok = true)
    (h1 : (s.vars.get (.i64, 20)).toNat = M) (h13 : (s.vars.get (.i64, 13)).toNat = a)
    (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M) (ha : 2 * a + 1 < 2 ^ 64) :
    let t := sieveP.exec inp s
    t.ok = true ∧
      (t.vars.get (.int .i32, 25) = 0#32 → ∀ j, j < 64 → ¬ 2 * (a + j) + 1 ∣ M) := by
  obtain ⟨ok1, -, l24, -, l26⟩ := limitP_exec inp s h1 h13 ha
  have l23 := (exec_vars inp limitP (v := (.int .i32, 23)) (by decide) s).trans h23
  have hc : truth ((Exp.cmp .ult (lshr (v64 20) sieveShift) (v64 13 + v64 13)).eval s.vars) =
      decide (M / 2 ^ sieveShift < a + a) :=
    EvN.ult ((EvN.var h1).lshr (by decide)) ((EvN.var h13).add (.var h13) (by omega))
  dsimp only
  unfold sieveP
  rw [exec_ite hc]
  by_cases h : M / 2 ^ sieveShift < a + a
  · rw [ite_eq_left h]
    show (sieveLoop.exec inp (limitP.exec inp s)).ok = true ∧ _
    rw [Nat.mod_eq_of_lt (below (by decide) (show M / 2 ^ sieveShift < 2 * a + 1 by omega))] at l24
    obtain ⟨r1, r2⟩ := sieveLoop_ok (inp := inp) (s := limitP.exec inp s) (M := M) (a := a)
      (ok1.trans ok) l23 l26 l24
    exact ⟨r1, fun h0 j hj hd => r2 h0 j hj (passes_block (by omega) (by omega) (by omega) hd)⟩
  · rw [ite_eq_right h]
    refine ⟨ok, fun h0 => ?_⟩
    have h1 : ((set32 25 (c32 1)).exec inp s).vars.get (.int .i32, 25) = 1#32 := Env.get_set_same ..
    exact absurd (h1.symm.trans h0) (by decide : ¬ (1#32 : BitVec 32) = 0#32)

theorem upTo_eval {e : Env} {a : Exp .i64} {c B : Nat} (ha : EvN e a c) (h : EvN e (v64 12) B) :
    EvN e (upTo a) (if c < B then c else B) := .sel (EvN.ult ha h) ha h

theorem range_ok (inp : Nat → ByteArray) (s : St) {a : Exp .i64} {c B L : Nat} (ha : EvN s.vars a c)
    (h12 : (s.vars.get (.i64, 12)).toNat = B) (hB : B + L < 2 ^ 64) :
    let t := (range a L).exec inp s
    let a' := if c < B then c else B
    t.ok = s.ok ∧ (t.vars.get (.i64, 13)).toNat = a' ∧
      (t.vars.get (.i64, 38)).toNat = (if a' + L < B then a' + L else B) := by
  intro t a'
  let s1 := s.setVar (.i64, 13) ((upTo a).eval s.vars)
  have g13 : (s1.vars.get (.i64, 13)).toNat = a' :=
    (congrArg BitVec.toNat (setVar_same s (.i64, 13) _)).trans (upTo_eval ha (.var h12))
  have g12 : (s1.vars.get (.i64, 12)).toNat = B := (congrArg _ (setVar_ne s _ (by simp))).trans h12
  have le : a' ≤ B := by simp only [a']; split <;> omega
  refine ⟨rfl, (congrArg _ (setVar_ne s1 _ (by simp))).trans g13, ?_⟩
  exact (congrArg BitVec.toNat (setVar_same s1 (.i64, 38) _)).trans
    (upTo_eval ((EvN.var g13).add (.lit L (by omega)) (by omega)) (.var g12))

/-- One block: the sieve, and the exact steps if it does not exclude them. -/
theorem blockP_ok {inp : Nat → ByteArray} {s : St} {M B c : Nat} (ok : s.ok = true)
    (h20 : (s.vars.get (.i64, 20)).toNat = M) (h23 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M)
    (h13 : (s.vars.get (.i64, 13)).toNat = if c < B then c else B)
    (h38 : (s.vars.get (.i64, 38)).toNat =
      if (if c < B then c else B) + 64 < B then (if c < B then c else B) + 64 else B) (hB : B ≤ 2 ^ 31) :
    (blockP.exec inp s).ok = true ∧ (blockP.exec inp s).vars.get (.i64, 25) =
      (show BitVec 64 from s.vars.get (.i64, 25)) + BitVec.ofNat 64 (run M B 64 c) := by
  obtain ⟨e1, e2, e3⟩ := bounds_eq M B 64 c
  have le : (if c < B then c else B) ≤ B := by split <;> omega
  obtain ⟨ok1, none⟩ := sieveP_ok (inp := inp) ok h20 h13 h23 (by omega)
  have k : ∀ i, i ∈ [13, 20, 25, 38] → (sieveP.exec inp s).vars.get (.i64, i) =
      s.vars.get (.i64, i) := fun i hi => exec_vars inp sieveP (by revert i; decide) s
  show ((Stmt.ite (.cmp .eq (v32 25) (c32 0)) .skip stepsP).exec inp
    (sieveP.exec inp s)).ok = true ∧ ((Stmt.ite (.cmp .eq (v32 25) (c32 0)) .skip
      stepsP).exec inp (sieveP.exec inp s)).vars.get (.i64, 25) = _
  dsimp only at ok1 none
  generalize sieveP.exec inp s = t at *
  have hc : truth ((Exp.cmp .eq (v32 25) (c32 0)).eval t.vars) =
      decide ((show BitVec 32 from t.vars.get (.int .i32, 25)) = 0#32) := truth_ofBool _
  rw [exec_ite hc, ← k 25 (by decide)]
  by_cases h : (show BitVec 32 from t.vars.get (.int .i32, 25)) = 0#32
  · rw [ite_eq_left h]
    refine ⟨ok1, ?_⟩
    have z : run M B 64 c = 0 := sum_zero fun j hj => by
      unfold cterm
      by_cases hcB : c < B
      · rw [ite_eq_left hcB] at none
        rw [both, ite_eq_right (none h j hj)]; exact ite_self _
      · exact ite_eq_right (by omega)
    rw [z]; exact (BitVec.add_zero _).symm
  · rw [ite_eq_right h, ← e3]
    exact stepsP_ok ok1 ((congrArg _ (k 20 (by decide))).trans h20)
      ((congrArg _ (k 13 (by decide))).trans h13) ((congrArg _ (k 38 (by decide))).trans h38) (by omega)

/-- What a round knows after `openP`. -/
structure Open (s : St) (M B R i : Nat) : Prop where
  m : (s.vars.get (.i64, 20)).toNat = M
  m32 : s.vars.get (.int .i32, 23) = BitVec.ofNat 32 M
  count : (s.vars.get (.i64, 12)).toNat = B
  stripe : (s.vars.get (.i64, 37)).toNat = R
  index : (s.vars.get (.i64, 4)).toNat = i
  zero : s.vars.get (.i64, 25) = 0#64

theorem sieved_ok {inp : Nat → ByteArray} {s : St} {M B R i : Nat} (ok : s.ok = true) (H : Open s M B R i)
    (hB : B ≤ 2 ^ 31) (hR : R ≤ 2 ^ 31) (hi : i < R) :
    (sieved.exec inp s).ok = true ∧ (sieved.exec inp s).vars.get (.i64, 25) =
      BitVec.ofNat 64 (sum stripes fun k => run M B 64 ((i + k * R) * 64)) := by
  have key := for_rule (inp := inp) (x := 36) (lo := c64 0) (hi := c64 stripes) (step := c64 1)
    (body := stripeStep) (s := s)
    (fun k t => t.vars.get (.i64, 25) = BitVec.ofNat 64 (sum k fun k => run M B 64 ((i + k * R) * 64)))
    (.lit 0 (by omega)) (.lit stripes (by decide)) (.lit 1 (by omega)) (by omega) (by decide) ok
    (fun k t c h => (setVar_ne t c (by simp)).trans h) H.zero ?_
  · rwa [trip_one] at key
  · intro k t hk P ht A h36
    rw [Nat.zero_add, Nat.mul_one] at hk h36
    have hkR : k * R ≤ 16 * 2 ^ 31 := Nat.mul_le_mul (Nat.le_of_lt hk) hR
    have g4 := (congrArg BitVec.toNat (A.vars (.i64, 4) (by simp) (by decide))).trans H.index
    have g37 := (congrArg BitVec.toNat (A.vars (.i64, 37) (by simp) (by decide))).trans H.stripe
    have g12 := (congrArg BitVec.toNat (A.vars (.i64, 12) (by simp) (by decide))).trans H.count
    have ev : EvN t.vars ((v64 4 + v64 36 * v64 37) * c64 64) ((i + k * R) * 64) :=
      ((EvN.var g4).add ((EvN.var h36).mul (.var g37) (by omega)) (by omega)).mul (.lit 64 (by omega)) (by omega)
    obtain ⟨r1, r2, r3⟩ := range_ok inp t (L := 64) ev g12 (by omega)
    have f : ∀ v : Var, v ∈ [((.i64, 20) : Var), (.i64, 25), (.int .i32, 23)] →
        ((range ((v64 4 + v64 36 * v64 37) * c64 64) 64).exec inp t).vars.get v = t.vars.get v :=
      fun v hv => exec_vars inp _ (by revert v; decide) t
    obtain ⟨q1, q2⟩ := blockP_ok (inp := inp) (r1.trans ht)
      ((congrArg _ ((f (.i64, 20) (by decide)).trans (A.vars (.i64, 20) (by simp) (by decide)))).trans H.m)
      ((f (.int .i32, 23) (by decide)).trans ((A.vars (.int .i32, 23) (by simp) (by decide)).trans H.m32))
      r2 r3 hB
    refine ⟨q1, q2.trans ?_⟩
    rw [f (.i64, 25) (by decide), P, sum, BitVec.ofNat_add]

theorem exactRun_ok {inp : Nat → ByteArray} {s : St} {M B R i : Nat} (ok : s.ok = true) (H : Open s M B R i)
    (hB : B ≤ 2 ^ 31) (hi : i < 2 ^ 32) :
    (exactRun.exec inp s).ok = true ∧ (exactRun.exec inp s).vars.get (.i64, 25) =
      BitVec.ofNat 64 (run M B (64 * stripes) (i * (64 * stripes))) := by
  have e : 64 * stripes = 1024 := rfl
  have ev : EvN s.vars (v64 4 * c64 (64 * stripes)) (i * (64 * stripes)) :=
    (EvN.var H.index).mul (.lit _ (by decide)) (by rw [e]; omega)
  obtain ⟨r1, r2, r3⟩ := range_ok inp s (L := 64 * stripes) ev H.count (by omega)
  have f : ∀ i, i ∈ [20, 25] → ((range (v64 4 * c64 (64 * stripes)) (64 * stripes)).exec inp s).vars.get (.i64, i) =
      s.vars.get (.i64, i) := fun i hi => exec_vars inp _ (by revert i; decide) s
  obtain ⟨e1, e2, e3⟩ := bounds_eq M B (64 * stripes) (i * (64 * stripes))
  obtain ⟨q1, q2⟩ := stepsP_ok (inp := inp) (r1.trans ok) ((congrArg _ (f 20 (by decide))).trans H.m) r2 r3
    (by omega)
  refine ⟨q1, q2.trans ?_⟩
  rw [f 25 (by decide), H.zero, e3]; exact BitVec.zero_add _

/-! ## One round -/

/-- The number of rounds for the root `r`. -/
def roundsOf (r : Nat) : Nat := ((r + 1) / 2 + 1023) / 1024

theorem stripeP_toNat {w : BitVec 64} {r : Nat} (h : w.toNat = r) (hr : r < 2 ^ 32) :
    (((w + 1#64) >>> 1 + 1023#64) >>> 10).toNat = roundsOf r := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, h,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show ((r + 1) % 2 ^ 64 / 2 ^ 1 + 1023) % 2 ^ 64 / 2 ^ 10 = ((r + 1) / 2 + 1023) / 1024
  omega

theorem openP_ok (inp : Nat → ByteArray) (t : St) {n w : BitVec 64} {i M r : Nat}
    (h0 : t.vars.get (.i64, 0) = n) (h1 : t.vars.get (.i64, 1) = w) (hk : (t.vars.get (.i64, 4)).toNat = i)
    (hm : (n / (n &&& (0#64 - n))).toNat = M) (hw : w.toNat = r) (hr : r < 2 ^ 32) :
    (openP.exec inp t).ok = t.ok ∧ Open (openP.exec inp t) M ((r + 1) / 2) (roundsOf r) i := by
  obtain ⟨g, ok, _⟩ := exec_straight inp openP (by decide) t
  subst h0 h1
  refine ⟨ok, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g]
  · exact hm
  · let v : BitVec 64 := t.vars.get (.i64, 0)
    show BitVec.setWidth 32 (v / (v &&& (0#64 - v))) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hm]
  · show (((show BitVec 64 from t.vars.get (.i64, 1)) + 1#64) >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hw, Nat.shiftRight_eq_div_pow]
    show (r + 1) % 2 ^ 64 / 2 ^ 1 = _
    omega
  · exact stripeP_toNat hw hr
  · exact hk
  · rfl

/-- The arguments of the rounds. -/
abbrev args (n w : BitVec 64) : List Arg := [.word .i64 n, .word .i64 w]

theorem round_ok {n w : BitVec 64} {M r i : Nat} (hm : (n / (n &&& (0#64 - n))).toNat = M) (hw : w.toNat = r)
    (hr : r < 2 ^ 32) (hi : i < roundsOf r) : (sievesP.after 0 (args n w) i).ok = true ∧
      sievesP.value [v64 25] (args n w) i = [BitVec.ofNat 64 (share M ((r + 1) / 2) (roundsOf r) i)] := by
  have hR : roundsOf r ≤ 2 ^ 31 := by unfold roundsOf; omega
  obtain ⟨ok, H⟩ := openP_ok (inputBuf (args n w)) (sievesP.before 0 (args n w) i) (n := n) (w := w) (i := i)
    rfl rfl (by
      show (BitVec.ofNat 64 i).toNat = i
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hm hw hr
  have ok := ok.trans rfl
  suffices h : ((Stmt.ite (.cmp .ult (v64 20) (c64 (2 ^ blockLimit))) sieved exactRun).exec (inputBuf (args n w))
      (openP.exec (inputBuf (args n w)) (sievesP.before 0 (args n w) i))).ok = true ∧
    ((Stmt.ite (.cmp .ult (v64 20) (c64 (2 ^ blockLimit))) sieved exactRun).exec (inputBuf (args n w))
      (openP.exec (inputBuf (args n w)) (sievesP.before 0 (args n w) i))).vars.get (.i64, 25) =
        BitVec.ofNat 64 (share M ((r + 1) / 2) (roundsOf r) i) from ⟨h.1, congrArg (· :: []) h.2⟩
  generalize openP.exec _ _ = s at *
  have hc : truth ((Exp.cmp .ult (v64 20) (c64 (2 ^ blockLimit))).eval s.vars) =
      decide (M < 2 ^ blockLimit) := EvN.ult (.var H.m) (.lit _ (by decide))
  rw [exec_ite hc]
  unfold share
  by_cases h : M < 2 ^ blockLimit
  · rw [ite_eq_left h, ite_eq_left h]; exact sieved_ok ok H (by omega) hR hi
  · rw [ite_eq_right h, ite_eq_right h]; exact exactRun_ok ok H (by omega) (by omega)

/-! ## The fold -/

theorem fold_share {n w : BitVec 64} {M r : Nat} (hm : (n / (n &&& (0#64 - n))).toNat = M) (hw : w.toNat = r)
    (hr : r < 2 ^ 32) : ∀ k, k ≤ roundsOf r → sievesP.foldW [0] [v64 25] [v64 5 + v64 6] (args n w) 0 k =
      [BitVec.ofNat 64 (sum k (share M ((r + 1) / 2) (roundsOf r)))]
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := fold_share hm hw hr k (by omega)
    unfold Par.foldW at ih ⊢
    rw [Nat.sub_zero] at ih ⊢
    rw [List.range'_1_concat, List.map_append, List.foldl_append, ih, Nat.zero_add]
    show sievesP.joinW _ _ (sievesP.value _ _ k) = _
    rw [(round_ok hm hw hr (by omega)).2, sum, BitVec.ofNat_add]
    rfl

/-- **The rounds as one loop** give the divisor sum of the odd part. -/
theorem sieves_seq {n w : BitVec 64} {M r : Nat} (hm : (n / (n &&& (0#64 - n))).toNat = M)
    (hodd : M = 0 ∨ M % 2 = 1) (h : w.toNat = r) (hr : r < 2 ^ 32) (hlo : r * r ≤ M)
    (hhi : M < (r + 1) * (r + 1)) : sievesP.seq.inBounds (args n w) = true ∧
      sievesP.seq.denote (args n w) = .buf (enc [BitVec.ofNat 64 (sigma M)]) := by
  have f := Par.seq_fold (P := sievesP) (xs := args n w) rfl (by decide +kernel) rfl
  have e : sievesP.rounds (args n w) = roundsOf r := stripeP_toNat h hr
  rw [e] at f
  refine ⟨f.ok.mpr fun j _ hj => (round_ok hm h hr hj).1, f.res.trans ?_⟩
  rw [fold_share hm h hr _ (Nat.le_refl _), sum_share, sum_all hodd hlo hhi]
  show (r + 1) / 2 ≤ ((r + 1) / 2 + 1023) / 1024 * 1024
  omega

/-! ## Before and after -/

theorem rootK_ok (n : BitVec 64) : rootK.inBounds [.word .i64 n] = true ∧
    ∃ w : BitVec 64, rootK.denote [.word .i64 n] = .word .i64 w ∧ w.toNat < 2 ^ 32 ∧
      w.toNat * w.toNat ≤ (n / (n &&& (0#64 - n))).toNat ∧
      (n / (n &&& (0#64 - n))).toNat < (w.toNat + 1) * (w.toNat + 1) := by
  let s := rootK.start [.word .i64 n]
  let inp := inputBuf [.word .i64 n]
  obtain ⟨ok1, f1, f2, f3, f4, f5⟩ := headS_ok inp s (n := n) rfl rfl
  obtain ⟨ok2, r, r1, r2, r3, r4⟩ := rootS_ok (inp := inp) (s := headS.exec inp s) (ok1.trans rfl) rfl f3 f4
  subst r1
  rw [f1] at r3 r4
  exact ⟨ok2, _, rfl, r2, r3, r4⟩

theorem scaleK_ok (n w x : BitVec 64) : scaleK.inBounds [.word .i64 n, .word .i64 w, .bytes (enc [x])] = true ∧
    scaleK.denote [.word .i64 n, .word .i64 w, .bytes (enc [x])] =
      .word .i64 (x * ((n &&& (0#64 - n)) + (n &&& (0#64 - n)) - 1#64)) := by
  have hs : (enc [x]).size = 8 := size_enc [x]
  have hx : BitVec.ofNat 64 (readLE (enc [x]) 0 8) = x := (List.cons.inj (readWords_enc [x])).1
  constructor
  · show (true && decide (0 + 8 ≤ (enc [x]).size)) = true
    rw [hs]; rfl
  · show Res.word .i64 (BitVec.ofNat 64 (readLE (enc [x]) 0 8) *
      ((n &&& (0#64 - n)) + (n &&& (0#64 - n)) - 1#64)) = _
    rw [hx]

/-- **The obligation**, for every word and every number of chunks. -/
theorem divisor_fits (W : Nat) (n : UInt64) : divisorS.Fits W [.word .i64 n.toBitVec] := by
  obtain ⟨d1, d2⟩ := sieve_denote n
  obtain ⟨p1, w, p2, p3, p4, p5⟩ := rootK_ok n.toBitVec
  obtain ⟨M, m1, m2, m3⟩ := split_ok n.toBitVec
  refine ⟨d1, p1, fun w' hw _ => ?_⟩
  obtain rfl : w = w' := by
    have := p2.symm.trans hw
    injection this
  rw [m1] at p4 p5
  obtain ⟨q1, q2⟩ := sieves_seq (n := n.toBitVec) (w := w) m1 m2 rfl p3 p4 p5
  refine ⟨q1, ⟨_, Splits.of_assoc (add_assoc1 fun _ _ => rfl) rfl (fun _ _ => rfl) _ (fun _ => rfl) _⟩,
    fun B hB => ?_⟩
  obtain rfl : enc [BitVec.ofNat 64 (sigma M)] = B := by
    have := q2.symm.trans hB
    injection this
  obtain ⟨s1, s2⟩ := scaleK_ok n.toBitVec w (BitVec.ofNat 64 (sigma M))
  refine ⟨s1, s2.trans ?_⟩
  rw [m3, answer_eq]
  exact d2.symm

end LeanNative.Loop.Divisor
