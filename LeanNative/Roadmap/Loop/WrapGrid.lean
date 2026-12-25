import LeanNative.Roadmap.Loop.CheckCall
import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Driver.LifeUser
import LeanNative.Roadmap.Loop.GridSource

/-!
# A step on a square grid, from the Lean function to the called function

The function has a `Nat` and a `ByteArray`. The kernel `KRules.binary` reads the grid first; the kernel
`Life.bands` is called if every byte is 0 or 1, the side is a multiple of 64 and the size fits.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Life (Accepts scratch bands)
open LeanNative.KRules (binary)
open E3 (tagged tagged_bit tagged_shr tagged_shl)

theorem grid_wraps (name old : String) (o : Bool) : (gridDesc name old o).Wraps bands :=
  ⟨rfl, rfl, by decide +kernel, rfl⟩

/-- `binary` is a kernel that only reads. -/
theorem binary_reads : binary.check = true ∧ binary.out.isInto = false ∧ binary.allocs = false ∧
    quietFn (lower binary) = true ∧ readsFn (lower binary) = true ∧ binary.params = [.bytes] ∧
    binary.out.ty = .int .i64 := by decide +kernel

theorem mod64 (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n &&& 63#64 == 0#64) = decide (64 ∣ n) := by
  have e : (BitVec.ofNat 64 n &&& 63#64).toNat = n % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    exact Nat.and_two_pow_sub_one_eq_mod n 6
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [e] at this
    exact Nat.dvd_of_mod_eq_zero this
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e]; exact Nat.mod_eq_zero_of_dvd h

theorem grid_hit (name old : String) (o : Bool) {n : Nat} {g : ByteArray} (hn : n < 2 ^ 64) (hg : g.size < 2 ^ 64) :
    (gridDesc name old o).hit [.word .i64 (BitVec.ofNat 64 n), .bytes g] = true ↔
      0 < n ∧ n < 2 ^ 31 ∧ 64 ∣ n ∧ g.size = n * n := by
  have h1 : (gridDesc name old o).hit [.word .i64 (BitVec.ofNat 64 n), .bytes g] =
      ((decide (g.size < 2 ^ 63) && true) && ((BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (2 ^ 31)) &&
        ((BitVec.ofNat 64 n != 0#64) && ((BitVec.ofNat 64 n &&& 63#64 == 0#64) &&
          (BitVec.ofNat 64 g.size == BitVec.ofNat 64 n * BitVec.ofNat 64 n))))) := by
    refine (truth_andE _ _ _).trans (congr (congrArg and ?_) ?_)
    · exact (truth_andE _ _ _).trans (congr (congrArg and (small_eval hg rfl)) rfl)
    · refine (truth_andE _ _ _).trans (congr (congrArg and (truth_ofBool _)) ?_)
      refine (truth_andE _ _ _).trans (congr (congrArg and (truth_ofBool _)) ?_)
      exact (truth_andE _ _ _).trans (congr (congrArg and (truth_ofBool _)) (truth_ofBool _))
  have h2 : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (2 ^ 31)) = decide (n < 2 ^ 31) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h3 : (BitVec.ofNat 64 n != 0#64) = decide (0 < n) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro h; exact Nat.pos_of_ne_zero fun e => h (e ▸ rfl)
    · intro h e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
      exact absurd this (Nat.ne_of_gt h)
  rw [h1, h2, h3, mod64 n hn, ← BitVec.ofNat_mul]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true, beq_iff_eq]
  constructor
  · rintro ⟨-, h, h0, hd, e⟩
    have nn : n * n ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt (by omega)] at this
    exact ⟨h0, h, hd, this⟩
  · rintro ⟨h0, h, hd, e⟩
    have nn : n * n ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    exact ⟨by omega, h, h0, hd, by rw [e]⟩

/-- **The function called `name` computes `f : Nat → ByteArray → ByteArray`.** In every module that passes the
check, for every byte array object `p` with the value `g`:

* a small number `n` (below `2 ^ 63`, a tagged pointer) with `Accepts n g`, that is `0 < n < 2 ^ 31`, `64 ∣ n`,
  `g.size = n * n` and every byte is 0 or 1 (`Life.accepts_iff`): the call returns a new object with the value
  `f n g`. An owned array is given back, and all other live blocks stay as they are;
* any other small number: the call is the call of the function that Lean compiled;
* a number that is an object (even pointer): the same. -/
def ComputesGrid (f : Nat → ByteArray → ByteArray) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old inner : String) (owned : Bool) (M : LLVMModule),
    (gridChecked name old inner owned).placed bands binary M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p : Ptr) (g : ByteArray), Object st.mem p 1 g.size g →
    (∀ n, n < 2 ^ 63 → ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
      (Accepts n g → A.Room (scratch n + allocCost (24 + n * n)) st.mem) →
      (Accepts n g → ∃ q m', New st.mem m' q 1 248 1 (f n g).size (f n g) ∧
        Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
        ∃ F, ∀ k, F ≤ k → ∀ dst, runCallWith M k st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr p] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
      (¬ Accepts n g → Leads M A.oracle st name [.ptr (tagged n), .ptr p] old [.ptr (tagged n), .ptr p])) ∧
    (∀ t : Ptr, t &&& 1#64 ≠ 1#64 → Leads M A.oracle st name [.ptr t, .ptr p] old [.ptr t, .ptr p])

/-- What the kernel `binary` finds in the array, and what it means. -/
theorem grid_scan (n : Nat) (g : ByteArray) : ∃ x : BitVec 64,
    (g.size < 2 ^ 63 → binary.inBounds [.bytes g] = true ∧ binary.denote [.bytes g] = .word .i64 x) ∧
    (Accepts n g ↔ (0 < n ∧ n < 2 ^ 31 ∧ 64 ∣ n ∧ g.size = n * n) ∧ g.size < 2 ^ 63 ∧ x.toNat ≤ 1) := by
  have small : n < 2 ^ 31 → n * n < 2 ^ 63 := fun h => by
    have : n * n ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases h : g.size < 2 ^ 63
  · obtain ⟨b, x, hx, _⟩ := Life.scan_correct g h
    refine ⟨x, fun _ => ⟨b, hx⟩, ?_, ?_⟩
    · rintro ⟨a1, a2, a3, a4, y, hy, le⟩
      rw [hx] at hy; cases hy
      exact ⟨⟨a1, a2, a3, a4⟩, h, le⟩
    · rintro ⟨⟨a1, a2, a3, a4⟩, _, le⟩; exact ⟨a1, a2, a3, a4, x, hx, le⟩
  · refine ⟨0, fun h' => absurd h' h, ?_, fun h' => absurd h'.2.1 h⟩
    rintro ⟨_, a2, _, a4, _⟩
    exact absurd (a4 ▸ small a2) h

/-- What a call of `inner` does with an array of bytes 0 and 1: it makes the next grid, or it calls `old`. -/
def GridCall {A : Allocator} (R : Runtime A) (M : LLVMModule) (st : ExecState) (inner old : String) (owned : Bool)
    (p : Ptr) (g : ByteArray) (n : Nat) (rest : List Ptr) : Prop :=
  (Accepts n g → ∃ q m', New st.mem m' q 1 248 1 (Grid.life n g).size (Grid.life n g) ∧
    Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
    ∃ F, ∀ k, F ≤ k → ∀ dst, runCallWith M k st (some dst) .ccc ptrTy inner
      [.bits .i64 (BitVec.ofNat 64 n), .ptr p] A.oracle = .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
  (¬ Accepts n g → Leads M A.oracle st inner [.bits .i64 (BitVec.ofNat 64 n), .ptr p]
    old [.bits .i64 (BitVec.ofNat 64 n), .ptr p])

/-- A call of the wrapper around the main kernel, for an array of bytes 0 and 1 (`ha`). -/
theorem grid_inner {A : Allocator} (R : Runtime A) {inner : String} {owned : Bool} {M : LLVMModule}
    (hi : (gridDesc inner (inner ++ "_old") owned).placed bands M = true) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {g : ByteArray} (ho : Object st.mem p 1 g.size g) {n : Nat} (hn : n < 2 ^ 63) (hg : g.size < 2 ^ 63)
    (ha : Accepts n g ↔ (0 < n ∧ n < 2 ^ 31 ∧ 64 ∣ n ∧ g.size = n * n)) {rest : List Ptr}
    (href : R.refs.Refs st.mem ((if owned then [p] else []) ++ rest))
    (hr : Accepts n g → A.Room (scratch n + allocCost (24 + n * n)) st.mem) :
    GridCall R M st inner (inner ++ "_old") owned p g n rest := by
  have hs : g.size < 2 ^ 64 := by omega
  have hrep : ObjRep st.mem (gridDesc inner (inner ++ "_old") owned).params
      [.word .i64 (BitVec.ofNat 64 n), .bytes g] [.bits .i64 (BitVec.ofNat 64 n), .ptr p] := by
    have h := ObjRep.word .i64 .i64 (BitVec.ofNat 64 n) (.bytes owned g p ho .nil)
    have e : (BitVec.ofNat 64 n).setWidth 64 = BitVec.ofNat 64 n := BitVec.setWidth_eq _
    exact (congrArg (fun v => ObjRep st.mem (gridDesc inner (inner ++ "_old") owned).params
      [.word .i64 v, .bytes g] [.bits .i64 (BitVec.ofNat 64 n), .ptr p]) e).mp h
  have hown : ownedPtrs (gridDesc inner (inner ++ "_old") owned).params [.bits .i64 (BitVec.ofNat 64 n), .ptr p] =
      if owned then [p] else [] := by cases owned <;> rfl
  have hit := (grid_hit inner (inner ++ "_old") owned (n := n) (by omega) hs).trans ha.symm
  have hz : ((gridDesc inner (inner ++ "_old") owned).size [.word .i64 (BitVec.ofNat 64 n), .bytes g]).toNat = g.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hs)
  obtain ⟨hD, hM⟩ := Desc.placed_links (d := gridDesc inner (inner ++ "_old") owned) hi
  obtain ⟨h1, h2⟩ := wrap_correct R hD (grid_wraps inner (inner ++ "_old") owned) hM st hm hrep (need := scratch n)
    (fun hh => by
      obtain ⟨ok, _, used, _⟩ := Life.user_life Grid.life_eq n g (hit.mp hh)
      refine ⟨ok, Nat.le_of_eq used, ?_⟩
      show ((gridDesc inner (inner ++ "_old") owned).size _).toNat < 2 ^ 63
      rw [hz]; exact hg)
    (rest := rest) (by rw [hown]; exact href) (fun hh => by
      have h' := hit.mp hh
      have : (gridDesc inner (inner ++ "_old") owned).cost [.word .i64 (BitVec.ofNat 64 n), .bytes g] =
          allocCost (24 + n * n) := by
        show allocCost (24 + ((gridDesc inner (inner ++ "_old") owned).size _).toNat) = _
        rw [hz, h'.2.2.2.1]
      rw [this]; exact hr h')
  constructor
  · intro h'
    obtain ⟨v, m', e, k1, k2, k3, k4⟩ := h1 (hit.mpr h')
    obtain ⟨q, b, e, rfl, e'⟩ : ∃ q b, bands.denote [.word .i64 (BitVec.ofNat 64 n), .bytes g] = .buf b ∧
      v = .ptr q ∧ New st.mem m' q 1 248 1 b.size b := e
    obtain rfl : Grid.life n g = b := Res.buf.inj ((Life.user_life Grid.life_eq n g h').2.1.symm.trans e)
    rw [hown] at k1
    exact ⟨q, m', e', k1, k2, k3, k4⟩
  · intro h'
    have h2 := h2 (Bool.eq_false_iff.mpr fun hh => h' (hit.mp hh))
    refine ⟨1, 1, fun k hk dst => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact h2 j dst

/-- **From the called function to `inner`**, for every `inner` that keeps its contract. -/
theorem front_grid {A : Allocator} (R : Runtime A) {v : Checked} {owned : Bool} {M : LLVMModule} (hL : v.Linked M)
    (hv : v.check = binary.name) (hC : fnOf M binary.name = some (lower binary)) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {g : ByteArray} (ho : Object st.mem p 1 g.size g) {n : Nat} (hn : n < 2 ^ 63) {rest : List Ptr}
    (inner : g.size < 2 ^ 63 → (Accepts n g ↔ (0 < n ∧ n < 2 ^ 31 ∧ 64 ∣ n ∧ g.size = n * n)) →
      GridCall R M st v.inner.name v.inner.old owned p g n rest) :
    (Accepts n g → ∃ q m', New st.mem m' q 1 248 1 (Grid.life n g).size (Grid.life n g) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ k, F ≤ k → ∀ dst, runCallWith M k st (some dst) .ccc ptrTy v.name [.ptr (tagged n), .ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ Accepts n g → Leads M A.oracle st v.name [.ptr (tagged n), .ptr p] v.old [.ptr (tagged n), .ptr p]) := by
  obtain ⟨x, hx, ha⟩ := grid_scan n g
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := binary_reads
  obtain ⟨to1, to2⟩ := Checked.front_small (O := A.oracle) hL hv hC b1 b2 b3 b4 b5 b6 b7 st hm (tagged_bit n) ho hx
  rw [tagged_shr hn] at to1
  by_cases go : g.size < 2 ^ 63 ∧ x.toNat ≤ 1
  case neg => exact ⟨fun h' => absurd (ha.mp h').2 go, fun _ => to2 go⟩
  obtain ⟨h1, h2⟩ := inner go.1 (ha.trans ⟨And.left, fun h => ⟨h, go⟩⟩)
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨q, m', k1, k2, k3, k4, k5⟩ := h1 h'
    exact ⟨q, m', k1, k2, k3, k4, (to1 go).returns k5⟩
  · have back := Checked.out_leads (O := A.oracle) hL st (BitVec.ofNat 64 n) p
    rw [tagged_shl hn] at back
    exact ((to1 go).trans (h2 h')).trans back

/-- **From the function in the user's file to the called function.** -/
theorem user_grid {f : Nat → ByteArray → ByteArray} (h : f = Grid.life) (name : String) : ComputesGrid f name := by
  subst h
  intro A R old inner owned M hf st hm p g ho
  obtain ⟨hi, hL, hv, hC⟩ := Checked.placed_links hf
  exact ⟨fun n hn rest href hr => front_grid R hL hv hC st hm ho hn
      (fun hs ha => grid_inner R hi st hm ho hn hs ha href hr),
    fun t ht => Checked.front_big hL st ht p⟩

end LeanNative.Loop
