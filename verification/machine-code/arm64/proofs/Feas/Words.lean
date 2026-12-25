import Feas.Exec

/-! Generic facts about 32-bit words in the model's byte memory: an array store, its frame, and code surviving stores. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Feas
open Arm64 AsmCore

theorem add_inj (p : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

theorem add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem perm_congr {m m' : Mem} {a : BitVec 64} (h : m'.cells a = m.cells a) : m'.perm a = m.perm a := by
  simp only [Mem.perm, h]

theorem perm_write8 (m : Mem) (a b : BitVec 64) (v : BitVec 8) : (m.write8 a v).perm b = m.perm b := by
  simp only [Mem.perm, Mem.write8]
  by_cases h : b = a
  · subst h; simp only [if_true]
    cases hc : m.cells b with
    | none => rfl
    | some c => obtain ⟨o, x⟩ := c; cases o <;> rfl
  · simp only [h, if_false]

theorem cells_write8 (m : Mem) (a b : BitVec 64) (v : BitVec 8) (h : b ≠ a) : (m.write8 a v).cells b = m.cells b := by
  simp [Mem.write8, h]

theorem read8_write8 (m : Mem) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  by_cases h : b = a <;> simp [Mem.read8, Mem.write8, h]

theorem perm_write32 (m : Mem) (a b : BitVec 64) (v : BitVec 32) : (m.write32 a v).perm b = m.perm b := by
  simp only [Mem.write32, perm_write8]

theorem cells_write32 (m : Mem) (a b : BitVec 64) (v : BitVec 32) (h : ∀ i, i < 4 → b ≠ a + BitVec.ofNat 64 i) :
    (m.write32 a v).cells b = m.cells b := by
  simp only [Mem.write32]
  rw [cells_write8 _ _ _ _ (h 3 (by omega)), cells_write8 _ _ _ _ (h 2 (by omega)),
    cells_write8 _ _ _ _ (h 1 (by omega)), cells_write8 _ _ _ _ (h 0 (by omega))]

theorem read32_write32 (m : Mem) (a : BitVec 64) (v : BitVec 32) : (m.write32 a v).read32 a = v := by
  have e : ∀ x y : BitVec 64, (a + x = a + y) = (x = y) := fun x y => by simp
  simp only [Mem.write32, Mem.read32, read8_write8, e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · have : i - 8 < 8 := by omega
      have : 8 + (i - 8) = i := by omega
      simp [*]
    · by_cases h2 : i < 24
      · have : ¬ i - 8 < 8 := by omega
        have : i - 8 - 8 < 8 := by omega
        have : 16 + (i - 8 - 8) = i := by omega
        simp [*]
      · have : ¬ i - 8 < 8 := by omega
        have : ¬ i - 8 - 8 < 8 := by omega
        have : i - 8 - 8 - 8 < 8 := by omega
        have : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [*]

theorem read8_congr {m m' : Mem} {a : BitVec 64} (h : m'.cells a = m.cells a) : m'.read8 a = m.read8 a := by
  simp only [Mem.read8, h]

theorem read32_congr {m m' : Mem} {a : BitVec 64}
    (h : ∀ i, i < 4 → m'.cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i)) : m'.read32 a = m.read32 a := by
  simp only [Mem.read32]
  rw [read8_congr (h 0 (by omega)), read8_congr (h 1 (by omega)), read8_congr (h 2 (by omega)), read8_congr (h 3 (by omega))]

theorem allPerm_iff (m : Mem) (q : Option Perm → Bool) : ∀ (n : Nat) (a : BitVec 64),
    m.allPerm q a n = true ↔ ∀ i, i < n → q (m.perm (a + BitVec.ofNat 64 i)) = true := by
  intro n; induction n with
  | zero => intro a; simp [Mem.allPerm]
  | succ k ih =>
    intro a
    have e : ∀ i, a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := fun i => by
      rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_ofNat, Nat.add_comm]
    simp only [Mem.allPerm, Bool.and_eq_true, ih, e]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j => exact h j (by omega)
    · intro h; exact ⟨by simpa using h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩

theorem canRead_iff (m : Mem) (a : BitVec 64) (n : Nat) :
    m.canRead a n = true ↔ ∀ i, i < n → (m.perm (a + BitVec.ofNat 64 i)).r = true := by
  have hm : ∀ n a, m.allMetaReadable a n = true := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ k ih =>
      intro a; simp only [Mem.allMetaReadable, ih, Bool.and_true, Mem.metaReadable]; split <;> rfl
  simp only [Mem.canRead, hm, Bool.and_true, allPerm_iff]

theorem canWrite_iff (m : Mem) (a : BitVec 64) (n : Nat) :
    m.canWrite a n = true ↔ ∀ i, i < n → ((m.perm (a + BitVec.ofNat 64 i)).w && !(m.perm (a + BitVec.ofNat 64 i)).x) = true := by
  simp only [Mem.canWrite, allPerm_iff]

theorem canExec_iff (m : Mem) (a : BitVec 64) (n : Nat) :
    m.canExec a n = true ↔ ∀ i, i < n → (m.perm (a + BitVec.ofNat 64 i)).x = true := by
  simp only [Mem.canExec, allPerm_iff]

/-- `f 0 .. f (k-1)` stored as consecutive `u32`s from `p`, lowest first. -/
def wr (m : Mem) (p : BitVec 64) (f : Nat → BitVec 32) : Nat → Mem
  | 0 => m
  | k + 1 => (wr m p f k).write32 (p + BitVec.ofNat 64 (4 * k)) (f k)

theorem wr_perm (m : Mem) (p : BitVec 64) (f : Nat → BitVec 32) (k : Nat) (a : BitVec 64) :
    (wr m p f k).perm a = m.perm a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wr, perm_write32, ih]

theorem wr_out (m : Mem) (p : BitVec 64) (f : Nat → BitVec 32) (k : Nat) (a : BitVec 64)
    (h : ∀ j, j < 4 * k → a ≠ p + BitVec.ofNat 64 j) : (wr m p f k).cells a = m.cells a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wr, cells_write32 _ _ _ _ (fun i hi => by rw [add_ofNat]; exact h _ (by omega)), ih fun j hj => h j (by omega)]

theorem wr_read (m : Mem) (p : BitVec 64) (f : Nat → BitVec 32) (k : Nat) (hk : 4 * k < 2 ^ 64) (j : Nat) (hj : j < k) :
    (wr m p f k).read32 (p + BitVec.ofNat 64 (4 * j)) = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wr]
    by_cases h : j = k
    · subst h; exact read32_write32 _ _ _
    · rw [read32_congr (m := wr m p f k), ih (by omega) (by omega)]
      intro i hi
      refine cells_write32 _ _ _ _ fun i' hi' => ?_
      rw [add_ofNat, add_ofNat, Ne, add_inj p (by omega) (by omega)]; omega

/-- Code is executable, store targets are not, so code survives any store that keeps permissions. -/
theorem CodeAt.keep {m m' : Mem} {base ws} (c : CodeAt m base ws) (hp : ∀ a, m'.perm a = m.perm a)
    (hc : ∀ a, (m.perm a).x = true → m'.cells a = m.cells a) : CodeAt m' base ws where
  align := c.align
  word i w hw := by
    obtain ⟨h1, h2⟩ := c.word i w hw
    rw [canExec_iff] at h1
    exact ⟨by rw [canExec_iff]; intro i hi; rw [hp]; exact h1 i hi,
      by rw [read32_congr (fun i hi => hc _ (h1 i hi)), h2]⟩

end Feas
