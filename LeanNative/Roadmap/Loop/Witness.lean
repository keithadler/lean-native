import LeanNative.Roadmap.Loop.Main

/-! # The allocator contract can be met: a bump allocator over `ByteMem.allocAligned` -/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.TargetIR.ByteMem LeanNative.Backend.LLVMAst

/-- Remove the blocks that start at `p`. -/
def dropBlock (m : ByteMem) (p : Nat) : ByteMem :=
  { m with allocs := m.allocs.filter fun k => k.base ≠ p }

def bumpOracle : Oracle := fun g args m =>
  if g = "calloc" then
    match args with
    | [.bits .i64 n, .bits .i64 c] =>
      (m.allocAligned (n.toNat * c.toNat) 16).map fun q => ⟨some (.ptr q.1), q.2⟩
    | _ => none
  else if g = "free" then
    match args with
    | [.ptr p] => some ⟨none, dropBlock m p.toNat⟩
    | _ => none
  else none

/-- All blocks lie below the next free address, and `r` more bytes fit. -/
def BumpRoom (r : Nat) (m : ByteMem) : Prop :=
  (∀ k ∈ m.allocs, k.base + k.size ≤ m.nextAlloc) ∧ max m.nextAlloc 4096 + r < 2 ^ 64

theorem alignUp_16 (x : Nat) : alignUp x 16 < x + 16 := by
  unfold alignUp
  simp only [show ¬ (16 : Nat) ≤ 1 from by omega, ite_false]
  split
  · omega
  · rename_i h
    have : x % 16 ≠ 0 := by simpa using h
    omega

theorem readByte_zero (n : Nat) : ∀ (m : ByteMem) (p i : Nat), i < n →
    (m.writeBytesAt p (zeroBytes n)).readByte (p + i) = .init 0#8 := by
  induction n with
  | zero => intro m p i h; omega
  | succ n ih =>
    intro m p i h
    show ((m.writeAt p (.init 0#8)).writeBytesAt (p + 1) (zeroBytes n)).readByte (p + i) = _
    cases i with
    | zero =>
      simp only [ByteMem.readByte]
      rw [ByteMem.readAt_writeBytesAt_outside _ (p + 1) _ (p + 0) (Or.inl (by omega))]
      simp [ByteMem.readAt_writeAt_same]
    | succ i =>
      rw [show p + (i + 1) = p + 1 + i from by omega]
      exact ih _ _ _ (by omega)

/-- For every size, not only below `2^63`. -/
theorem bump_calloc_any (m : ByteMem) (n : BitVec 64) (r : Nat) (hr : BumpRoom (r + allocCost n.toNat) m) : ∃ k m',
      bumpOracle "calloc" [.bits .i64 n, .bits .i64 1#64] m =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧
      True ∧ Sane k ∧ k.writable = true ∧ n.toNat ≤ k.size ∧ (∀ k' ∈ m.allocs, Apart k k') ∧
      m'.allocs = k :: m.allocs ∧ (∀ i, i < n.toNat → m'.readByte (k.base + i) = .init 0#8) ∧
      Keeps (fun _ => True) m m' ∧ BumpRoom r m' := by
  obtain ⟨hb, hr⟩ := hr
  unfold allocCost at hr
  have e16 : ByteMem.effectiveAlign 16 = 16 := by decide
  obtain ⟨p, hp⟩ : ∃ p, p = ByteMem.alignUp (Nat.max m.nextAlloc 4096) 16 := ⟨_, rfl⟩
  have hp1 : Nat.max m.nextAlloc 4096 ≤ p := hp ▸ ByteMem.alignUp_ge _ _
  have hp2 : p < Nat.max m.nextAlloc 4096 + 16 := hp ▸ alignUp_16 _
  have hmax : Nat.max m.nextAlloc 4096 = max m.nextAlloc 4096 := rfl
  rw [hmax] at hp1 hp2
  obtain ⟨z, hz⟩ : ∃ z, z = Nat.max n.toNat 1 := ⟨_, rfl⟩
  have hz1 : n.toNat ≤ z ∧ 1 ≤ z ∧ z ≤ n.toNat + 1 := by
    have : Nat.max n.toNat 1 = max n.toNat 1 := rfl
    omega
  let k : AllocBlock := ⟨p, z, 16, true⟩
  let m' : ByteMem := { m.writeBytesAt p (zeroBytes z) with nextAlloc := p + z, allocs := k :: m.allocs }
  have hlen : (zeroBytes z).length = z := List.length_replicate ..
  have hrb : ∀ a, m'.readByte a = (m.writeBytesAt p (zeroBytes z)).readByte a := fun _ => rfl
  refine ⟨k, m', ?_, trivial, ⟨?_, ?_, ?_⟩, rfl, hz1.1, fun k' hk' => ?_, rfl, fun i hi => ?_,
    fun k' hk' _ a ha => ?_, fun k' hk' => ?_, ?_⟩
  · have h1 : m.allocAligned (n.toNat * (1#64).toNat) 16 = some (BitVec.ofNat 64 p, m') := by
      have : n.toNat * (1#64).toNat = n.toNat := by simp
      rw [this]
      unfold ByteMem.allocAligned
      simp only [e16, ← hp, ← hz]
      exact ite_eq_left (by omega)
    exact congrArg (Option.map fun q => (⟨some (.ptr q.1), q.2⟩ : ExtResult)) h1
  · show 0 < z; omega
  · show 0 < p; omega
  · show p + z ≤ _; omega
  · have := hb k' hk'
    exact Or.inr (show k'.base + k'.size ≤ p by omega)
  · rw [hrb]; exact readByte_zero z m p i (by omega)
  · have := hb k' hk'
    unfold In at ha
    rw [hrb]
    simp only [ByteMem.readByte]
    rw [ByteMem.readAt_writeBytesAt_outside m p _ a (Or.inl (by omega))]
  · show k'.base + k'.size ≤ p + z
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact Nat.le_refl _
    · have := hb k' hk'; omega
  · show max (p + z) 4096 + r < _; omega

theorem bump_calloc (m : ByteMem) (n : BitVec 64) (r : Nat) (_hw : WF m) (_hn : n.toNat < 2 ^ 63)
    (hr : BumpRoom (r + allocCost n.toNat) m) : ∃ k m',
      bumpOracle "calloc" [.bits .i64 n, .bits .i64 1#64] m =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧
      True ∧ Sane k ∧ k.writable = true ∧ n.toNat ≤ k.size ∧ (∀ k' ∈ m.allocs, Apart k k') ∧
      m'.allocs = k :: m.allocs ∧ (∀ i, i < n.toNat → m'.readByte (k.base + i) = .init 0#8) ∧
      Keeps (fun _ => True) m m' ∧ BumpRoom r m' := bump_calloc_any m n r hr

/-- The bump allocator. `free` forgets the block and never reuses its addresses. -/
def bump : Allocator where
  oracle := bumpOracle
  Room := BumpRoom
  Heap := fun _ => True
  room_mono := fun h hle => ⟨h.1, by have := h.2; omega⟩
  room_cells := fun h ha hn => ⟨by rw [ha, hn]; exact h.1, by rw [hn]; exact h.2⟩
  calloc := bump_calloc
  free := by
    intro m k r hw hk _ hr
    have hs := hw.sane k hk
    unfold Sane at hs
    have e : (BitVec.ofNat 64 k.base).toNat = k.base := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨dropBlock m k.base, ?_, rfl, fun _ _ _ _ _ => rfl,
      fun k' hk' => hr.1 k' (List.mem_filter.mp hk').1, hr.2⟩
    have h1 : ("free" = "calloc") = False := by simp
    simp only [bumpOracle, h1, ite_false, ite_true, e]

/-- In empty memory the bump allocator can serve almost the whole address space. -/
theorem bump_room {r : Nat} (h : r < 2 ^ 64 - 4096) : bump.Room r {} :=
  ⟨fun _ h => (List.not_mem_nil h).elim, by show max 4096 4096 + r < _; omega⟩

end LeanNative.Loop
