import LeanNative.Roadmap.Loop.ExprProof
import LeanNative.Roadmap.Loop.Alloc

/-! # Byte arrays in memory: address computation, load, store -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Byte arrays -/

@[simp] theorem size_setB (b : ByteArray) (i : Nat) (v : UInt8) : (setB b i v).size = b.size := by
  unfold setB; split
  · exact Array.size_set _
  · rfl

theorem getB_eq (b : ByteArray) (i : Nat) : getB b i = (b.data[i]?).getD 0 := by
  unfold getB; split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show i < b.data.size from h)]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show b.data.size ≤ i from Nat.le_of_not_lt h)]; rfl

theorem setB_data (b : ByteArray) (i : Nat) (v : UInt8) :
    (setB b i v).data = b.data.setIfInBounds i v := by
  unfold setB; split
  · rename_i h
    show b.data.set i v h = _
    rw [Array.setIfInBounds, dite_eq_left (show i < b.data.size from h)]
  · rename_i h
    rw [Array.setIfInBounds, dite_eq_right (show ¬ i < b.data.size from h)]

theorem getB_setB (b : ByteArray) (i j : Nat) (v : UInt8) (h : i < b.size) :
    getB (setB b i v) j = if j = i then v else getB b j := by
  have h' : i < b.data.size := h
  rw [getB_eq, getB_eq, setB_data, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e, Ne.symm e]

@[simp] theorem size_writeLE (b : ByteArray) (off n v : Nat) :
    (writeLE b off n v).size = b.size := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih => rw [writeLE, ih, size_setB]

@[simp] theorem size_zeros (n : Nat) : (zeros n).size = n := Array.size_replicate

@[simp] theorem getB_zeros (n i : Nat) : getB (zeros n) i = 0 := by
  unfold getB; split
  · exact Array.getElem_replicate _
  · rfl

theorem get_modify (bs : Bufs) (b c : Nat) (f : ByteArray → ByteArray) (h : b < bs.size) :
    Bufs.get (bs.modify b f) c = if c = b then f (bs.get b) else bs.get c := by
  simp only [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases e : b = c
  · subst e; simp [h]
  · simp [e, Ne.symm e]

theorem lt_of_get_size {bs : Bufs} {b : Nat} (h : 0 < (bs.get b).size) : b < bs.size := by
  apply Decidable.byContradiction
  intro hn
  rw [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at h
  exact absurd h (by decide)

/-! ## Cells -/

theorem readByte_writeAt (m : ByteMem) (a a' : Nat) (c : MemByte) :
    (m.writeAt a c).readByte a' = if a' = a then c else m.readByte a' := by
  unfold ByteMem.readByte
  by_cases e : a' = a
  · rw [e, ByteMem.readAt_writeAt_same, ite_eq_left rfl]
  · rw [ByteMem.readAt_writeAt_ne _ _ _ _ (Ne.symm e), ite_eq_right e]

theorem writeBytes_allocs (m : ByteMem) (a : Nat) (bs : List MemByte) :
    (m.writeBytesAt a bs).allocs = m.allocs ∧ (m.writeBytesAt a bs).nextAlloc = m.nextAlloc := by
  induction bs generalizing m a with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih => exact ih (m.writeAt a b) (a + 1)

theorem readByte_writeBytes_outside (m : ByteMem) (a : Nat) (bs : List MemByte) (q : Nat)
    (h : q < a ∨ a + bs.length ≤ q) : (m.writeBytesAt a bs).readByte q = m.readByte q := by
  unfold ByteMem.readByte
  rw [ByteMem.readAt_writeBytesAt_outside m a bs q h]

theorem Holds.setB {m : ByteMem} {p : Nat} {b : ByteArray} (h : Holds m p b) {i : Nat}
    (hi : i < b.size) (v : Nat) :
    Holds (m.writeAt (p + i) (.init (BitVec.ofNat 8 (v % 256)))) p
      (setB b i (UInt8.ofNat (v % 256))) := by
  intro j hj
  rw [size_setB] at hj
  rw [readByte_writeAt, getB_setB b i j _ hi]
  by_cases e : j = i
  · subst e; simp only [ite_true]
    congr 1
  · rw [ite_eq_right (by omega), ite_eq_right e]; exact h j hj

theorem Holds.write {n : Nat} {m : ByteMem} {p : Nat} {b : ByteArray} (h : Holds m p b) {off : Nat}
    (hs : off + n ≤ b.size) (v : Nat) :
    Holds (m.writeBytesAt (p + off) (ByteMem.initBytes (ByteMem.natToLEBytes n v))) p
      (writeLE b off n v) := by
  induction n generalizing m b off v with
  | zero => exact h
  | succ n ih =>
    simp only [ByteMem.natToLEBytes, ByteMem.initBytes, ByteMem.writeBytesAt, writeLE]
    exact ih (h.setB (by omega) v) (by rw [size_setB]; omega) (v / 256)

theorem Holds.read {n : Nat} {m : ByteMem} {p : Nat} {b : ByteArray} (h : Holds m p b) {off : Nat}
    (hs : off + n ≤ b.size) :
    ByteMem.bytesToNat? (m.readBytesAt (p + off) n) = some (readLE b off n) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [ByteMem.readBytesAt, h off (by omega), ByteMem.bytesToNat?]
    rw [show p + off + 1 = p + (off + 1) from by omega, ih (by omega)]
    rfl

/-- As `Holds`, but where the buffer has the byte of `q`, the memory may have anything. -/
def HoldsS (q : Option ByteArray) (m : ByteMem) (p : Nat) (b : ByteArray) : Prop :=
  ∀ i, i < b.size → m.readByte (p + i) = .init (getB b i).toBitVec ∨ ∃ d, q = some d ∧ getB b i = getB d i

theorem Holds.soft {q : Option ByteArray} {m : ByteMem} {p : Nat} {b : ByteArray} (h : Holds m p b) :
    HoldsS q m p b := fun i hi => .inl (h i hi)

theorem HoldsS.hard {q : Option ByteArray} {m : ByteMem} {p : Nat} {b : ByteArray}
    (h : HoldsS q m p b) (hq : q = none) : Holds m p b := fun i hi =>
  (h i hi).resolve_right fun ⟨_, e, _⟩ => by rw [hq] at e; cases e

theorem HoldsS.frame {q : Option ByteArray} {m m' : ByteMem} {p : Nat} {b : ByteArray}
    (h : HoldsS q m p b) (he : ∀ i, i < b.size → m'.readByte (p + i) = m.readByte (p + i)) :
    HoldsS q m' p b := fun i hi => (h i hi).imp_left (he i hi).trans

theorem HoldsS.setB {q : Option ByteArray} {m : ByteMem} {p : Nat} {b : ByteArray}
    (h : HoldsS q m p b) {i : Nat} (hi : i < b.size) (v : Nat) :
    HoldsS q (m.writeAt (p + i) (.init (BitVec.ofNat 8 (v % 256)))) p
      (Loop.setB b i (UInt8.ofNat (v % 256))) := by
  intro j hj
  rw [size_setB] at hj
  rw [readByte_writeAt, getB_setB b i j _ hi]
  by_cases e : j = i
  · subst e; simp only [ite_true]; exact .inl rfl
  · rw [ite_eq_right (by omega), ite_eq_right e]; exact h j hj

theorem HoldsS.write {q : Option ByteArray} {n : Nat} {m : ByteMem} {p : Nat} {b : ByteArray}
    (h : HoldsS q m p b) {off : Nat} (hs : off + n ≤ b.size) (v : Nat) :
    HoldsS q (m.writeBytesAt (p + off) (ByteMem.initBytes (ByteMem.natToLEBytes n v))) p
      (writeLE b off n v) := by
  induction n generalizing m b off v with
  | zero => exact h
  | succ n ih =>
    simp only [ByteMem.natToLEBytes, ByteMem.initBytes, ByteMem.writeBytesAt, writeLE]
    exact ih (h.setB (by omega) v) (by rw [size_setB]; omega) (v / 256)

/-! ## Blocks -/

theorem Apart.symm {k k' : AllocBlock} (h : Apart k k') : Apart k' k := Or.symm h

theorem Apart.not_in {k k' : AllocBlock} (h : Apart k k') {a : Nat} (ha : In a k) : ¬ In a k' := by
  unfold Apart In at *; omega

theorem WF.eq_of_in {m : ByteMem} (h : WF m) {k k' : AllocBlock} (hk : k ∈ m.allocs)
    (hk' : k' ∈ m.allocs) {a : Nat} (ha : In a k) (ha' : In a k') : k = k' := by
  have hp := h.apart
  generalize m.allocs = l at *
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hk with e | hk <;> rcases List.mem_cons.mp hk' with e' | hk'
    · rw [e, e']
    · exact absurd ha' ((hp.1 _ hk').not_in (e ▸ ha))
    · exact absurd ha ((hp.1 _ hk).not_in (e' ▸ ha'))
    · exact ih hk hk' hp.2

theorem WF.eq_of_base {m : ByteMem} (h : WF m) {k k' : AllocBlock} (hk : k ∈ m.allocs)
    (hk' : k' ∈ m.allocs) (e : k.base = k'.base) : k = k' :=
  have s := h.sane k hk
  have s' := h.sane k' hk'
  h.eq_of_in hk hk' (a := k.base) ⟨Nat.le_refl _, by have := s.1; omega⟩
    ⟨by omega, by have := s'.1; omega⟩

theorem base_toNat {k : AllocBlock} (h : Sane k) : (BitVec.ofNat 64 k.base).toNat = k.base := by
  have h1 := h.1; have h2 := h.2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem access_ok {m : ByteMem} (h : WF m) {k : AllocBlock} (hk : k ∈ m.allocs) {a : BitVec 64}
    {n : Nat} (hn : 0 < n) (h1 : k.base ≤ a.toNat) (h2 : a.toNat + n ≤ k.base + k.size) (wr : Bool)
    (hw : wr = true → k.writable = true) : accessCheck m a n 1 wr = none := by
  have hs := h.sane k hk
  have hin : In a.toNat k := ⟨h1, by omega⟩
  have hf : m.findAlloc a.toNat = some k := by
    unfold ByteMem.findAlloc
    cases e : m.allocs.find? (fun b => b.base ≤ a.toNat && a.toNat < b.base + b.size) with
    | none =>
      have := List.find?_eq_none.mp e k hk
      exact absurd (by simpa [In] using hin) this
    | some k' =>
      have hp := List.find?_some e
      have hm := List.mem_of_find?_eq_some e
      rw [h.eq_of_in hm hk (a := a.toNat) (by simpa [In] using hp) hin]
  have h0 : (a == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro e; subst e
    have := hs.2.1; simp at h1; omega
  have hi : m.accessInAlloc a.toNat n wr = true := by
    simp only [ByteMem.accessInAlloc, hf]
    cases wr
    · simp [h1, h2]
    · simp [h1, h2, hw rfl]
  simp only [accessCheck, h0, isAligned_one, hi, Bool.false_eq_true, ite_false, Bool.not_true]
  rfl

/-! ## Instructions -/

theorem toInt_small {v : BitVec 64} (h : v.toNat < 2 ^ 63) : v.toInt = (v.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem step_gepi (rc : RunCall) (st : ExecState) (d : RegName) {p o : Operand} {a v : BitVec 64}
    (hp : evalOperand st p = .ptr a) (ho : evalOperand st o = .bits .i64 v) (hv : v.toNat < 2 ^ 63) :
    stepInstrBy rc st (.getelementptr d false (.int .i8) p [(.i64, o)]) =
      .inr (bindReg st d (.ptr (BitVec.ofNat 64 (a.toNat + v.toNat)))) := by
  have hi : bvSigned .i64 v = (v.toNat : Int) := (bvSigned_eq .i64 v).trans (toInt_small hv)
  simp only [stepInstrBy, hp, gepResult, List.any_cons, List.any_nil, ho, isPoison,
    Bool.or_false, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, ↓reduceDIte,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, gepOffset, gepIndexSigned, hi,
    LLVMType.byteSize, IntWidth.byteSize, Bool.false_and]
  have e : (Int.ofNat a.toNat + Int.ofNat 1 * (v.toNat : Int)) = ((a.toNat + v.toNat : Nat) : Int) := by
    simp
  rw [e, ite_eq_right (by omega)]
  rfl

theorem step_gep (rc : RunCall) (st : ExecState) (d : Nat) {p o : Operand} {a v : BitVec 64}
    (hp : evalOperand st p = .ptr a) (ho : evalOperand st o = .bits .i64 v)
    (hv : v.toNat < 2 ^ 63) :
    stepInstrBy rc st (gep d p o) =
      .inr (bindReg st (rn d) (.ptr (BitVec.ofNat 64 (a.toNat + v.toNat)))) := step_gepi rc st (rn d) hp ho hv

theorem step_load (rc : RunCall) (st : ExecState) (d : Nat) {w : IntWidth} (hw : w ≠ .i1) {p : Operand}
    {a : BitVec 64} (hp : evalOperand st p = .ptr a)
    (hc : accessCheck st.mem a w.byteSize 1 false = none) {x : Nat}
    (hx : ByteMem.bytesToNat? (st.mem.readBytesAt a.toNat w.byteSize) = some x) :
    stepInstrBy rc st (.load (rn d) false (.int w) p 1) =
      .inr (bindReg st (rn d) (.bits w (BitVec.ofNat w.bits x))) := by
  have hl : loadVal st.mem a (.int w) = .bits w (BitVec.ofNat w.bits x) := by
    have ht : (st.mem.readBytesAt a.toNat w.byteSize).take w.byteSize =
        st.mem.readBytesAt a.toNat w.byteSize :=
      List.take_of_length_le (by rw [ByteMem.readBytesAt_length]; exact Nat.le_refl _)
    simp only [loadVal, deserializeVal, deserializeValAux, LLVMType.byteSize, ht,
      ByteMem.bytesToInt?_of_ne hw, ByteMem.bytesToBv?, hx, Option.map_some]
  have he : effectiveAlign (.int w) 1 = 1 := rfl
  simp only [stepInstrBy, hp, he, LLVMType.byteSize, hc, hl]

theorem step_store (rc : RunCall) (st : ExecState) {w : IntWidth} (hw : w ≠ .i1) {p e : Operand} {n : Nat}
    {a : BitVec 64} (hp : evalOperand st p = .ptr a) (oe : Op n e) {v : BitVec w.bits}
    (hv : evalOperand st e = .bits w v) (hc : accessCheck st.mem a w.byteSize 1 true = none) :
    stepInstrBy rc st (.store false (.int w) e p 1) =
      .inr { st with mem := (st.mem.writeBytesAt a.toNat
        (ByteMem.initBytes (ByteMem.natToLEBytes w.byteSize v.toNat))) } := by
  have he : effectiveAlign (.int w) 1 = 1 := rfl
  simp only [stepInstrBy, hp, he, LLVMType.byteSize, hc, oe.typed, hv, storeTypedVal,
    serializeTypedVal, serializeTypedValAux, ↓reduceDIte, ByteMem.intToBytes_of_ne hw, ByteMem.bvToLEBytes]

end LeanNative.Loop
