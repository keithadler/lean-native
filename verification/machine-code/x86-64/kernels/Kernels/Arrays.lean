module

public import Kernels.Lanes

/-! Arrays of `w`-bit elements as bytes and as vectors, and memory after consecutive stores. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.Insn
variable {n w : Nat}

theorem getLsbD_ofList {xs : List (Bits w)} (pos : 0 < w) {i : Nat} (lt : i < n) :
    (Bits.ofList n xs).getLsbD i = (xs.getD (i / w) 0#w).getLsbD (i % w) := by
  rw [← testBit_lanes xs pos i]
  show (BitVec.ofNat n _).getLsbD _ = _
  rw [BitVec.getLsbD_ofNat]
  simp [lt]

theorem lane_ofList {xs : List (Bits w)} (pos : 0 < w) {i : Nat} (lt : i < n / w) :
    (Bits.ofList n xs).lane w i = xs.getD i 0#w := by
  refine BitVec.eq_of_getLsbD_eq fun j small => ?_
  have inside : w * i + j < n := by
    have := Nat.mul_le_mul_left w (show i + 1 ≤ n / w from lt)
    have := Nat.mul_div_le n w
    rw [Nat.mul_add] at *; omega
  rw [getLsbD_lane, getLsbD_ofList pos inside, Nat.mul_add_div pos, Nat.div_eq_of_lt small,
    Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  simp [small]

theorem getD_words (even : w % 8 = 0) (pos : 0 < w) (xs : List (Bits w)) (k : Nat) :
    (xs.flatMap Bits.toBytes).getD k 0#8 = (xs.getD (k / (w / 8)) 0#w).lane 8 (k % (w / 8)) := by
  have pos' : 0 < w / 8 := by omega
  induction xs generalizing k with
  | nil => simp [Bits.lane, Bits.slice, Bits.zext]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    by_cases lt : k < w / 8
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rwa [size_toBytes]),
        ← List.getD_eq_getElem?_getD, getD_toBytes _ lt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
      rfl
    · have ge : w / 8 ≤ k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rwa [size_toBytes]),
        ← List.getD_eq_getElem?_getD, size_toBytes, ih, Nat.div_eq_sub_div pos' ge,
        List.getD_cons_succ, Nat.mod_eq_sub_mod ge]

theorem length_words (xs : List (Bits w)) :
    (xs.flatMap Bits.toBytes).length = w / 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, size_toBytes,
      List.length_cons, Nat.mul_add]; omega

/-- A vector register that was loaded from an array holds its elements in order. -/
theorem toBytes_ofList {xs : List (Bits w)} (even : w % 8 = 0) (pos : 0 < w)
    (size : n = w * xs.length) : (Bits.ofList n xs).toBytes = xs.flatMap Bits.toBytes := by
  have bytes : n / 8 = w / 8 * xs.length := by
    obtain ⟨b, rfl⟩ : ∃ b, w = 8 * b := ⟨w / 8, by omega⟩
    rw [size, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide)]
  refine List.ext_getElem (by rw [size_toBytes, length_words, bytes]) fun k h₁ h₂ => ?_
  have lt : k < n / 8 := by rwa [size_toBytes] at h₁
  have e := getD_words even pos xs k
  have e' := getD_toBytes (Bits.ofList n xs) lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at e'
  rw [e, e']
  refine BitVec.eq_of_getLsbD_eq fun i small => ?_
  rw [getLsbD_lane, getLsbD_lane, getLsbD_ofList pos (by omega)]
  obtain ⟨b, rfl⟩ : ∃ b, w = 8 * b := ⟨w / 8, by omega⟩
  have posb : 0 < b := by omega
  rw [Nat.mul_div_cancel_left _ (by decide)]
  have q : (8 * k + i) / (8 * b) = k / b := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have r : (8 * k + i) % (8 * b) = 8 * (k % b) + i := by
    have h₁ := Nat.div_add_mod (8 * k + i) (8 * b)
    have h₂ := Nat.div_add_mod k b
    rw [q, Nat.mul_assoc] at h₁
    omega
  rw [q, r]

/-- A lane-by-lane function of vectors is the function of the elements. -/
theorem zipLanes_ofList {f : Bits w → Bits w → Bits w} {c : Bits w} {xs : List (Bits w)}
    (pos : 0 < w) (size : n = w * xs.length) :
    zipLanes w f (Bits.ofList n xs) (replicate n c) = Bits.ofList n (xs.map (f · c)) := by
  have count : n / w = xs.length := by rw [size, Nat.mul_div_cancel_left _ pos]
  refine lanes_ext pos (by rw [size, Nat.mul_mod_right]) fun i lt => ?_
  rw [lane_zipLanes pos lt, lane_ofList pos lt, lane_ofList pos lt, lane_replicate pos lt]
  simp [List.getD_eq_getElem?_getD, show i < xs.length by omega]

/-! ## Stores one after the other -/

variable {space : AddressSpace} {f : Footprint} {m : Contents} {la : Nat}

theorem store_append {old : List Byte} (room : PointsTo space f m .write la old)
    (first second : List Byte) (fits : first.length ≤ old.length) :
    space.store (space.store m la first) (la + first.length) second =
      space.store m la (first ++ second) := by
  induction first generalizing la m old with
  | nil =>
    show space.store (m.write []) la second = _
    rfl
  | cons b first ih =>
    cases old with
    | nil => cases fits
    | cons c old =>
      have ⟨a, found, _⟩ := room.head
      have rest : PointsTo space f (m.write [(a, b)]) .write (la + 1) (List.map
          (fun k => (m.write [(a, b)]).get ((space.lookup .write (la + 1 + k)).getD 0))
          (List.range old.length)) := by
        refine ⟨fun k d at_ => ?_⟩
        rw [List.getElem?_map] at at_
        have ⟨j, e, e'⟩ := Option.map_eq_some_iff.1 at_
        have ⟨lt, e''⟩ := List.getElem?_eq_some_iff.1 e
        simp at lt e''; subst e''
        have ⟨a', found', allowed⟩ := room.tail.at lt
        exact ⟨a', found', by rw [← e', found']; rfl, allowed⟩
      rw [AddressSpace.store_cons found, List.cons_append, AddressSpace.store_cons found,
        ← ih rest (by simpa using fits), List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- Every byte outside is as before. -/
theorem store_elsewhere {bytes : List Byte} {a : PAddr}
    (outside : a ∉ space.loc .write la bytes.length) : (space.store m la bytes).get a = m.get a := by
  rw [AddressSpace.store, Contents.get_write, written_outside fun inside => outside (mem_of_zip inside)]

end Kernels
