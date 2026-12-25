import LeanNative.Roadmap.Loop.Mach.VecProof
import LeanNative.Roadmap.Loop.Into

/-! # The 16 bytes of a vector are the bytes of its lanes -/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

theorem readLE_lt (b : ByteArray) (n : Nat) : ∀ o, readLE b o n < 2 ^ (8 * n) := by
  induction n with
  | zero => intro o; simp [readLE]
  | succ n ih =>
    intro o
    have h1 := (getB b o).toNat_lt
    have h2 := ih (o + 1)
    rw [readLE, show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    omega

theorem readLE_split (b : ByteArray) (p q : Nat) : ∀ o,
    readLE b o (p + q) = readLE b o p + 2 ^ (8 * p) * readLE b (o + p) q := by
  induction p with
  | zero => intro o; simp [readLE]
  | succ p ih =>
    intro o
    rw [show p + 1 + q = p + q + 1 by omega, readLE, readLE, ih, show o + 1 + p = o + (p + 1) by omega,
      show 8 * (p + 1) = 8 + 8 * p by omega, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega

theorem readLE_part (b : ByteArray) {n p q : Nat} (h : p + q ≤ n) (o : Nat) :
    readLE b o n / 2 ^ (8 * p) % 2 ^ (8 * q) = readLE b (o + p) q := by
  obtain ⟨r, rfl⟩ := Nat.le.dest h
  rw [Nat.add_assoc, readLE_split, readLE_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (readLE_lt b p o), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (readLE_lt b q _)]

theorem writeLE_mod (n : Nat) : ∀ (b : ByteArray) (o v : Nat),
    writeLE b o n (v % 2 ^ (8 * n)) = writeLE b o n v := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b o v
    rw [writeLE, writeLE, show 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) by
      rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add], Nat.mod_mul_right_div_self, ih,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

theorem writeLE_split (p q : Nat) : ∀ (b : ByteArray) (o v : Nat),
    writeLE b o (p + q) v = writeLE (writeLE b o p v) (o + p) q (v / 2 ^ (8 * p)) := by
  induction p with
  | zero => intro b o v; simp [writeLE]
  | succ p ih =>
    intro b o v
    rw [show p + 1 + q = p + q + 1 by omega, writeLE, writeLE, ih, show o + 1 + p = o + (p + 1) by omega,
      Nat.div_div_eq_div_mul, show 8 * (p + 1) = 8 + 8 * p by omega, Nat.pow_add]

theorem writeWords_eq (q : Nat) : ∀ (vs : List Nat) (b : ByteArray) (o v : Nat),
    (∀ i (h : i < vs.length), vs[i] = v / 2 ^ (8 * (i * q)) % 2 ^ (8 * q)) →
      writeWords b o q vs = writeLE b o (vs.length * q) v
  | [], b, o, v, _ => by simp [writeWords, writeLE]
  | x :: vs, b, o, v, h => by
    have h0 : x = v % 2 ^ (8 * q) := by simpa using h 0 (Nat.zero_lt_succ _)
    have h1 : (x :: vs).length * q = q + vs.length * q := by
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [h1, writeLE_split, writeWords, h0, writeLE_mod]
    refine writeWords_eq q vs _ _ _ fun i hi => ?_
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add, Nat.add_comm q, ← Nat.succ_mul]
    simpa using this

theorem wide_shape {n : Nat} {w : IntWidth} (h : wide n w = true) : shape n w = true := by
  simp [shape, h]

theorem wide_size {n : Nat} {w : IntWidth} (h : wide n w = true) : n * w.byteSize = 16 := by
  rcases wide_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem wide_bits {n : Nat} {w : IntWidth} (h : wide n w = true) : 128 / n = w.bits ∧ w.bits = 8 * w.byteSize := by
  rcases wide_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem laneAt_toNat (k : Nat) (v : BitVec 128) (i : Nat) :
    (laneAt k v i).toNat = v.toNat / 2 ^ (i * k) % 2 ^ k := by
  rw [laneAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem wide_lane {n : Nat} {w : IntWidth} (h : wide n w = true) (a : Vector (BitVec w.bits) n) {i : Nat}
    (hi : i < n) : (laneAt (128 / n) (rep a) i).toNat = (a[i]).toNat := by
  rw [rep_lane (shape_lanes (wide_shape h)) _ hi]
  rcases wide_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact congrArg _ (BitVec.signExtend_eq _)

theorem load_rep {n : Nat} {w : IntWidth} (h : wide n w = true) (b : ByteArray) (o : Nat) :
    BitVec.ofNat 128 (readLE b o 16) = rep (Vector.ofFn fun i : Fin n =>
      BitVec.ofNat w.bits (readLE b (o + i * w.byteSize) w.byteSize)) := by
  have hn := shape_lanes (wide_shape h)
  refine eq_rep hn fun i hi => BitVec.eq_of_toNat_eq ?_
  rw [← rep_lane hn _ hi, wide_lane h _ hi, laneAt_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (readLE_lt b 16 o), Vector.getElem_ofFn, BitVec.toNat_ofNat, (wide_bits h).1,
    (wide_bits h).2, Nat.mod_eq_of_lt (readLE_lt b _ _),
    ← readLE_part b (n := 16) (p := i * w.byteSize) (by
      rw [← wide_size h, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi) o, Nat.mul_left_comm]

theorem store_rep {n : Nat} {w : IntWidth} (h : wide n w = true) (b : ByteArray) (o : Nat)
    (a : Vector (BitVec w.bits) n) :
    writeWords b o w.byteSize (a.toList.map BitVec.toNat) = writeLE b o 16 (rep a).toNat := by
  rw [writeWords_eq _ _ _ _ (rep a).toNat fun i hi => ?_]
  · simp [wide_size h]
  · have hi : i < n := by simpa using hi
    have := wide_lane h a hi
    rw [laneAt_toNat, (wide_bits h).1, show i * w.bits = 8 * (i * w.byteSize) by
      rw [(wide_bits h).2, Nat.mul_left_comm], congrArg (2 ^ ·) (wide_bits h).2] at this
    simpa using this.symm

end LeanNative.Loop.Mach
