import ArmLower.Instances

/-!
# The hypotheses can be met, and a changed byte is refused

A concrete call: code, input array and registers. The kernel checks every hypothesis of the theorem.
-/

namespace ArmLower

open Arm64 AsmCore Feas Programs LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- Bytes at an address, with a permission. -/
structure Region where
  start : Nat
  perm : Perm
  bytes : List (BitVec 8)

def Region.cell (r : Region) (a : BitVec 64) : Option (Option (Perm × Unit) × BitVec 8) :=
  if r.start ≤ a.toNat then (r.bytes[a.toNat - r.start]?).map fun b => (some (r.perm, ()), b) else none

def memory (rs : List Region) : Mem := ⟨fun a => rs.findSome? (·.cell a)⟩

/-- The code at 0x1000, called from 0x4000. -/
def call (bytes : List (BitVec 8)) (rs : List Region) (args : List Nat) : St where
  regs := ⟨fun r => if r = 30#5 then 0x4000#64 else BitVec.ofNat 64 (args.getD r.toNat 7)⟩
  sp := 0x8000#64
  pc := 0x1000#64
  os := ()
  mem := memory (⟨0x1000, .rx, bytes⟩ :: rs)

theorem mapped_of {m : Mem} {p : BitVec 64} {bytes : List (BitVec 8)}
    (h : ∀ i, i < bytes.length → m.read8 (p + BitVec.ofNat 64 i) = bytes.getD i 0 ∧
      (m.perm (p + BitVec.ofNat 64 i)).r = true ∧ (m.perm (p + BitVec.ofNat 64 i)).x = true) :
    Mapped m p bytes := by
  intro i b hb
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hb
  have := h i hi
  rwa [List.getD_eq_getElem?_getD, hb] at this

/-! ## The array 5, 7, 11 -/

def threeWords : ByteArray := ⟨#[5, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]⟩

def sumCall : St :=
  call sumCode [⟨0x2000, .ro, threeWords.data.toList.map (·.toBitVec)⟩] [0x2000, 24]

theorem sum_before : Before sumK [.bytes threeWords] sumCode sumCall where
  running := rfl
  aligned := by decide
  mapped := mapped_of (by decide +kernel)
  args := .bytes rfl (by unfold Mach.Holds; decide +kernel)
    (fun i hi => ⟨by revert i; decide +kernel, fun ⟨j, hj, _⟩ => absurd hj (by simp [K.outSize, sumK])⟩) .nil
  buffer := fun _ ⟨_, hj, _⟩ => absurd hj (by simp [K.outSize, sumK])

/-- Every execution from `sumCall` returns to 0x4000 with 23 in x0. -/
theorem sum_witness (prog : CpuProgram) : StepReaches prog
    (fun u => u.status = .Running ∧ u.pc = 0x4000#64 ∧ u.regs.regs 0#5 = 23#64) sumCall :=
  (sum_correct (by decide +kernel) sum_before).mono fun u h => ⟨h.running, h.pc, by
    have := h.result
    rwa [show sumK.denote [.bytes threeWords] = .word .i64 23#64 by decide +kernel] at this⟩

/-! ## The u32 words 5, 1, 2^32-1, 3, 9 above 4, packed into a buffer of 28 bytes

A block of 16 bytes goes through the vector loop, the last word through the scalar one. -/

def fiveWords : ByteArray := ⟨#[5, 0, 0, 0, 1, 0, 0, 0, 255, 255, 255, 255, 3, 0, 0, 0, 9, 0, 0, 0]⟩

/-- 5, 2^32-1 and 9, two cleared words, and the count 3 as a u64. -/
def keptWords : ByteArray :=
  ⟨#[5, 0, 0, 0, 255, 255, 255, 255, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]⟩

def compactArgs : List Arg := [.bytes fiveWords, .word .i32 4#32]

/-- The buffer at 0x3000 has other contents before the call, and the limit has open upper bits. -/
def compactCall : St :=
  call compact32Code [⟨0x2000, .ro, fiveWords.data.toList.map (·.toBitVec)⟩, ⟨0x3000, .rw, List.replicate 28 0xcc⟩]
    [0x2000, 20, 0xabcd00000004, 0x3000, 28]

theorem compact_size : (compact32K.outSize compactArgs).toNat = 28 := by decide +kernel

theorem compact_before : Before compact32K compactArgs compact32Code compactCall where
  running := rfl
  aligned := by decide
  mapped := mapped_of (by decide +kernel)
  args := .bytes rfl (by unfold Mach.Holds; decide +kernel)
    (fun i hi => ⟨by revert i; decide +kernel, fun ⟨j, hj, e⟩ => by
      rw [compact_size] at hj
      have := congrArg BitVec.toNat (show 0x2000#64 + BitVec.ofNat 64 i = 0x3000#64 + BitVec.ofNat 64 j from e)
      have : i < 20 := hi
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega⟩) (.word rfl .nil)
  buffer := by
    have h : ∀ i, i < 28 → let p := compactCall.mem.perm (outPtr compact32K compactCall + BitVec.ofNat 64 i)
        p.r = true ∧ p.w = true ∧ p.x = false := by decide +kernel
    rintro _ ⟨i, hi, rfl⟩
    exact h i (compact_size ▸ hi)

/-- Every execution from `compactCall` returns to 0x4000 with the kept words and their count in the buffer. -/
theorem compact_witness (prog : CpuProgram) : StepReaches prog
    (fun u => u.status = .Running ∧ u.pc = 0x4000#64 ∧ u.regs.regs 0#5 = 0x3000#64 ∧
      Mach.Holds u.mem.read8 0x3000#64 keptWords) compactCall :=
  (compact32_correct (by decide +kernel) compact_before).mono fun u h => ⟨h.running, h.pc, by
    have := h.result
    rwa [show compact32K.denote compactArgs = .buf keptWords by decide +kernel] at this⟩

/-! ## Changed bytes -/

/-- `add x1, x2, x1` made `add x1, x2, x2`. -/
theorem mutant_refused : check sumK (search sumK) (sumCode.set 34 2) = false := by decide +kernel

/-- One changed bit, in any byte of the array sum. `test/Tamper.lean` changes the bytes of all examples. -/
theorem mutants_refused : (List.range sumCode.length).all (fun i => (List.range 8).all fun j =>
    !check sumK (search sumK) (sumCode.set i (sumCode.getD i 0 ^^^ (1#8 <<< j)))) = true := by decide +kernel

end ArmLower
