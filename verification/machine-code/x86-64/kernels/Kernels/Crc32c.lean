module

public import Kernels.Fold
public import Kernels.CrcSpec

/-! Feasibility specimen 2: CRC-32C of an array of 64-bit words, from its bytes. -/

@[expose] public section
namespace Kernels.Crc32c
open X86 X86.User X86.User.Linux X86.Insn

/-- What GNU as makes of `listing/crc32c.s`. -/
def code : List Byte :=
  [0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x85, 0xF6, 0x74, 0x0F, 0xF2, 0x48, 0x0F, 0x38, 0xF1, 0x07,
   0x48, 0x83, 0xC7, 0x08, 0x48, 0xFF, 0xCE, 0x75, 0xF1, 0xF7, 0xD0, 0xC3]

/-- One CRC32 instruction, as a function of RAX and the word it loads. -/
def op (acc w : U64) : U64 := Bits.zext 64 (X86.Insn.crc32c (Bits.zext 32 acc) w)

theorem narrow (c : Bits 32) : Bits.zext 32 (Bits.zext 64 c) = c :=
  BitVec.setWidth_setWidth_of_le _ (by decide) |>.trans (BitVec.setWidth_eq _)

/-- The loop computes the byte-wise checksum. -/
theorem fold_op (words : List U64) (c : Bits 32) :
    words.foldl op (Bits.zext 64 c) = Bits.zext 64 (update c (words.flatMap Bits.toBytes)) := by
  induction words generalizing c with
  | nil => rfl
  | cons w words ih =>
    rw [List.foldl_cons, op, narrow, crc32_word, ih, List.flatMap_cons, update, update, update,
      List.foldl_append]

variable {h : UserConfig} {f : Footprint} {v : View interface State} {m : Contents}
  {base : Nat} {words : List U64} {ret : U64} {g₀ : Table Gpr U64} {a : IntRegs}

theorem loop (sse42 : ∀ j, (h.cfg.cpu j).has .sse42 = true) :
    IsLoop h code 10 6 (crc32Mem .rax .rdi) (-15#64) where
  body j := decodes_of [.sse42] (by simp [sse42 j]) (by decide +kernel)
  advance _ := decodes_of [] rfl (by decide +kernel)
  count _ := decodes_of [] rfl (by decide +kernel)
  jump _ := decodes_of [] rfl (by decide +kernel)
  offset := by decide
  inside := by decide

theorem folds : Folds (crc32Mem .rax .rdi) op :=
  fun _ _ _ _ _ _ plain restarts aligned low address held k =>
    crc32Mem_rule plain restarts aligned low address held (k _)

/-- The code after the loop: complement and return. -/
theorem finish (C : Call h f v m code base words ret g₀) {b : IntRegs} (k : Keeps g₀ b.gpr)
    (rip : b.rip = Bits.ofNat 64 (base + 25)) {c : Bits 32}
    (rax : Bits.zext 32 (b.gpr.get .rax) = c) :
    Reaches h f v (Returned g₀ ret (Bits.zext 64 (c ^^^ 0xFFFFFFFF#32)) m) b m := by
  refine Step.reaches (.at C.text C.textLow 25 2 rip (by decide) (insn := not32 .rax)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ => not32_rule ?_)
  refine C.returns (k.set (by decide)) 27 rfl (by decide)
    (fun _ => decodes_of [] rfl (by decide +kernel)) ?_
  simp only [IntRegs.set, Table.get_set', rax, ite_true]
  exact congrArg _ (BitVec.xor_allOnes (x := c)).symm

/-- From the first byte of `code`, on processors with SSE4.2 and for every array in the lower half
of the address space, the processor returns to the caller with the CRC-32C of the array's bytes in
EAX and zero in the upper half of RAX. -/
theorem correct (sse42 : ∀ j, (h.cfg.cpu j).has .sse42 = true)
    (C : Call h f v m code base words ret g₀) (gpr : a.gpr = g₀)
    (rip : a.rip = Bits.ofNat 64 base) :
    Reaches h f v (Returned g₀ ret (Bits.zext 64 (crc32c (words.flatMap Bits.toBytes))) m) a m := by
  have low := C.textLow
  have size : code.length = 28 := rfl
  have k : Keeps g₀ a.gpr := fun _ _ => by rw [gpr]
  refine Step.reaches (.at C.text C.textLow 0 5 rip (by decide)
    (insn := movImm32 .rax 0xFFFFFFFF#32)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ => movImm32_rule ?_)
  refine Step.reaches (.at C.text C.textLow 5 3 rfl (by decide) (insn := User.testSelf .rsi)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .testSelf fun flags zero _ _ => ?_)
  generalize first : Bits.zext 64 0xFFFFFFFF#32 = start at zero ⊢
  have rsi : (a.gpr.set .rax start).get .rsi = Bits.ofNat 64 words.length := by
    simp [Table.get_set', gpr, C.count]
  have rdi : (a.gpr.set .rax start).get .rdi = g₀.get .rdi := by simp [Table.get_set', gpr]
  have rax : (a.gpr.set .rax start).get .rax = start := by simp [Table.get_set']
  have k := k.set (r := .rax) (w := start) (by decide)
  have few := C.dataLow
  simp only [IntRegs.set, rsi] at zero ⊢
  have exit : Bits.ofNat 64 (base + 8 + 2) + 15#64 = Bits.ofNat 64 (base + 25) := by
    simp only [Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  refine Step.reaches (.at C.text C.textLow 8 2 rfl (by decide)
    (insn := .branch (.jcc .equal .b64 15#64))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .jcc ?_ (fun none => ?_) fun some => ?_)
  · rw [exit]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · simp only [Cond.holds, zero, beq_iff_eq] at none
    have := congrArg BitVec.toNat none
    simp only [Bits.ofNat, BitVec.toNat_ofNat] at this
    obtain rfl := List.length_eq_zero_iff.1 (show words.length = 0 by omega)
    exact finish (c := 0xFFFFFFFF#32) C k exit (by rw [rax, ← first, narrow])
  · cases words with
    | nil => simp [Cond.holds, zero] at some
    | cons w words =>
      have run (b : IntRegs) (same : b.gpr = a.gpr.set .rax start)
          (rip : b.rip = Bits.ofNat 64 (base + 10)) :
          Reaches h f v (Returned g₀ ret
            (Bits.zext 64 (crc32c ((w :: words).flatMap Bits.toBytes))) m) b m := by
        rw [← same] at k rax rsi rdi
        have := (loop sse42).fold
          (R := fun r => Returned g₀ ret (Bits.zext 64 (Bits.zext 32 r ^^^ 0xFFFFFFFF#32)) m)
          folds C.text C.textLow
          (fun b r k rip rax => finish C k rip (congrArg _ rax))
          w words b k rip rsi (rdi ▸ C.data) (rdi ▸ few) (rdi ▸ C.dataAligned)
        rwa [rax, ← first, fold_op, narrow] at this
      exact run _ rfl rfl

end Kernels.Crc32c
