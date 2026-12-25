module

public import Kernels.Fold

/-! Feasibility specimen 1: the sum of an array of 64-bit words, from its bytes. -/

@[expose] public section
namespace Kernels.Sum
open X86 X86.User X86.User.Linux X86.Insn

/-- What GNU as makes of `listing/sum.s`. -/
def code : List Byte :=
  [0x31, 0xC0, 0x48, 0x85, 0xF6, 0x74, 0x0C, 0x48, 0x03, 0x07, 0x48, 0x83, 0xC7, 0x08, 0x48, 0xFF,
   0xCE, 0x75, 0xF4, 0xC3]

/-- The specification: the sum modulo `2 ^ 64`. -/
def sum (words : List U64) : U64 := words.foldl (· + ·) 0

variable {h : UserConfig} {f : Footprint} {v : View interface State} {m : Contents}
  {base : Nat} {words : List U64} {ret : U64} {g₀ : Table Gpr U64} {a : IntRegs}

theorem loop : IsLoop h code 7 3 (addMem .rax .rdi) (-12#64) where
  body _ := decodes_of [] rfl (by decide +kernel)
  advance _ := decodes_of [] rfl (by decide +kernel)
  count _ := decodes_of [] rfl (by decide +kernel)
  jump _ := decodes_of [] rfl (by decide +kernel)
  offset := by decide
  inside := by decide

theorem folds : Folds (addMem .rax .rdi) (· + ·) :=
  fun _ _ _ _ _ _ plain restarts aligned low address held k =>
    addMem_rule plain restarts aligned low address held k

/-- From the first byte of `code`, for every array in the lower half of the address space, the
processor returns to the caller with the sum in RAX. -/
theorem correct (C : Call h f v m code base words ret g₀) (gpr : a.gpr = g₀)
    (rip : a.rip = Bits.ofNat 64 base) :
    Reaches h f v (Returned g₀ ret (sum words) m) a m := by
  have low := C.textLow
  have size : code.length = 20 := rfl
  have k : Keeps g₀ a.gpr := fun _ _ => by rw [gpr]
  refine Step.reaches (.at C.text C.textLow 0 2 rip (by decide) (insn := zero32 .rax)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ => zero32_rule fun _ => ?_)
  refine Step.reaches (.at C.text C.textLow 2 3 rfl (by decide) (insn := User.testSelf .rsi)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .testSelf fun flags zero _ _ => ?_)
  have rsi : (a.gpr.set .rax 0#64).get .rsi = Bits.ofNat 64 words.length := by
    simp [Table.get_set', gpr, C.count]
  have rdi : (a.gpr.set .rax 0#64).get .rdi = g₀.get .rdi := by simp [Table.get_set', gpr]
  have rax : (a.gpr.set .rax 0#64).get .rax = 0#64 := by simp [Table.get_set']
  have k := k.set (r := .rax) (w := 0#64) (by decide)
  have few := C.dataLow
  simp only [IntRegs.set, rsi] at zero ⊢
  have exit : Bits.ofNat 64 (base + 5 + 2) + 12#64 = Bits.ofNat 64 (base + 19) := by
    simp only [Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  refine Step.reaches (.at C.text C.textLow 5 2 rfl (by decide)
    (insn := .branch (.jcc .equal .b64 12#64))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .jcc ?_ (fun none => ?_) fun some => ?_)
  · rw [exit]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · simp only [Cond.holds, zero, beq_iff_eq] at none
    have := congrArg BitVec.toNat none
    simp only [Bits.ofNat, BitVec.toNat_ofNat] at this
    obtain rfl := List.length_eq_zero_iff.1 (show words.length = 0 by omega)
    exact C.returns k 19 exit (by decide) (fun _ => decodes_of [] rfl (by decide +kernel)) rax
  · cases words with
    | nil => simp [Cond.holds, zero] at some
    | cons w words =>
      have run (b : IntRegs) (same : b.gpr = a.gpr.set .rax 0#64)
          (rip : b.rip = Bits.ofNat 64 (base + 7)) :
          Reaches h f v (Returned g₀ ret (sum (w :: words)) m) b m := by
        rw [← same] at k rax rsi rdi
        have := loop.fold (R := fun r => Returned g₀ ret r m) folds C.text C.textLow
          (fun b _ k rip rax => C.returns k 19 rip (by decide)
            (fun _ => decodes_of [] rfl (by decide +kernel)) rax)
          w words b k rip rsi (rdi ▸ C.data) (rdi ▸ few) (rdi ▸ C.dataAligned)
        rwa [rax] at this
      exact run _ rfl rfl

end Kernels.Sum
