import ArmLower.Witness

/-!
# Compaction with `VExp.compress`

The task of `Programs.compactK`, with one operation of the language for a block. On ARM64 it is SVE `COMPACT`,
so this code needs a CPU with SVE; `compact32K` and `compact64K` do the same with NEON only.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

namespace Programs

/-- The words of width `w` above a limit, packed, by blocks of `n` lanes in `size` bytes; a loop takes the
rest. The buffer has room for all words, and the number of words kept is put at its end.

64-bit variables: 0 size in bytes, 10 end of the whole blocks, 11 end of the words, 12 position, 13 next free
byte of the buffer. Variable 20 of width `w` is a word, or the count of a block. Vectors: 0 words, 1 the limit,
2 count; of width `i1`: 0 mask. -/
def compressK (name : String) (n : Nat) (w : IntWidth) (log : Nat) (turns : List Nat) (size : Nat := 16) : K where
  name := name
  params := [.bytes, .word w]
  body := block [
    set 10 (.bin .and_ (v64 0) (c64 (2 ^ 64 - size))),
    set 11 (.bin .shl (lshr (v64 0) log) (c64 log)),
    .vset n w 1 (.splat (.var 1)),
    .for_ 12 (c64 0) (v64 10) (c64 size) (block ([
      .vload n w 0 (.inp 0) (v64 12),
      .vset n .i1 0 (.sel .ult (.var 1 : VExp n w) (.var 0) (.splat (.lit 1#1)) (.splat (.lit 0#1))),
      .vstore n w 0 (v64 13) (.compress (.var 0) (.var 0)),
      .vset n w 2 (.sel .ne (.var 0 : VExp n .i1) (.splat (.lit 0#1)) (.splat (.lit (BitVec.ofNat _ 1)))
        (.splat (.lit (BitVec.ofNat _ 0))))] ++ turns.map turn ++ [
      .lane n w 20 (.var 2) 0, next (.conv false .i64 (.var (w := w) 20))])),
    .for_ 12 (v64 10) (v64 11) (c64 (2 ^ log)) (.seq (.load w 20 (.inp 0) (v64 12))
      (.ite (.cmp .ult (.var (w := w) 1) (.var 20))
        (.seq (.store w 0 (v64 13) (.var 20)) (next (c64 1))) .skip)),
    .store .i64 0 (v64 11) (lshr (v64 13) log)]
  out := .into (.bin .shl (lshr (v64 0) log) (c64 log) + c64 8)
where
  next (e : Exp .i64) : Stmt := set 13 (v64 13 + .bin .shl e (c64 log))
  /-- Add the lanes of the count that are `d` further on: with `d` a half, a quarter, .. each lane has the sum. -/
  turn (d : Nat) : Stmt :=
    .vset n w 2 (.bin .add (.var 2) (.shuffle ((List.range n).map fun i => (i + d) % n) (.var (n := n) 2) (.var 2)))

def compress32K : K := compressK "compress_u32" 4 .i32 2 [2, 1]
def compress64K : K := compressK "compress_u64" 2 .i64 3 [1]

/-- Sixteen lanes, for LLVM. The lowering to ARM64 has vectors of 128 bits and refuses this program. -/
def compress32x16K : K := compressK "compress_u32x16" 16 .i32 2 [8, 4, 2, 1] 64

end Programs

open Programs

def compress32Code : List (BitVec 8) :=
  ofWords [
    0xd2800004, 0xaa0003e6, 0xaa0103e0, 0xd3407c45, 0xd2800002, 0xd342fc01, 0xd37ef421, 0x91002021,
    0x928000f1, 0x8a110021, 0xaa0103e7, 0x14000003, 0xf822687f, 0x91002042, 0xeb07005f, 0x54ffffa3,
    0xd342fc01, 0xd37ef421, 0x91002021, 0x928000f1, 0x8a110021, 0xaa0103e2, 0xd342fc01, 0xd37ef421,
    0x91002021, 0xaa0103e7, 0x14000003, 0x3822687f, 0x91000442, 0xeb07005f, 0x54ffffa3, 0x928001f1,
    0x8a110001, 0xaa0103e7, 0xd342fc01, 0xd37ef421, 0xaa0103e0, 0x4e040cb0, 0x4eb01e13, 0xd2800002,
    0x1400001b, 0x3ce268d1, 0x6eb33630, 0x4eb01e12, 0x2598e080, 0x25808251, 0x05a18630, 0x3ca46870,
    0xcb1f03e1, 0x4e040c31, 0x6eb18e50, 0x6e205a10, 0xd2800030, 0x4e040e11, 0x4e040ff2, 0x4e301e20,
    0x4e701e41, 0x4ea11c10, 0x6e104211, 0x4eb18610, 0x6e102211, 0x4eb18610, 0x0e043e01, 0xd37ef421,
    0x8b010081, 0xaa0103e4, 0x91004042, 0xeb07005f, 0x54fffca3, 0xaa0703e2, 0xaa0003e7, 0x1400000a,
    0xb86268c1, 0xeb0100bf, 0x540000c2, 0xb8246861, 0xd2800030, 0xd37ef601, 0x8b010081, 0xaa0103e4,
    0x91001042, 0xeb07005f, 0x54fffec3, 0xd342fc81, 0xf8206861, 0xaa0303e0, 0xd65f03c0]

def compress64Code : List (BitVec 8) :=
  ofWords [
    0xd2800004, 0xaa0003e6, 0xaa0103e0, 0xaa0203e5, 0xd2800002, 0xd343fc01, 0xd37df021, 0x91002021,
    0x928000f1, 0x8a110021, 0xaa0103e7, 0x14000003, 0xf822687f, 0x91002042, 0xeb07005f, 0x54ffffa3,
    0xd343fc01, 0xd37df021, 0x91002021, 0x928000f1, 0x8a110021, 0xaa0103e2, 0xd343fc01, 0xd37df021,
    0x91002021, 0xaa0103e7, 0x14000003, 0x3822687f, 0x91000442, 0xeb07005f, 0x54ffffa3, 0x928001f1,
    0x8a110001, 0xaa0103e7, 0xd343fc01, 0xd37df021, 0xaa0103e0, 0x4e080cb0, 0x4eb01e13, 0xd2800002,
    0x14000019, 0x3ce268d1, 0x6ef33630, 0x4eb01e12, 0x25d8e040, 0x25c08251, 0x05e18630, 0x3ca46870,
    0xcb1f03e1, 0x4e080c31, 0x6ef18e50, 0x6e205a10, 0xd2800030, 0x4e080e11, 0x4e080ff2, 0x4e301e20,
    0x4e701e41, 0x4ea11c10, 0x6e104211, 0x4ef18610, 0x4e083e01, 0xd37df021, 0x8b010081, 0xaa0103e4,
    0x91004042, 0xeb07005f, 0x54fffce3, 0xaa0703e2, 0xaa0003e7, 0x1400000a, 0xf86268c1, 0xeb0100bf,
    0x540000c2, 0xf8246861, 0xd2800030, 0xd37df201, 0x8b010081, 0xaa0103e4, 0x91002042, 0xeb07005f,
    0x54fffec3, 0xd343fc81, 0xf8206861, 0xaa0303e0, 0xd65f03c0]

theorem compress32_code : compile compress32K = some compress32Code := by decide +kernel
theorem compress64_code : compile compress64K = some compress64Code := by decide +kernel
theorem compress32x16_refused : compile compress32x16K = none := by decide +kernel

/-- `lower_correct` and `lower_into_correct` hold for programs that pass this check. -/
theorem compress_checks : [compress32K, compress64K, compress32x16K].all K.check = true := by decide +kernel

variable {xs : List Arg} {prog : CpuProgram} {s : St}

theorem compress32_correct (hb : compress32K.inBounds xs = true) (hs : Before compress32K xs compress32Code s) :
    StepReaches prog (After compress32K xs s) s := compile_correct compress32_code hb prog hs

theorem compress64_correct (hb : compress64K.inBounds xs = true) (hs : Before compress64K xs compress64Code s) :
    StepReaches prog (After compress64K xs s) s := compile_correct compress64_code hb prog hs

/-! ## A call: the arguments, memory and result of `compact_witness` -/

def compressCall : St :=
  call compress32Code [⟨0x2000, .ro, fiveWords.data.toList.map (·.toBitVec)⟩, ⟨0x3000, .rw, List.replicate 28 0xcc⟩]
    [0x2000, 20, 0xabcd00000004, 0x3000, 28]

theorem compress_size : (compress32K.outSize compactArgs).toNat = 28 := by decide +kernel

theorem compress_before : Before compress32K compactArgs compress32Code compressCall where
  running := rfl
  aligned := by decide
  mapped := mapped_of (by decide +kernel)
  args := .bytes rfl (by unfold Mach.Holds; decide +kernel)
    (fun i hi => ⟨by revert i; decide +kernel, fun ⟨j, hj, e⟩ => by
      rw [compress_size] at hj
      have := congrArg BitVec.toNat (show 0x2000#64 + BitVec.ofNat 64 i = 0x3000#64 + BitVec.ofNat 64 j from e)
      have : i < 20 := hi
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega⟩) (.word rfl .nil)
  buffer := by
    have h : ∀ i, i < 28 → let p := compressCall.mem.perm (outPtr compress32K compressCall + BitVec.ofNat 64 i)
        p.r = true ∧ p.w = true ∧ p.x = false := by decide +kernel
    rintro _ ⟨i, hi, rfl⟩
    exact h i (compress_size ▸ hi)

/-- Every execution from `compressCall` returns to 0x4000 with the kept words and their count in the buffer. -/
theorem compress_witness (prog : CpuProgram) : StepReaches prog
    (fun u => u.status = .Running ∧ u.pc = 0x4000#64 ∧ u.regs.regs 0#5 = 0x3000#64 ∧
      Mach.Holds u.mem.read8 0x3000#64 keptWords) compressCall :=
  (compress32_correct (by decide +kernel) compress_before).mono fun u h => ⟨h.running, h.pc, by
    have := h.result
    rwa [show compress32K.denote compactArgs = .buf keptWords by decide +kernel] at this⟩

/-- The `COMPACT` of `compress32Code`: another governing predicate, another source, 64-bit lanes. -/
theorem compress_mutants_refused :
    [(184, 0x05a18230), (184, 0x05a18610), (184, 0x05e18630)].all (fun (i, w) =>
      !check compress32K (search compress32K) (compress32Code.take i ++ bytesOf w ++ compress32Code.drop (i + 4))) = true ∧
    (compress32Code.drop 184).take 4 = bytesOf 0x05a18630 := by decide +kernel

end ArmLower
