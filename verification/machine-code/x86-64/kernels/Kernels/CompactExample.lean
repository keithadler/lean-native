module

public import Kernels.Compact
public import Kernels.VecExample

/-! The assumptions of `Compact.Call` can be met together, on a machine that the model calls valid,
for any sixteen words, any bound, and any two places in one page for input and output, which may
overlap. -/

@[expose] public section
namespace Kernels.Compact
open X86 X86.User X86.User.Linux
open AddConst (pageMap apart on_page)

def contents (start : Nat) (data stack : List Byte) : Contents := .ofFn fun a =>
  if a / 4096 = 1 then code.getD (a - 4096) 0#8
  else if a / 4096 = 2 then data.getD (a - (8192 + start)) 0#8 else stack.getD (a - 12288) 0#8

/-- `v₀` is any state of the kernel; only its page table is replaced. -/
theorem satisfiable (v₀ : View interface State) (words : List (Bits 32)) (ret bound : U64)
    (start out : Nat) (sixteen : words.length = 16) (inside : start + 64 ≤ 4096)
    (inside' : out + 64 ≤ 4096) (low : ret.toNat < 2 ^ 47) :
    (wideHost 0).config.Valid .manual ∧ AddConst.footprint.Valid ∧
    ∃ (v : View interface State) (m : Contents) (old : List Byte) (g₀ : Table Gpr U64),
      (g₀.get .rdi).toNat = 8192 + start ∧ (g₀.get .rdx).toNat = 8192 + out ∧
      g₀.get .rsi = bound ∧
      Call (wideHost 0).config AddConst.footprint v m 4096 words old ret g₀ := by
  let m := contents start (words.flatMap Bits.toBytes) ret.toBytes
  refine ⟨wide_valid (by decide), AddConst.footprint_valid,
    { v₀ with kernel.pages := pageMap }, m,
    (List.range 64).map fun k => m.get (8192 + out + k),
    (((Table.const 0#64).set .rsi bound).set .rdi (Bits.ofNat 64 (8192 + start))
      |>.set .rdx (Bits.ofNat 64 (8192 + out))).set .rsp 12288#64, ?_⟩
  have length : (words.flatMap Bits.toBytes).length = 64 := by rw [length_words, sixteen]
  have length' : ret.toBytes.length = 8 := size_toBytes _
  have size : code.length = 47 := rfl
  have rdi : (Bits.ofNat 64 (8192 + start)).toNat = 8192 + start := Nat.mod_eq_of_lt (by omega)
  have rdx : (Bits.ofNat 64 (8192 + out)).toNat = 8192 + out := Nat.mod_eq_of_lt (by omega)
  have rsp : (12288#64 : U64).toNat = 12288 := rfl
  have text : PointsTo pageMap.space AddConst.footprint m .execute 4096 code :=
    on_page (n := 1) (offset := 0) (by decide) (by decide) fun k lt => by
      have e : (1 * 4096 + 0 + k) / 4096 = 1 := by omega
      simp only [m, contents, Table.get_ofFn, e]
      rw [show 1 * 4096 + 0 + k - 4096 = k by omega]; rfl
  have data : PointsTo pageMap.space AddConst.footprint m .read (8192 + start) (words.flatMap Bits.toBytes) :=
    on_page (n := 2) (by decide) (by omega) fun k lt => by
      have e : (2 * 4096 + start + k) / 4096 = 2 := by omega
      simp only [m, contents, Table.get_ofFn, e]
      rw [show 2 * 4096 + start + k - (8192 + start) = k by omega]; rfl
  have room : PointsTo pageMap.space AddConst.footprint m .write (8192 + out)
      ((List.range 64).map fun k => m.get (8192 + out + k)) :=
    on_page (n := 2) (by decide) (by rw [List.length_map, List.length_range]; omega) fun k lt => by
      rw [List.length_map, List.length_range] at lt
      simp [List.getD_eq_getElem?_getD, lt]
  have slot : PointsTo pageMap.space AddConst.footprint m .read 12288 ret.toBytes :=
    on_page (n := 3) (offset := 0) (by decide) (by omega) fun k lt => by
      have e : (3 * 4096 + 0 + k) / 4096 = 3 := by omega
      simp only [m, contents, Table.get_ofFn, e]
      rw [show 3 * 4096 + 0 + k - 12288 = k by omega]; rfl
  refine ⟨by simpa [Table.get_set'] using rdi, by simpa [Table.get_set'] using rdx,
    by simp [Table.get_set'], ⟨text, by omega, sixteen, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_,
    low, apart, ⟨rfl, rfl⟩, fun _ => by kernel_rfl, fun _ => by kernel_rfl, fun _ => by kernel_rfl⟩⟩
  all_goals simp only [Table.get_set', reduceCtorEq, ite_true, ite_false, rdi, rdx, rsp]
  · exact data
  · omega
  · exact room
  · omega
  · omega
  · exact slot
  · decide
  · omega

end Kernels.Compact
