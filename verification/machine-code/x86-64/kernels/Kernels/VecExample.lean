module

public import Kernels.AddConst
public import Kernels.WideHost
public import Kernels.Example

/-! The assumptions of `AddConst.Call` can be met together, on a machine that the model calls valid,
for every array of at most 1008 words, at every offset from a multiple of 64. -/

@[expose] public section
namespace Kernels.AddConst
open X86 X86.User X86.User.Linux

def footprint : Footprint := ⟨fun _ => True, fun a => a / 4096 = 2, fun a => a / 4096 = 1⟩

theorem footprint_valid : footprint.Valid := fun _ e =>
  ⟨trivial, fun e' => by have : _ = 1 := e; have : _ = 2 := e'; omega⟩

/-- Code in page 1, data in page 2 and the stack in page 3, each in the frame of the same number. -/
def pageMap : PageMap := .ofFn fun n =>
  if n = 1 then some ⟨1, true, false, true, .normal⟩
  else if n = 2 ∨ n = 3 then some ⟨n, true, true, false, .normal⟩ else none

theorem lookup_same {kind : AccessKind} {la a : Nat} (found : pageMap.space.lookup kind la = some a) :
    a = la := by
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  have mapped := Option.eq_some_of_filter_eq_some mapped
  have : m.frame = la / pageBytes := by
    simp only [PageMap.space, pageMap, Table.get_ofFn] at mapped
    split at mapped
    · next e => cases mapped; exact e.symm
    · split at mapped
      · cases mapped; rfl
      · cases mapped
  show m.frame * pageBytes + la % pageBytes = la
  rw [this, Nat.mul_comm]
  exact Nat.div_add_mod ..

theorem apart : pageMap.space.Apart := fun _ _ _ _ _ e e' =>
  (lookup_same e).symm.trans (lookup_same e')

theorem on_page {m : Contents} {kind : AccessKind} {n offset : Nat} {bytes : List Byte}
    (use : (kind, n) ∈ [(.execute, 1), (.read, 2), (.write, 2), (.read, 3)])
    (few : offset + bytes.length ≤ 4096)
    (holds : ∀ k < bytes.length, m.get (n * 4096 + offset + k) = bytes.getD k 0#8) :
    PointsTo pageMap.space footprint m kind (n * 4096 + offset) bytes where
  byte k b at_ := by
    have ⟨small, is⟩ := List.getElem?_eq_some_iff.1 at_
    have where_ : (n * 4096 + offset + k) / pageBytes = n := by unfold pageBytes; omega
    have place : n * pageBytes + (n * 4096 + offset + k) % pageBytes = n * 4096 + offset + k := by
      unfold pageBytes; omega
    refine ⟨n * 4096 + offset + k, ?_, ?_, ?_⟩
    · rw [AddressSpace.lookup, where_]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at use
      rcases use with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact congrArg some place
    · rw [holds k small, List.getD, at_]; rfl
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at use
      rcases use with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact where_
      · trivial
      · exact ⟨trivial, where_⟩
      · trivial

def contents (offset : Nat) (data stack : List Byte) : Contents := .ofFn fun a =>
  if a / 4096 = 1 then code.getD (a - 4096) 0#8
  else if a / 4096 = 2 then data.getD (a - (8192 + offset)) 0#8 else stack.getD (a - 12288) 0#8

/-- `v₀` is any state of the kernel; only its page table is replaced. -/
theorem satisfiable (v₀ : View interface State) (words : List (Bits 32)) (ret : U64) (offset : Nat)
    (near : offset < 64) (few : words.length ≤ 1008) (low : ret.toNat < 2 ^ 47) :
    (wideHost 0).config.Valid .manual ∧ footprint.Valid ∧
    ∃ (v : View interface State) (m : Contents) (g₀ : Table Gpr U64),
      (g₀.get .rdi).toNat = 8192 + offset ∧
      Call (wideHost 0).config footprint v m 4096 words ret g₀ := by
  refine ⟨wide_valid (by decide), footprint_valid,
    { v₀ with kernel.pages := pageMap }, contents offset (words.flatMap Bits.toBytes) ret.toBytes,
    ((Table.const 0#64).set .rsi (Bits.ofNat 64 words.length)).set .rdi (Bits.ofNat 64 (8192 + offset))
      |>.set .rsp 12288#64, ?_⟩
  have length : (words.flatMap Bits.toBytes).length = 4 * words.length := length_words words
  have length' : ret.toBytes.length = 8 := size_toBytes _
  have size : code.length = 65 := rfl
  have rdi : (Bits.ofNat 64 (8192 + offset)).toNat = 8192 + offset := Nat.mod_eq_of_lt (by omega)
  have rsp : (12288#64 : U64).toNat = 12288 := rfl
  have array {kind} (use : (kind, 2) ∈ [(.execute, 1), (.read, 2), (.write, 2), (.read, 3)]) :
      PointsTo pageMap.space footprint (contents offset (words.flatMap Bits.toBytes) ret.toBytes)
        kind (8192 + offset) (words.flatMap Bits.toBytes) :=
    on_page (n := 2) use (by omega) fun k lt => by
      have e : (2 * 4096 + offset + k) / 4096 = 2 := by omega
      simp only [contents, Table.get_ofFn, e]
      rw [show 2 * 4096 + offset + k - (8192 + offset) = k by omega]; rfl
  refine ⟨by simpa [Table.get_set'] using rdi, ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, low,
    apart, ⟨rfl, rfl⟩, fun _ => by kernel_rfl, fun _ => by kernel_rfl⟩⟩
  all_goals try simp only [Table.get_set', reduceCtorEq, ite_true, ite_false, rdi, rsp]
  · exact on_page (n := 1) (offset := 0) (by decide) (by decide) fun k lt => by
      have e : (1 * 4096 + 0 + k) / 4096 = 1 := by omega
      simp only [contents, Table.get_ofFn, e]
      rw [show 1 * 4096 + 0 + k - 4096 = k by omega]; rfl
  · exact array (by decide)
  · exact array (by decide)
  · omega
  · omega
  · exact on_page (n := 3) (offset := 0) (by decide) (by omega) fun k lt => by
      have e : (3 * 4096 + 0 + k) / 4096 = 3 := by omega
      simp only [contents, Table.get_ofFn, e]
      rw [show 3 * 4096 + 0 + k - 12288 = k by omega]; rfl
  · decide
  · omega

end Kernels.AddConst
