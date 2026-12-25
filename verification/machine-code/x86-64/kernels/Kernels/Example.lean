module

public import Kernels.Sum
public import Kernels.Crc32c

/-! The assumptions of `Call` can be met: code, array and stack in one page each. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.Linux

def page (bytes : List Byte) (a : Nat) : Byte := bytes.getD (a % 4096) 0#8

def pages (code data stack : List Byte) : Contents := .ofFn fun a =>
  if a / 4096 = 1 then page code a else if a / 4096 = 2 then page data a else page stack a

def footprint : Footprint := ⟨fun _ => True, fun _ => False, fun a => a / 4096 = 1⟩

theorem in_page {space : AddressSpace} {m : Contents} {kind : AccessKind} {n : Nat}
    {bytes : List Byte} (mapped : space.get n = some ⟨n, true, true, true, none⟩)
    (few : bytes.length ≤ 4096) (holds : ∀ a, a / 4096 = n → m.get a = page bytes a)
    (use : kind = .read ∨ kind = .execute ∧ n = 1) :
    PointsTo space footprint m kind (n * 4096) bytes where
  byte k b at_ := by
    have ⟨small, is⟩ := List.getElem?_eq_some_iff.1 at_
    have where_ : (n * 4096 + k) / pageBytes = n := by unfold pageBytes; omega
    have rest : (n * 4096 + k) % pageBytes = k := by unfold pageBytes; omega
    refine ⟨n * 4096 + k, ?_, ?_, ?_⟩
    · rw [AddressSpace.lookup, where_, rest, mapped]
      rcases use with rfl | ⟨rfl, _⟩ <;> rfl
    · rw [holds _ where_, page, show (n * 4096 + k) % 4096 = k from rest, List.getD, at_]; rfl
    · rcases use with rfl | ⟨rfl, rfl⟩
      · trivial
      · exact where_

/-- For any code, words and low return address that fit in a page each. -/
theorem Call.satisfiable (h : UserConfig) (v : View interface State) (code : List Byte)
    (words : List U64) (ret : U64)
    (mapped : ∀ n ∈ [1, 2, 3], v.kernel.space.get n = some ⟨n, true, true, true, none⟩)
    (small : code.length ≤ 4096) (few : (words.flatMap Bits.toBytes).length ≤ 4096)
    (count : words.length ≤ 512) (low : ret.toNat < 2 ^ 47) :
    ∃ g₀, Call h footprint v
      (pages code (words.flatMap Bits.toBytes) ret.toBytes) code 4096 words ret g₀ := by
  refine ⟨((Table.const 0#64).set .rsi (Bits.ofNat 64 words.length)).set .rdi 8192#64
    |>.set .rsp 12288#64, ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, low⟩⟩
  all_goals try simp only [Table.get_set', reduceCtorEq, ite_true, ite_false]
  · exact in_page (n := 1) (mapped 1 (by decide)) small
      (fun a e => by simp [pages, e]) (.inr ⟨rfl, rfl⟩)
  · exact in_page (n := 2) (mapped 2 (by decide)) few
      (fun a e => by simp [pages, e]) (.inl rfl)
  · simp; omega
  · decide
  · exact in_page (n := 3) (mapped 3 (by decide)) (by simp [Bits.toBytes])
      (fun a e => by simp [pages, e]) (.inl rfl)
  · decide
  · decide

theorem footprint_valid : footprint.Valid := fun _ _ => ⟨trivial, id⟩

end Kernels
