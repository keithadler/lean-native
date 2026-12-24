import LeanNative.Roadmap.Loop.WrapStream
import LeanNative.Roadmap.Loop.WrapOwnWitness
import LeanNative.Roadmap.Loop.WrapSearchExample

/-!
# Concrete calls that give a message of 1024 bytes away

Every premise of `ComputesStream` is met by these calls, for the model `askModel` of the runtime. With
count 1 the caller has the only reference; with count 2 or 0 the object is shared or persistent.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots)

abbrev streamV : Owned := streamOwned "cipher" "cipher_original" "cipher_inner" (some .zeroext)

def streamModule : LLVMModule :=
  let M := wrapInto streamV.inner (lowerModule (streamInto chachaS))
  { M with fns := M.fns ++ [lower (streamOwn chachaS), wrapOwn streamV] }

theorem streamModule_placed :
    streamV.placed (streamInto chachaS) (streamOwn chachaS) streamModule = true := by decide +kernel

def someKey : Vector UInt32 8 := #v[1, 2, 3, 4, 5, 6, 7, 8]
def someNonce : Vector UInt32 3 := #v[9, 10, 11]
@[irreducible] def someMsg : ByteArray := ⟨(Array.range 1024).map fun i => i.toUInt8⟩

theorem someMsg_size : someMsg.size = 1024 := by
  unfold someMsg; exact (Array.size_map ..).trans Array.size_range

/-- The message at 4096 with count `rc`, the key at 8192, the nonce at 12288; the bytes of the message are
in `m`. -/
def streamOver (m : ByteMem) (rc : Nat) : ByteMem :=
  let m := ((putArray (putArray m 8192 someKey.toArray) 12288 someNonce.toArray).writeBytesAt 4096
    (firstWord 248 1)).writeBytesAt 4096 (word4 rc)
  (m.writeBytesAt 4104 (word8 1024)).writeBytesAt 4112 (word8 1024)

def streamBlocks : ByteMem :=
  { allocs := [⟨4096, 1048, 16, true⟩, ⟨8192, 88, 16, true⟩, ⟨12288, 48, 16, true⟩], nextAlloc := 16384 }

def streamMem (rc : Nat) : ByteMem :=
  streamOver (streamBlocks.writeBytesAt 4120 (someMsg.data.toList.map fun x => .init x.toBitVec)) rc

theorem write_congr {m m' : ByteMem} {a : Nat} (h : m.readByte a = m'.readByte a) (p : Nat)
    (l : List MemByte) : (m.writeBytesAt p l).readByte a = (m'.writeBytesAt p l).readByte a := by
  induction l generalizing m m' p with
  | nil => exact h
  | cons c l ih => exact ih (by rw [readByte_writeAt, readByte_writeAt, h]) _

theorem msg_length : (someMsg.data.toList.map fun x => MemByte.init x.toBitVec).length = 1024 := by
  rw [List.length_map, Array.length_toList]; exact someMsg_size

/-- Outside of the message its bytes do not matter. -/
theorem stream_small (rc : Nat) {a : Nat} (h : a < 4120 ∨ 5144 ≤ a) :
    (streamMem rc).readByte a = (streamOver streamBlocks rc).readByte a := by
  unfold streamMem streamOver putArray putHead
  repeat refine write_congr ?_ _ _
  exact readByte_writeBytes_outside _ _ _ _ (by rw [msg_length]; omega)

theorem stream_word (rc : Nat) {p n : Nat} (h : p + n ≤ 4120 ∨ 5144 ≤ p) :
    (streamMem rc).readBytesAt p n = (streamOver streamBlocks rc).readBytesAt p n :=
  readBytes_congr fun a h1 h2 => stream_small rc (by omega)

theorem readByte_written : ∀ (l : List MemByte) (m : ByteMem) (p i : Nat) (h : i < l.length),
    (m.writeBytesAt p l).readByte (p + i) = l[i]
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | c :: l, m, p, 0, _ => by
    show ((m.writeAt p c).writeBytesAt (p + 1) l).readByte (p + 0) = c
    rw [readByte_writeBytes_outside _ _ _ _ (by omega), readByte_writeAt, Nat.add_zero, ite_eq_left rfl]
  | c :: l, m, p, i + 1, h => by
    show ((m.writeAt p c).writeBytesAt (p + 1) l).readByte (p + (i + 1)) = l[i]'(Nat.lt_of_succ_lt_succ h)
    rw [show p + (i + 1) = p + 1 + i by omega]
    exact readByte_written l _ _ _ _

theorem streamMem_allocs (rc : Nat) :
    (streamMem rc).allocs = [⟨4096, 1048, 16, true⟩, ⟨8192, 88, 16, true⟩, ⟨12288, 48, 16, true⟩] ∧
      (streamMem rc).nextAlloc = 16384 := by
  simp only [streamMem, streamOver, streamBlocks, putArray, (writeBytes_allocs _ _ _).1, (writeBytes_allocs _ _ _).2,
    (putHead_cells _ _ _ _ _).1, (putHead_cells _ _ _ _ _).2, and_self]

theorem streamMem_wf (rc : Nat) : WF (streamMem rc) := by
  have e := (streamMem_allocs rc).1
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> (unfold Sane; decide)
  · rw [e]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Apart, false_implies, implies_true, List.Pairwise.nil, and_true]
    decide

theorem streamMem_room (rc : Nat) {r : Nat} (h : 16384 + r < 2 ^ 64) : BumpRoom r (streamMem rc) := by
  obtain ⟨e1, e2⟩ := streamMem_allocs rc
  refine ⟨fun k hk => ?_, by rw [e2]; exact h⟩
  rw [e1] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rw [e2]
  rcases hk with rfl | rfl | rfl <;> decide

theorem streamMem_live (rc : Nat) :
    (∃ b ∈ (streamMem rc).allocs, b.base = (4096 : Ptr).toNat ∧ 1048 ≤ b.size) ∧
    (∃ b ∈ (streamMem rc).allocs, b.base = (8192 : Ptr).toNat ∧ 88 ≤ b.size) ∧
    (∃ b ∈ (streamMem rc).allocs, b.base = (12288 : Ptr).toNat ∧ 48 ≤ b.size) := by
  rw [(streamMem_allocs rc).1]
  exact ⟨⟨_, .head _, rfl, by decide⟩, ⟨_, .tail _ (.head _), rfl, by decide⟩,
    ⟨_, .tail _ (.tail _ (.head _)), rfl, by decide⟩⟩

theorem stream_key (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 2) :
    Object (streamMem rc) 8192 8 someKey.toArray.size (slots someKey.toArray) := by
  refine ⟨(streamMem_live rc).2.1, by decide, ?_, by decide, by decide +kernel, fun i hi => ?_⟩
  · refine (congrArg _ (stream_word rc (p := 8192 + 8) (n := 8) (by omega))).trans ?_
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · refine (stream_small rc (a := 8192 + 24 + i) (by omega)).trans ?_
    revert i; rcases h with rfl | rfl | rfl <;> decide +kernel

theorem stream_nonce (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 2) :
    Object (streamMem rc) 12288 8 someNonce.toArray.size (slots someNonce.toArray) := by
  refine ⟨(streamMem_live rc).2.2, by decide, ?_, by decide, by decide +kernel, fun i hi => ?_⟩
  · refine (congrArg _ (stream_word rc (p := 12288 + 8) (n := 8) (by omega))).trans ?_
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · refine (stream_small rc (a := 12288 + 24 + i) (by omega)).trans ?_
    revert i; rcases h with rfl | rfl | rfl <;> decide +kernel

theorem byte_of (b : ByteArray) {i : Nat} (hi : i < b.size)
    (h : i < (b.data.toList.map fun x => MemByte.init x.toBitVec).length) :
    (b.data.toList.map fun x => MemByte.init x.toBitVec)[i] = .init (getB b i).toBitVec := by
  rw [List.getElem_map, Array.getElem_toList]
  unfold getB
  rw [dite_eq_left hi]
  rfl

theorem stream_msg_bytes (rc : Nat) : Holds (streamMem rc) (4096 + 24) someMsg := by
  intro i hi
  have hi' : i < 1024 := someMsg_size ▸ hi
  have w8 (n) : (word8 n).length = 8 := rfl
  have w4 (n) : (word4 n).length = 4 := rfl
  have w1 (t e) : (firstWord t e).length = 8 := rfl
  unfold streamMem streamOver putArray putHead
  repeat rw [readByte_writeBytes_outside _ _ _ _ (.inr (by simp only [w8, w4, w1]; omega))]
  repeat rw [readByte_writeBytes_outside _ _ _ _ (.inl (by omega))]
  exact (readByte_written _ _ _ _ (by rw [msg_length]; exact hi')).trans (byte_of someMsg hi _)

theorem stream_msg (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 2) :
    Object (streamMem rc) 4096 1 someMsg.size someMsg := by
  refine ⟨?_, by decide, ?_, by decide, (Nat.mul_one _).symm, stream_msg_bytes rc⟩
  · rw [someMsg_size]; exact (streamMem_live rc).1
  · rw [someMsg_size]
    refine (congrArg _ (stream_word rc (p := 4096 + 8) (n := 8) (by omega))).trans ?_
    rcases h with rfl | rfl | rfl <;> decide +kernel

def askRt : Runtime (withAsk bump) := askModel bump rfl
theorem askRt_asks : Asks (withAsk bump) askRt.refs := askModel_asks bump rfl

theorem stream_refs (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 2) : askRt.refs.Refs (streamMem rc) [4096] := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨b, b1, b2, b3⟩ := (streamMem_live rc).1
  exact ⟨⟨b, b1, b2, by omega⟩, rc, by rcases h with rfl | rfl | rfl <;> decide +kernel⟩

/-- **A call**, for any function that the kernel computes. -/
theorem stream_call {f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray} (hf : Encrypts f)
    (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 2) :
    Hands (withAsk bump) askRt streamModule { mem := streamMem rc } "cipher" [.ptr 8192, .ptr 12288, .ptr 4096]
      4096 [] (f someKey someNonce someMsg) :=
  (stream_placed hf "cipher" askRt askRt_asks "cipher_original" "cipher_inner" _ streamModule streamModule_placed
    { mem := streamMem rc } (streamMem_wf rc) 8192 12288 4096 someKey someNonce someMsg (stream_key rc h)
    (stream_nonce rc h) (stream_msg rc h) [] (stream_refs rc h)
    (streamMem_room rc (by rw [someMsg_size]; decide))).1 (by rw [someMsg_size]; decide)

end LeanNative.Loop.Demo
