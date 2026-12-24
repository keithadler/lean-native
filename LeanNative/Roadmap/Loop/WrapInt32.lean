import LeanNative.Roadmap.Loop.ParWitness
import LeanNative.Roadmap.Loop.WrapExamples

/-!
# A bound on the data that comes from the type

A best run over signed words may be split into chunks only if no sum leaves the range. For an
`Array Int32` this needs no look at the data: a slot holds `2 * u + 1` for a 32-bit `u`, so the number
in it is at most `2 ^ 31` in size (`Int32.minValue` has exactly this size), and `2 ^ 30` of them sum up to
at most `2 ^ 61`. `ArgsRep` gives the bytes and nothing about their meaning (`bytes_say_nothing`); the
bound comes from the premise that the bytes are `slots32 a` for some `a : Array Int32`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (ptrTy startName)
open LeanNative.LoopABI (Ptr offset Object)
open Demo

attribute [local irreducible] readLE

/-- The payload of an `Array Int32`: Lean boxes the unsigned word with the same bits. -/
def slots32 (a : Array Int32) : ByteArray := Walsh.slots (a.map Int32.toUInt32)

/-- Element `i` as an integer. -/
def elt (a : Array Int32) (i : Nat) : Int := (a[i]?.getD 0).toInt

@[simp] theorem size_slots32 (a : Array Int32) : (slots32 a).size = a.size * 8 := by
  rw [slots32, Walsh.size_slots, Array.size_map]

theorem rd_slots32 (a : Array Int32) {i : Nat} (h : i < a.size) :
    rd .i64 (slots32 a) i = box32 (a[i]?.getD 0).toBitVec := by
  refine (Walsh.rd_slots _ (by rwa [Array.size_map])).trans (congrArg box32 ?_)
  simp only [_root_.Walsh.val, Array.getElem?_map, Array.getElem?_eq_getElem h, Option.map_some,
    Option.getD_some]
  rfl

/-- **The bound.** No premise on the data. -/
theorem elt_bound (a : Array Int32) (i : Nat) :
    -((2 ^ 31 : Nat) : Int) ≤ elt a i ∧ elt a i ≤ (2 ^ 31 : Nat) := by
  have h1 := (a[i]?.getD 0).toBitVec.toInt_lt
  have h2 := (a[i]?.getD 0).toBitVec.le_toInt
  have e : elt a i = (a[i]?.getD 0).toBitVec.toInt := rfl
  rw [e]; omega

/-- Unboxing a slot and extending by sign gives the element. -/
theorem unbox_signed (v : BitVec 32) :
    ((box32 v >>> 1).setWidth 32).signExtend 64 = BitVec.ofInt 64 v.toInt := by
  rw [unbox_box]; rfl

/-! ## The reduction on boxed words -/

/-- Best run of the numbers in an array of boxed 32-bit words: sum, best prefix, best suffix, best run. -/
def bestRun32P : Par where
  name := "k1p_best_run_i32"
  params := [.bytes]
  count := .bin .lshr (v64 0) (Demo.c64 3)
  elem := .seq (.load .i64 20 (.inp 0) (.bin .shl (v64 3) (Demo.c64 3)))
    (.set .i64 21 (.conv true .i64 (.conv false .i32 (.bin .lshr (v64 20) (Demo.c64 1)))))
  kind := .reduce [0, low, low, low] [v64 21, v64 21, v64 21, v64 21] maxJoin

theorem bestRun32_ok : (bestRun32P.ok 1 && bestRun32P.ok 3 && bestRun32P.ok 8) = true := by
  decide +kernel

theorem bestRun32_rounds (a : Array Int32) (h : a.size < 2 ^ 61) :
    bestRun32P.rounds [.bytes (slots32 a)] = a.size := by
  show ((BitVec.ofNat 64 (slots32 a).size) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, size_slots32]
  omega

theorem bestRun32_round (a : Array Int32) (h : a.size < 2 ^ 60) {i : Nat} (hi : i < a.size) :
    (bestRun32P.after 0 [.bytes (slots32 a)] i).ok = true ∧
    bestRun32P.value [v64 21, v64 21, v64 21, v64 21] [.bytes (slots32 a)] i =
      (Sm.one (elt a i)).words := by
  let s := bestRun32P.before 0 [.bytes (slots32 a)] i
  have hs : s.ok = true := rfl
  have hx : (s.vars.get (.i64, 3)).toNat = i := by
    show (BitVec.ofNat 64 i).toNat = i
    rw [BitVec.toNat_ofNat]; omega
  have hz := size_slots32 a
  have e1 := exec_load (inp := inputBuf [.bytes (slots32 a)]) (s := s) (w := .i64) (x := 20)
    (src := .inp 0) (off := .bin .shl (v64 3) (Demo.c64 3)) (i := i)
    (EvN.shl (k := 3) (EvN.var hx) (by decide) (by omega))
    (show i * 8 + 8 ≤ (slots32 a).size by omega)
  have e2 : bestRun32P.after 0 [.bytes (slots32 a)] i = _ :=
    congrArg (Stmt.exec (inputBuf [.bytes (slots32 a)])
      (.set .i64 21 (.conv true .i64 (.conv false .i32 (.bin .lshr (v64 20) (Demo.c64 1)))))) e1
  refine ⟨by rw [e2]; exact hs, ?_⟩
  have e3 : ((rd .i64 (slots32 a) i >>> 1).setWidth 32).signExtend 64 = BitVec.ofInt 64 (elt a i) := by
    rw [rd_slots32 a hi]; exact unbox_signed _
  have : bestRun32P.value [v64 21, v64 21, v64 21, v64 21] [.bytes (slots32 a)] i =
      List.replicate 4 (((rd .i64 (slots32 a) i >>> 1).setWidth 32).signExtend 64) := by
    unfold Par.value; rw [e2]; rfl
  rw [this, e3]; rfl

/-- **The premise of the parallel theorem**, for every array of at most `2 ^ 30` elements. The summary of
a range is the one over the integers. -/
theorem bestRun32_splits (a : Array Int32) (h : a.size ≤ 2 ^ 30) :
    Splits (bestRun32P.joinW maxJoin) [0, low, low, low]
      (bestRun32P.value [v64 21, v64 21, v64 21, v64 21] [.bytes (slots32 a)])
      (bestRun32P.rounds [.bytes (slots32 a)])
      fun i j => (Sm.fold (elt a) (List.range' i (j - i))).words := by
  rw [bestRun32_rounds a (by omega)]
  have rng : ∀ {i j : Nat}, ∀ k ∈ List.range' i (j - i),
      -((2 ^ 31 : Nat) : Int) ≤ elt a k ∧ elt a k ≤ (2 ^ 31 : Nat) := fun k _ => elt_bound a k
  have len : ∀ {i j : Nat}, j ≤ a.size → (List.range' i (j - i)).length * 2 ^ 31 ≤ 2 ^ 61 := by
    intro i j hj; rw [List.length_range']; omega
  refine ⟨fun i _ => ?_, fun i j h1 h2 => ?_, fun i j k h1 h2 h3 => ?_⟩
  · rw [Nat.sub_self]; exact (by decide +kernel : Sm.unit.words = [0, low, low, low])
  · have hj := elt_bound a j
    rw [(bestRun32_round a (by omega) h2).2]
    refine (maxJoin_words (by exact_mod_cast len (i := i) (by omega)) (by decide)
      (Sm.fold_in rng (len (by omega))) (k := (2 ^ 31 : Nat))
      (.inr (by simp only [Sm.one]; omega))).trans ?_
    rw [show j + 1 - i = (j - i) + 1 by omega, List.range'_1_concat, show i + (j - i) = j by omega]
    simp only [Sm.fold, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
  · refine (maxJoin_words (by exact_mod_cast len (i := i) (by omega))
      (by exact_mod_cast len (i := j) h3) (Sm.fold_in rng (len (by omega)))
      (Sm.fold_in rng (len h3))).trans ?_
    rw [Sm.fold_append (B := 2 ^ 31) (fun k _ => elt_bound a k) (len (by omega))]
    have := List.range'_append (s := i) (m := j - i) (n := k - j) (step := 1)
    rw [Nat.one_mul, show i + (j - i) = j by omega, show j - i + (k - j) = k - i by omega] at this
    rw [this]

/-- What the reduction leaves: the summary over the integers, no sum has wrapped. -/
theorem bestRun32_value (a : Array Int32) (h : a.size ≤ 2 ^ 30) :
    bestRun32P.seq.denote [.bytes (slots32 a)] =
      .buf (enc (Sm.fold (elt a) (List.range a.size)).words) := by
  have F := Par.seq_fold (P := bestRun32P) (join := maxJoin) rfl (by decide +kernel)
    (xs := [.bytes (slots32 a)]) rfl
  have S := (bestRun32_splits a h).fold (a := 0) a.size
    (by rw [bestRun32_rounds a (by omega)]; omega)
  rw [F.res, bestRun32_rounds a (by omega)]
  unfold Par.foldW
  rw [Nat.sub_zero, S, Nat.zero_add, Nat.sub_zero, List.range_eq_range']

theorem bestRun32_inBounds (a : Array Int32) (h : a.size ≤ 2 ^ 30) :
    bestRun32P.seq.inBounds [.bytes (slots32 a)] = true :=
  (Par.seq_fold (P := bestRun32P) (join := maxJoin) rfl (by decide +kernel)
    (xs := [.bytes (slots32 a)]) rfl).ok.mpr fun j _ hj =>
      (bestRun32_round a (by omega) (by rwa [bestRun32_rounds a (by omega)] at hj)).1

/-! ## From the Lean object to `ArgsRep` -/

/-- The payload of a live object is a borrowed array. -/
theorem _root_.LeanNative.LoopABI.Object.borrowed {m : ByteMem} {p : Ptr} {s n : Nat} {b : ByteArray}
    (o : Object m p s n b) (hm : WF m) (hb : b.size < 2 ^ 63) :
    Borrowed m (p + 24) b := by
  obtain ⟨k, hk, h1, h2⟩ := o.live
  have hs := (hm.sane k hk).2.2
  have e : (p + 24).toNat = p.toNat + 24 ∨ b.size = 0 := by
    by_cases h0 : b.size = 0
    · exact .inr h0
    · exact .inl (by rw [BitVec.toNat_add]; show (_ + 24) % _ = _; omega)
  refine ⟨hb, fun h => ⟨k, hk, ?_⟩, ?_⟩
  · have := e.resolve_right h; omega
  · rcases e with e | e
    · rw [e]; exact o.payload
    · intro i hi; omega

/-- **`ArgsRep` carries the fact**, with `slots32 a` as its bytes: from a well-typed array object. -/
theorem argsRep32 {m : ByteMem} (hm : WF m) {p : Ptr} {a : Array Int32}
    (ho : Object m p 8 a.size (slots32 a)) (h : a.size ≤ 2 ^ 30) :
    ArgsRep m bestRun32P.params [.bytes (slots32 a)]
      [.ptr (p + 24), .bits .i64 (BitVec.ofNat 64 (slots32 a).size)] :=
  .bytes _ _ (ho.borrowed hm (by rw [size_slots32]; omega)) .nil

/-- **The parallel best run of an `Array Int32`** of at most `2 ^ 30` elements: any contents, any number
of chunks, any schedule. The only premise on the data is that `p` is an object that holds `a`. -/
theorem bestRun32_correct {A : Allocator} {M : LLVMModule} {W : Nat} {e : BitVec 64}
    (hL : Par.Linked M bestRun32P W) (st : ExecState)
    (T : Threads A M st.globals (startName bestRun32P.name) e)
    (he : st.globals.lookup (startName bestRun32P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF st.mem) {p : Ptr} {a : Array Int32} (ho : Object st.mem p 8 a.size (slots32 a))
    (h : a.size ≤ 2 ^ 30) {q : BitVec 64}
    (hl : Lent st.mem [.bytes (slots32 a)]
      [.ptr (p + 24), .bits .i64 (BitVec.ofNat 64 (slots32 a).size)] q 32)
    (hr : A.Room (W * T.cost + allocCost (bestRun32P.ctlSize W)) st.mem) :
    ∃ F m', Fills st.mem (.buf (enc (Sm.fold (elt a) (List.range a.size)).words)) q 32 m' ∧
      ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy bestRun32P.name
        [.ptr (p + 24), .bits .i64 (BitVec.ofNat 64 (slots32 a).size), .ptr q, .bits .i64 32] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr q)) := by
  have := Par.correct_reduce (P := bestRun32P) (join := maxJoin) rfl hL st T he hal hm
    (argsRep32 hm ho h) (bestRun32_inBounds a h) (bestRun32_splits a h) hl hr
  unfold Par.RunsAsSeq at this
  rw [bestRun32_value a h] at this
  obtain ⟨F, m', h1, _, h2⟩ := this
  exact ⟨F, m', h1, h2⟩

/-! ## Concrete arrays -/

namespace Demo

/-- Elements 5, `Int32.minValue`, 3, `Int32.maxValue`, -1. -/
def fiveInts : Array Int32 := #[5, -2147483648, 3, 2147483647, -1]

/-- The object at 4096 and a buffer of 40 bytes at 8192. -/
def intsMem : ByteMem :=
  let m := objMem 1 246 0 8 5 5 (slots32 fiveInts)
  { m with allocs := ⟨8192, 40, 8, true⟩ :: m.allocs, nextAlloc := 8232 }

theorem intsMem_allocs : intsMem.allocs = [⟨8192, 40, 8, true⟩, ⟨4096, 24 + 8 * 5, 16, true⟩] :=
  congrArg (_ :: ·) (objMem_allocs 1 246 0 8 5 5 (slots32 fiveInts)).1

theorem intsMem_wf : WF intsMem := by
  refine ⟨?_, ?_⟩ <;> rw [intsMem_allocs]
  · intro k h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by decide, by decide, by decide⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide, by decide, by decide⟩
  · exact List.pairwise_cons.mpr ⟨fun k h => by
      obtain rfl := List.mem_singleton.mp h
      exact Or.inr (by decide), List.pairwise_singleton _ _⟩

theorem intsMem_object : Object intsMem 4096 8 fiveInts.size (slots32 fiveInts) := by
  refine ⟨⟨⟨4096, 24 + 8 * 5, 16, true⟩, by rw [intsMem_allocs]; decide, rfl, by decide +kernel⟩,
    by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
  unfold Holds; decide +kernel

theorem intsMem_room {r : Nat} (h : r < 2 ^ 63) : BumpRoom r intsMem :=
  ⟨fun k h => by
    rw [intsMem_allocs] at h
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h
      decide, by show max 8232 4096 + r < _; omega⟩

/-- Every premise of `bestRun32_correct` is met: three threads, whichever are refused and however the others interleave. -/
theorem fiveInts_threads (refuse : BitVec 64 → ByteMem → Bool) (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) :
    ∃ F m', Fills intsMem (.buf (enc (Sm.fold (elt fiveInts) (List.range fiveInts.size)).words)) 8200 32 m' ∧
      ∀ f, F ≤ f → ∀ dst, runCallWith (bestRun32P.parModule 3) f
        { mem := intsMem, globals := startAt bestRun32P } (some dst) .ccc ptrTy bestRun32P.name
        [.ptr (4096 + 24), .bits .i64 (BitVec.ofNat 64 (slots32 fiveInts).size), .ptr 8200, .bits .i64 32]
        (sys bestRun32P 3 refuse mix).oracle =
          .inr (bindReg { mem := m', globals := startAt bestRun32P } dst (.ptr 8200)) :=
  bestRun32_correct (Par.ok_linked (by decide +kernel)) { mem := intsMem, globals := startAt bestRun32P }
    schedThreads (by simp [startAt]) sys_heap
    intsMem_wf intsMem_object (by decide)
    (fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide +kernel, fun q h => by
      have e : (slots32 fiveInts).size ≠ 0 := by decide +kernel
      have h : q ∈ [4096#64 + 24] := by
        simp only [inputPtrs, ite_eq_right e] at h; exact h
      obtain rfl := List.mem_singleton.mp h
      unfold In; decide⟩) (intsMem_room (by show _ * 0 + _ < _; decide +kernel))

/-- Its value: sum 6, best prefix 7, best suffix `2^31 + 1`, best run `3 + (2^31 - 1)`. -/
theorem fiveInts_value : Sm.fold (elt fiveInts) (List.range fiveInts.size) =
    ⟨6, 7, 2147483649, 2147483650⟩ := by decide +kernel

/-- `Int32.minValue` has size `2 ^ 31`: the bound with `<` is false. -/
theorem elt_bound_tight : elt fiveInts 1 = -(2 ^ 31) := by decide +kernel

/-- Two words `-2^63`. -/
def farWords : ByteArray := ofWords [-(2 ^ 63), -(2 ^ 63)]

theorem farWords_object : Object (objMem 1 248 1 1 16 16 farWords) 4096 1 16 farWords := by
  refine ⟨⟨⟨4096, 24 + 1 * 16, 16, true⟩, by rw [(objMem_allocs ..).1]; decide, rfl, by decide +kernel⟩,
    by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
  unfold Holds; decide +kernel

/-- **`ArgsRep` alone does not give the bound.** `farWords` is a borrowed array like any other, and there
two threads and one loop differ. -/
theorem bytes_say_nothing : ∃ (m : ByteMem) (b : ByteArray) (vs : List LLVMVal), WF m ∧
    ArgsRep m maxSubarrayP.params [.bytes b] vs ∧
    maxSubarrayP.parDenote 2 [.bytes b] ≠ maxSubarrayP.seq.denote [.bytes b] :=
  have hm := objMem_wf 1 248 1 1 16 16 farWords (by decide)
  ⟨_, farWords, _, hm, .bytes _ _ (farWords_object.borrowed hm (by decide +kernel)) .nil,
    maxSubarray_wraps⟩

end Demo

end LeanNative.Loop
