import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Roadmap.Loop.WrapInt32
import LeanNative.Roadmap.Loop.MaxSubLanesMain
import LeanNative.Roadmap.Loop.SieveProof

/-!
# Functions that return a word

`word_placed` is `wrap_correct` for a kernel that returns a word: what is left is one statement about
values. Three instances:

* `ints_placed`: `MaxSub.maxSubarray : Array Int32 → Int64`, by the kernel with 16 lanes, for arrays of
  at most `2 ^ 32` elements. No premise on the elements.
* `sum_placed`: `DivisorSum.divisorSum : UInt64 → UInt64`, for every word. The guard is `true`.
* `sieve_placed`: the same function by the kernel with the 32-bit sieve, which the driver uses.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- What the call of a wrapper with a word as result does if the guard holds. -/
def ReturnsWord (A : Allocator) (R : Runtime A) (M : LLVMModule) (st : ExecState) (name : String)
    (vs : List LLVMVal) (gone rest : List Ptr) (x : BitVec 64) : Prop :=
  ∃ m', Kept st.mem m' gone rest ∧ R.refs.Refs m' rest ∧ WF m' ∧ ∃ F, ∀ n, F ≤ n → ∀ dst,
    runCallWith M n st (some dst) .ccc (.int .i64) name vs A.oracle =
      .inr (bindReg { st with mem := m' } dst (.bits .i64 x))

/-- The call of `name` is the call of `old`. -/
def SameCall (O : Oracle) (M : LLVMModule) (st : ExecState) (ty : LLVMType) (name old : String)
    (vs : List LLVMVal) : Prop :=
  ∀ n dst, runCallWith M (n + 2) st (some dst) .ccc ty name vs O =
    runCallWith M (n + 1) st (some dst) .ccc ty old vs O

/-- **A wrapper that returns a word.** -/
theorem word_placed {A : Allocator} (R : Runtime A) {d : Desc} {k : K} {M : LLVMModule}
    (hf : d.placed k M = true) (hw : d.Wraps k) (hd : d.ret = .word .i64) (st : ExecState)
    (hm : WF st.mem) {xs : List Arg} {vs : List LLVMVal} (ha : ObjRep st.mem d.params xs vs)
    {rest : List Ptr} (href : R.refs.Refs st.mem (ownedPtrs d.params vs ++ rest)) {need : Nat}
    (hr : A.Room need st.mem) {x : BitVec 64}
    (hk : d.hit xs = true → k.inBounds xs = true ∧ k.used xs ≤ need ∧ k.denote xs = .word .i64 x) :
    (d.hit xs = true → ReturnsWord A R M st d.name vs (ownedPtrs d.params vs) rest x) ∧
    (d.hit xs = false → SameCall A.oracle M st (.int .i64) d.name d.old vs) := by
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  obtain ⟨name, old, kernel, params, guard, ret⟩ := d
  obtain rfl : ret = .word .i64 := hd
  obtain ⟨h1, h2⟩ := wrap_correct R hL hw hM st hm ha (need := need)
    (fun h => ⟨(hk h).1, (hk h).2.1, trivial⟩) href fun _ => hr
  refine ⟨fun h => ?_, h2⟩
  obtain ⟨v, m', ⟨y, e, rfl⟩, h3⟩ := h1 h
  obtain rfl : x = y := by
    have := (hk h).2.2.symm.trans e
    injection this
  exact ⟨m', h3⟩

/-! ## An array of signed words -/

open LeanNative.Loop.MaxSub (maxlanesK)

theorem ints_wraps (name old : String) (o : Bool) : (intsDesc name old o).Wraps maxlanesK :=
  ⟨rfl, rfl, MaxSub.maxlanesK_check, _, rfl⟩

theorem ints_hit (name old : String) (o : Bool) {a : Array Int32} (h : (slots32 a).size < 2 ^ 64) :
    (intsDesc name old o).hit [.bytes (slots32 a)] = decide (a.size ≤ 2 ^ 32) := by
  have hs := size_slots32 a
  have he : ((intsDesc name old o).env [.bytes (slots32 a)]).get (.i64, 0) =
      BitVec.ofNat 64 (slots32 a).size := Env.get_set_same ..
  have h1 : (intsDesc name old o).hit [.bytes (slots32 a)] =
      (decide ((slots32 a).size < 2 ^ 63) && decide (a.size ≤ 2 ^ 32)) := by
    refine (truth_andE _ _ _).trans ?_
    refine congr (congrArg and ((truth_andE _ _ _).trans ?_)) ((truth_ofBool _).trans ?_)
    · rw [small_eval h he]; exact Bool.and_true _
    · have e : (lenE 0).eval _ = BitVec.ofNat 64 (a.map Int32.toUInt32).size :=
        lenE_eval (a := a.map Int32.toUInt32) h he
      refine (congrArg (fun x : BitVec 64 => BitVec.ule x (BitVec.ofNat 64 (2 ^ 32))) e).trans ?_
      rw [Array.size_map]
      show decide ((BitVec.ofNat 64 a.size).toNat ≤ _) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  rw [h1]
  by_cases h2 : a.size ≤ 2 ^ 32
  · rw [decide_eq_true h2, decide_eq_true (by omega)]; rfl
  · rw [decide_eq_false h2, Bool.and_false]

theorem lanes_used (a : Array Int32) (h : (slots32 a).size < 2 ^ 63) :
    maxlanesK.used [.bytes (slots32 a)] = 0 := by
  rw [MaxSub.lanes_used_eq]; exact (MaxSub.lanes_start_ok _ h).2.2.2.2

/-- The slots of the kernel's theorem are the slots of the object. -/
theorem slots32_eq (a : Array Int32) : MaxSub.slots32 a = slots32 a := by
  unfold MaxSub.slots32 slots32 Walsh.slots
  rw [Array.size_map]
  congr 1
  funext i
  congr 1
  unfold _root_.MaxSub.val _root_.Walsh.val
  by_cases h : i < a.size
  · simp [h]
  · simp [h] <;> rfl

theorem lanes_hit (a : Array Int32) (h : a.size ≤ 2 ^ 32) :
    maxlanesK.inBounds [.bytes (slots32 a)] = true ∧ maxlanesK.used [.bytes (slots32 a)] ≤ 0 ∧
      maxlanesK.denote [.bytes (slots32 a)] = .word .i64 (_root_.MaxSub.maxSubarray a).toBitVec := by
  have h3 : (slots32 a).size < 2 ^ 63 := by
    have := size_slots32 a
    omega
  have h5 := MaxSub.maxlanes_denote a h
  rw [slots32_eq] at h5
  exact ⟨h5.1, Nat.le_of_eq (lanes_used a h3), h5.2⟩

theorem ownedPtrs_one {p : Ptr} (o : Bool) : ownedPtrs [.words o] [.ptr p] = if o then [p] else [] := by
  cases o <;> rfl

/-- **From `MaxSub.maxSubarray` to the called function.** `p` is an object for `a`, with any elements. -/
theorem ints_placed {A : Allocator} (R : Runtime A) {name old : String} {owned : Bool} {M : LLVMModule}
    (hf : (intsDesc name old owned).placed maxlanesK M = true) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {a : Array Int32} (ho : Object st.mem p 8 a.size (slots32 a)) {rest : List Ptr}
    (href : R.refs.Refs st.mem ((if owned then [p] else []) ++ rest)) (hr : A.Room 0 st.mem) :
    (a.size ≤ 2 ^ 32 → ReturnsWord A R M st name [.ptr p] (if owned then [p] else []) rest
      (_root_.MaxSub.maxSubarray a).toBitVec) ∧
    (¬ a.size ≤ 2 ^ 32 → SameCall A.oracle M st (.int .i64) name old [.ptr p]) := by
  have hrep : ObjRep st.mem (intsDesc name old owned).params [.bytes (slots32 a)] [.ptr p] :=
    .words owned (a.map Int32.toUInt32) p (by rw [Array.size_map]; exact ho) .nil
  have hs := hrep.lt hm _ (List.mem_singleton.mpr rfl)
  have hit := ints_hit name old owned hs
  have hown : ownedPtrs (intsDesc name old owned).params [.ptr p] = if owned then [p] else [] :=
    ownedPtrs_one owned
  have hk : (intsDesc name old owned).hit [.bytes (slots32 a)] = true →
      maxlanesK.inBounds [.bytes (slots32 a)] = true ∧ maxlanesK.used [.bytes (slots32 a)] ≤ 0 ∧
        maxlanesK.denote [.bytes (slots32 a)] = .word .i64 (_root_.MaxSub.maxSubarray a).toBitVec := by
    exact fun h => lanes_hit a (of_decide_eq_true (hit.symm.trans h))
  have := word_placed R hf (ints_wraps name old owned) (d := intsDesc name old owned) rfl st hm hrep
    (rest := rest) (by rw [hown]; exact href) hr hk
  rw [hown] at this
  exact ⟨fun h => this.1 (hit.trans (decide_eq_true h)), fun h => this.2 (hit.trans (decide_eq_false h))⟩

/-! ## A word -/

open LeanNative.Loop.Divisor (divisorK sieveK)

theorem sum_wraps (name old : String) : (sumDesc name old).Wraps divisorK :=
  ⟨rfl, rfl, Divisor.divisorK_check, _, rfl⟩

/-- **From `DivisorSum.divisorSum` to the called function**, for every word. -/
theorem sum_placed {A : Allocator} (R : Runtime A) {name old : String} {M : LLVMModule}
    (hf : (sumDesc name old).placed divisorK M = true) (st : ExecState) (hm : WF st.mem) (n : UInt64)
    {rest : List Ptr} (href : R.refs.Refs st.mem rest) (hr : A.Room 0 st.mem) :
    ReturnsWord A R M st name [.bits .i64 n.toBitVec] [] rest (_root_.DivisorSum.divisorSum n).toBitVec := by
  have e : n.toBitVec.setWidth 64 = n.toBitVec := BitVec.setWidth_eq _
  have hrep : ObjRep st.mem (sumDesc name old).params [.word .i64 n.toBitVec] [.bits .i64 n.toBitVec] :=
    e ▸ ObjRep.word (m := st.mem) .i64 .i64 n.toBitVec .nil
  have hit : (sumDesc name old).hit [.word .i64 n.toBitVec] = true :=
    (truth_andE _ _ _).trans ((Bool.true_and _).trans rfl)
  refine (word_placed R hf (sum_wraps name old) rfl st hm hrep (rest := rest) href hr fun _ => ?_).1 hit
  have := Divisor.divisor_denote n
  exact ⟨this.1, Nat.le_of_eq (Divisor.divisorK_used _), this.2⟩

theorem sieve_wraps (name old : String) : (sumDesc name old).Wraps sieveK :=
  ⟨rfl, rfl, Divisor.sieveK_check, _, rfl⟩

/-- **`sum_placed` for the kernel with the sieve.** The wrapper is the same, because the kernel has the same
name and the same parameter. -/
theorem sieve_placed {A : Allocator} (R : Runtime A) {name old : String} {M : LLVMModule}
    (hf : (sumDesc name old).placed sieveK M = true) (st : ExecState) (hm : WF st.mem) (n : UInt64)
    {rest : List Ptr} (href : R.refs.Refs st.mem rest) (hr : A.Room 0 st.mem) :
    ReturnsWord A R M st name [.bits .i64 n.toBitVec] [] rest (_root_.DivisorSum.divisorSum n).toBitVec := by
  have e : n.toBitVec.setWidth 64 = n.toBitVec := BitVec.setWidth_eq _
  have hrep : ObjRep st.mem (sumDesc name old).params [.word .i64 n.toBitVec] [.bits .i64 n.toBitVec] :=
    e ▸ ObjRep.word (m := st.mem) .i64 .i64 n.toBitVec .nil
  have hit : (sumDesc name old).hit [.word .i64 n.toBitVec] = true :=
    (truth_andE _ _ _).trans ((Bool.true_and _).trans rfl)
  refine (word_placed R hf (sieve_wraps name old) rfl st hm hrep (rest := rest) href hr fun _ => ?_).1 hit
  have := Divisor.sieve_denote n
  exact ⟨this.1, Nat.le_of_eq (Divisor.sieveK_used _), this.2⟩

end LeanNative.Loop
