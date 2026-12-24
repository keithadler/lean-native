import LeanNative.Roadmap.Loop.DivisorStage
import LeanNative.Roadmap.Loop.MaxSubStage
import LeanNative.Roadmap.Loop.HistogramStage
import LeanNative.Roadmap.Loop.WrapPipe
import LeanNative.Roadmap.Loop.WrapWords
import LeanNative.Roadmap.Loop.WrapHistogram

/-!
# The function in the user's file, on several threads

As `WrapUser.lean`, for modules whose kernel is a `Stage`, a `FillStage` or a `PipeStage`. The wrapper calls the stage, the stage starts the
threads. The premises are those of the parallel fold (`Threads`, the address of its start function and the
alignment of the heap); there is no new one. If `pthread_create` fails, `Threads` has this case, and the
answer is the same.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open ThreadRules (startName)

/-- A stage of any sort. -/
inductive Threaded where
  | word (s : Stage)
  | fill (s : FillStage)
  | pipe (s : PipeStage)

namespace Threaded

instance : Coe Stage Threaded := ⟨.word⟩
instance : Coe FillStage Threaded := ⟨.fill⟩
instance : Coe PipeStage Threaded := ⟨.pipe⟩

def name : Threaded → String
  | .word s => s.name
  | .fill s => s.name
  | .pipe s => s.name
/-- The sequential kernel. -/
def whole : Threaded → K
  | .word s => s.whole
  | .fill s => s.whole
  | .pipe s => s.whole
/-- The loops that run on threads. -/
def pars : Threaded → List Par
  | .word s => [s.par]
  | .fill s => [s.par]
  | .pipe s => s.pars
def fns : Threaded → Nat → List LLVMFn
  | .word s => s.fns
  | .fill s => s.fns
  | .pipe s => s.fns
def module : Threaded → Nat → LLVMModule
  | .word s => s.module
  | .fill s => s.module
  | .pipe s => s.module
def placed : Threaded → Nat → LLVMModule → Bool
  | .word s => s.placed
  | .fill s => s.placed
  | .pipe s => s.placed

end Threaded

/-- `Desc.placed` without the kernel, which is a stage. -/
def Desc.alone (d : Desc) (M : LLVMModule) : Bool :=
  fnOf M d.name == some (wrap d) && !reserved.contains d.name && !reserved.contains d.old &&
  [mkArray, mkBytes, decRef].all fun g => (fnOf M g).isNone

theorem Desc.alone_linked {d : Desc} {M : LLVMModule} (h : d.alone M = true) : d.Linked M := by
  simp only [Desc.alone, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_cons, List.all_nil,
    Option.isNone_iff_eq_none, Bool.and_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, fun g hg => by rcases hg with rfl | rfl | rfl <;> assumption⟩

/-- The wrapper `d` around the stage `s`. -/
def Desc.staged (d : Desc) (s : Threaded) : Desc := { d with kernel := s.name }

/-- The check of the finished module, a premise of the theorem below. -/
def Desc.stagePlaced (d : Desc) (s : Threaded) (W : Nat) (M : LLVMModule) : Bool :=
  (d.staged s).alone M && s.placed W M

/-- **The function called `name` computes `f : UInt64 → UInt64` on `W` threads**, for every argument and
every `W` that passes the check. `e` is the address of the function that the threads start. -/
def ComputesWordPar (f : UInt64 → UInt64) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (W : Nat) (M : LLVMModule),
    (sumDesc name old).stagePlaced Divisor.divisorS W M = true →
  ∀ (st : ExecState) (e : BitVec 64) (T : Threads A M st.globals (startName Divisor.pairsP.name) e),
    st.globals.lookup (startName Divisor.pairsP.name) = some e → (∀ k, A.Heap k → k.base % 8 = 0) →
    WF st.mem → ∀ (n : UInt64) (rest : List Ptr), R.refs.Refs st.mem rest →
    A.Room (Divisor.divisorS.need W T.cost) st.mem →
    ReturnsWord A R M st name [.bits .i64 n.toBitVec] [] rest (f n).toBitVec

theorem user_sum_par {f : UInt64 → UInt64} (h : f = _root_.DivisorSum.divisorSum) (name : String) :
    ComputesWordPar f name := by
  subst h
  intro A R old W M hf st e T he hal hm n rest href hr
  simp only [Desc.stagePlaced, Bool.and_eq_true] at hf
  have hL := Desc.alone_linked hf.1
  have hw : n.toBitVec.setWidth 64 = n.toBitVec := BitVec.setWidth_eq _
  have hrep : ObjRep st.mem ((sumDesc name old).staged Divisor.divisorS).params [.word .i64 n.toBitVec]
      [.bits .i64 n.toBitVec] := hw ▸ ObjRep.word (m := st.mem) .i64 .i64 n.toBitVec .nil
  have hit : ((sumDesc name old).staged Divisor.divisorS).hit [.word .i64 n.toBitVec] = true :=
    (truth_andE _ _ _).trans ((Bool.true_and _).trans rfl)
  have hk := stage_gives (Stage.placed_linked hf.2) T he hal (Divisor.divisor_fits W n)
  have hd := wrap_does R hL st hm hrep (r := Divisor.divisorK.denote [.word .i64 n.toBitVec])
    (need := Divisor.divisorS.need W T.cost) (fun _ => ⟨hk, trivial⟩) (rest := rest) href (fun _ => hr)
  obtain ⟨v, m', ⟨y, h1, rfl⟩, h2⟩ := hd.fast hit
  obtain rfl : (_root_.DivisorSum.divisorSum n).toBitVec = y := by
    have := (Divisor.divisor_denote n).2.symm.trans h1
    injection this
  exact ⟨m', h2⟩

/-- **The function called `name` computes `f : Array Int32 → Int64` on `W` threads** for arrays of at most
`2^32` elements, whatever the elements are. For larger arrays its call is the call of the function that Lean
compiled. -/
def ComputesIntsPar (f : Array Int32 → Int64) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (W : Nat) (M : LLVMModule),
    (intsDesc name old owned).stagePlaced MaxSub.maxsubS W M = true →
  ∀ (st : ExecState) (e : BitVec 64) (T : Threads A M st.globals (startName MaxSub.chunksP.name) e),
    st.globals.lookup (startName MaxSub.chunksP.name) = some e → (∀ k, A.Heap k → k.base % 8 = 0) →
    WF st.mem → ∀ (p : Ptr) (a : Array Int32), Object st.mem p 8 a.size (slots32 a) →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
    A.Room (MaxSub.maxsubS.need W T.cost) st.mem →
    (a.size ≤ 2 ^ 32 →
      ReturnsWord A R M st name [.ptr p] (if owned then [p] else []) rest (f a).toBitVec) ∧
    (¬ a.size ≤ 2 ^ 32 → SameCall A.oracle M st (.int .i64) name old [.ptr p])

theorem user_ints_par {f : Array Int32 → Int64} (h : f = _root_.MaxSub.maxSubarray) (name : String) :
    ComputesIntsPar f name := by
  subst h
  intro A R old owned W M hf st e T he hal hm p a ho rest href hr
  simp only [Desc.stagePlaced, Bool.and_eq_true] at hf
  have hL := Desc.alone_linked hf.1
  have hrep : ObjRep st.mem ((intsDesc name old owned).staged MaxSub.maxsubS).params [.bytes (slots32 a)]
      [.ptr p] := .words owned (a.map Int32.toUInt32) p (by rw [Array.size_map]; exact ho) .nil
  have hit : ((intsDesc name old owned).staged MaxSub.maxsubS).hit [.bytes (slots32 a)] =
      decide (a.size ≤ 2 ^ 32) := ints_hit name old owned (hrep.lt hm _ (List.mem_singleton.mpr rfl))
  have hown : ownedPtrs ((intsDesc name old owned).staged MaxSub.maxsubS).params [.ptr p] =
      if owned then [p] else [] := ownedPtrs_one owned
  have hd := wrap_does R hL st hm hrep (r := MaxSub.maxlanesK.denote [.bytes (slots32 a)])
    (need := MaxSub.maxsubS.need W T.cost) (fun h => ⟨stage_gives (Stage.placed_linked hf.2) T he hal
      (slots32_eq a ▸ MaxSub.maxsub_fits W a (of_decide_eq_true (hit.symm.trans h))), trivial⟩)
    (rest := rest) (by rw [hown]; exact href) (fun _ => hr)
  refine ⟨fun h => ?_, fun h => hd.fallback (hit.trans (decide_eq_false h))⟩
  obtain ⟨v, m', ⟨y, h1, rfl⟩, h2⟩ := hd.fast (hit.trans (decide_eq_true h))
  obtain rfl : (_root_.MaxSub.maxSubarray a).toBitVec = y := by
    have := (lanes_hit a h).2.2.symm.trans h1
    injection this
  rw [hown] at h2
  exact ⟨m', h2⟩

/-- **The function called `name` computes `f : ByteArray → Array UInt32` on `W` threads**, for every byte array
smaller than `2 ^ 63` bytes, as `ComputesBytes`. -/
def ComputesBytesPar (f : ByteArray → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (W : Nat) (M : LLVMModule),
    (histDesc name old owned).stagePlaced Hist.histS W M = true →
  ∀ (st : ExecState) (e : BitVec 64) (T : Threads A M st.globals (startName Hist.blocksP.name) e),
    st.globals.lookup (startName Hist.blocksP.name) = some e → (∀ k, A.Heap k → k.base % 8 = 0) →
    WF st.mem → ∀ (p : Ptr) (a : ByteArray), Object st.mem p 1 a.size a →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
    A.Room (Hist.histS.need W T.cost 2080 + allocCost (24 + 2048)) st.mem →
    (a.size < 2 ^ 63 → ∃ q m', New st.mem m' q 8 246 0 (f a).size (Walsh.slots (f a)) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ a.size < 2 ^ 63 → SameCall A.oracle M st ptrTy name old [.ptr p])

theorem user_histogram_par {f : ByteArray → Array UInt32} (h : f = Histogram.histogram) (name : String) :
    ComputesBytesPar f name := by
  intro A R old owned W M hf st e T he hal hm p a ho rest href hr
  simp only [Desc.stagePlaced, Bool.and_eq_true] at hf
  have hL := Desc.alone_linked hf.1
  have hrep : ObjRep st.mem ((histDesc name old owned).staged Hist.histS).params [.bytes a] [.ptr p] :=
    .bytes owned a p ho .nil
  have hown : ownedPtrs ((histDesc name old owned).staged Hist.histS).params [.ptr p] =
      if owned then [p] else [] := by cases owned <;> rfl
  have hit : ((histDesc name old owned).staged Hist.histS).hit [.bytes a] = decide (a.size < 2 ^ 63) :=
    hist_hit name old owned (hrep.lt hm _ (List.mem_singleton.mpr rfl))
  have hd := wrap_does R hL st hm hrep (r := Hist.hist.denote [.bytes a])
    (need := Hist.histS.need W T.cost 2080) (fun hh => by
      have small := of_decide_eq_true (hit.symm.trans hh)
      exact ⟨fill_gives (FillStage.placed_linked hf.2) T he hal (Hist.hist_fits W a small)
          (Nat.le_of_eq (Hist.user_histogram h a small).2.2),
        (by decide : (2048#64 : BitVec 64).toNat < 2 ^ 63 ∧ (2048#64 : BitVec 64).toNat % 8 = 0)⟩)
    (rest := rest) (by rw [hown]; exact href) (fun _ => hr)
  refine ⟨fun hc => ?_, fun hc => hd.fallback (hit.trans (decide_eq_false hc))⟩
  obtain ⟨v, m', g, h3⟩ := hd.fast (hit.trans (decide_eq_true hc))
  obtain ⟨q, b, e, rfl, g⟩ : ∃ q b, Hist.hist.denote [.bytes a] = .buf b ∧ v = .ptr q ∧
    New st.mem m' q 8 246 0 (b.size / 8) b := g
  obtain rfl : Walsh.slots (f a) = b := Res.buf.inj ((Hist.user_histogram h a hc).2.1.symm.trans e)
  rw [Walsh.size_slots, Nat.mul_div_cancel _ (by decide)] at g
  rw [hown] at h3
  exact ⟨q, m', g, h3⟩

#guard [2, 4, 8, 16].all fun W => Hist.histS.placed W (Hist.histS.module W)
#guard [2, 4, 8, 16].all fun W => Divisor.divisorS.placed W (Divisor.divisorS.module W)
#guard [2, 4, 8, 16].all fun W => MaxSub.maxsubS.placed W (MaxSub.maxsubS.module W)

end LeanNative.Loop
