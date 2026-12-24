import LeanNative.Roadmap.Loop.MatmulParFits
import LeanNative.Roadmap.Loop.WrapUserMatmul
import LeanNative.Roadmap.Loop.WrapUserPar

/-!
# `matmul` in the user's file, on several threads

As `WrapUserMatmul.lean`, for a module whose kernel is the stage `matmulS`. The premise about threads is
`Threads`, the same one as for the other stages, for the start function of each of the four phases (`Starts`).
If a `pthread_create` fails, `Threads` has this case, and the answer is the same.
-/

namespace LeanNative.Loop.E3

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots size_slots)

/-- The check of the finished module; as `matmulPlaced`, with the stage in the place of the kernel. -/
def matmulPlacedPar (name word back old : String) (W : Nat) (M : LLVMModule) : Bool :=
  !reserved.contains name && fnOf M name == some (natIn name word old) && fnOf M back == some (natOut back old) &&
  (matmulDesc word back).stagePlaced matmulS W M

/-- The memory of a call on `W` threads: that of the four phases and of the sequential kernel, and the result. -/
def matmulNeedPar (W cost n : Nat) (a b : Array UInt32) : Nat :=
  matmulS.need W cost (matmulNeed n) (matArgs n a b) + allocCost (24 + n * n * 8)

/-- As `ComputesProduct`, on `W` threads, for every `W` that passes the check. -/
def ComputesProductPar (f : Nat → Array UInt32 → Array UInt32 → Array UInt32) (name : String) : Prop :=
  (∀ n a b, Square n a b → matmulReads n a b = some (f n a b)) ∧
  ∀ (word back old : String) (W : Nat) (M : LLVMModule), matmulPlacedPar name word back old W M = true →
  (∀ {A : Allocator} (R : Runtime A) (st : ExecState) (T : Starts A M st.globals matmulS.pars),
    (∀ k, A.Heap k → k.base % 8 = 0) → WF st.mem → ∀ n, n < 2 ^ 63 →
    ∀ (pa pb : Ptr) (a b : Array UInt32), Object st.mem pa 8 a.size (slots a) → Object st.mem pb 8 b.size (slots b) →
    ∀ (rest : List Ptr), R.refs.Refs st.mem rest →
    (n < 2 ^ 20 → A.Room (matmulNeedPar W T.cost n a b) st.mem) →
    (Square n a b → ∃ q m', New st.mem m' q 8 246 0 (f n a b).size (slots (f n a b)) ∧
      Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ k, F ≤ k → ∀ dst, runCallWith M k st (some dst) .ccc ptrTy name
          [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ Square n a b → ∀ k dst,
      runCallWith M (k + 4) st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
        runCallWith M (k + 1) st (some dst) .ccc ptrTy old [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle)) ∧
  (∀ (O : Oracle) (st : ExecState) (p pa pb : Ptr), p &&& 1#64 ≠ 1#64 → ∀ k dst,
    runCallWith M (k + 2) st (some dst) .ccc ptrTy name [.ptr p, .ptr pa, .ptr pb] O =
      runCallWith M (k + 1) st (some dst) .ccc ptrTy old [.ptr p, .ptr pa, .ptr pb] O)

theorem user_matmul_par {f : Nat → Array UInt32 → Array UInt32 → Array UInt32} (h : f = matmul) (name : String) :
    ComputesProductPar f name := by
  subst h
  refine ⟨fun n a b h => matmul_quiet h, fun word back old W M hp => ?_⟩
  simp only [matmulPlacedPar, Desc.stagePlaced, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨free, enter⟩, leave⟩, alone, stage⟩ := hp
  have hL := Desc.alone_linked alone
  refine ⟨?_, fun O st p pa pb hp f dst => (natIn_call free enter st p pa pb f dst).2 hp⟩
  intro A R st T hal hm n hn pa pb a b oa ob rest href hr
  have hn64 : n < 2 ^ 64 := Nat.lt_trans hn (by decide)
  have hrep : ObjRep st.mem ((matmulDesc word back).staged matmulS).params (matArgs n a b)
      [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] := by
    have h := ObjRep.word .i64 .i64 (BitVec.ofNat 64 n) (.words false a pa oa (.words false b pb ob .nil))
    have e : (BitVec.ofNat 64 n).setWidth 64 = BitVec.ofNat 64 n := BitVec.setWidth_eq _
    exact (congrArg (fun v => ObjRep st.mem (matmulDesc word back).params
      [.word .i64 v, .bytes (slots a), .bytes (slots b)] [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb]) e).mp h
  have ha := hrep.lt hm (slots a) (by simp [matArgs])
  have hb := hrep.lt hm (slots b) (by simp [matArgs])
  have hit : ((matmulDesc word back).staged matmulS).hit (matArgs n a b) = true ↔ Square n a b :=
    matmul_hit word back hn64 ha hb
  have hd := wrap_does R hL st hm hrep (r := matmulK.denote (matArgs n a b))
    (need := matmulS.need W T.cost (matmulNeed n) (matArgs n a b)) (fun hh => by
      have hq := hit.mp hh
      have safe := matmul_safe word back hn64 ha hb hh
      exact ⟨pipe_gives (PipeStage.placed_linked stage) T hal (matmul_fits W hq.1.2 hq.2.1 hq.2.2) safe.2.1,
        safe.2.2⟩)
    (rest := rest) href (fun hh => by
      have h1 := (hit.mp hh).1.2
      have : ((matmulDesc word back).staged matmulS).cost (matArgs n a b) = allocCost (24 + n * n * 8) :=
        congrArg (fun z => allocCost (24 + z)) (matmul_size word back h1)
      rw [this]; exact hr h1)
  have into : ∀ k dst, runCallWith M (k + 2) st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
      runCallWith M (k + 1) st (some dst) .ccc ptrTy word [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] A.oracle := by
    intro k dst
    have h := (natIn_call (O := A.oracle) free enter st (tagged n) pa pb k dst).1 (tagged_bit n)
    rwa [tagged_shr hn] at h
  constructor
  · intro hs
    obtain ⟨v, m', g, h1, h2, h3, F, h4⟩ := hd.fast (hit.mpr hs)
    obtain ⟨q, r, e, rfl, g⟩ : ∃ q r, matmulK.denote (matArgs n a b) = .buf r ∧ v = .ptr q ∧
      New st.mem m' q 8 246 0 (r.size / 8) r := g
    have hk := (matmulK_correct hs.1.2 hs.2.1 hs.2.2).2.1
    obtain rfl : slots (matmul n a b) = r := Res.buf.inj (hk.symm.trans e)
    rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
    refine ⟨q, m', g, h1, h2, h3, F + 2, fun f hf dst => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by omega⟩
    exact (into k dst).trans (h4 (k + 1) (by omega) dst)
  · intro hs f dst
    have h := natOut_call (O := A.oracle) hL.old leave st (BitVec.ofNat 64 n) pa pb (f + 1) dst
    rw [tagged_shl hn] at h
    exact (into (f + 2) dst).trans
      ((hd.fallback (by rw [Bool.eq_false_iff]; exact fun h => hs (hit.mp h)) (f + 1) dst).trans h)

#guard [2, 4, 8, 16].all fun W => matmulS.placed W (matmulS.module W)

end LeanNative.Loop.E3
