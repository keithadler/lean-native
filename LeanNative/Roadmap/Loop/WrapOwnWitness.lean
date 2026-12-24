import LeanNative.Roadmap.Loop.WrapOwn

/-!
# The assumption about `lean_native_rt_is_exclusive_obj` can be met

`withAsk A` is `withRt A` with a model of this function: the answer is 1 if the count is 1 and the object
is a writable block, and else 0. As for the other models, this shows that the premises are consistent; it
is no proof about the C code.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

def askObj (args : List LLVMVal) (m : ByteMem) : Option ExtResult :=
  match args with
  | [.ptr p] => (refCount m p.toNat).map fun c =>
      ⟨some (.bits .i8 (if c = 1 ∧ (m.allocs.any fun k => k.base == p.toNat && k.writable) = true then 1 else 0)), m⟩
  | _ => none

def askOracle (O : Oracle) : Oracle := fun f args m =>
  if f = isExclusive then askObj args m else rtOracle O f args m

theorem ask_other (O : Oracle) {f : GlobalSym} (h : f ≠ isExclusive) : askOracle O f = rtOracle O f := by
  funext args m; simp only [askOracle, h, ite_false]

def withAsk (A : Allocator) : Allocator where
  oracle := askOracle A.oracle
  Room := A.Room
  Heap := A.Heap
  room_mono := A.room_mono
  room_cells := A.room_cells
  calloc := by rw [ask_other _ (by decide)]; exact (withRt A).calloc
  free := by rw [ask_other _ (by decide)]; exact (withRt A).free

theorem withAsk_oracle (A : Allocator) : (withAsk A).oracle = askOracle A.oracle := rfl

def askModel (A : Allocator) (hR : A.Room = BumpRoom) : Runtime (withAsk A) where
  array := ⟨by
    have := (runtimeModel A hR).array.make
    rw [withAsk_oracle, ask_other (f := mkArray) _ (by decide)]
    exact this⟩
  bytes := ⟨by
    have := (runtimeModel A hR).bytes.make
    rw [withAsk_oracle, ask_other (f := mkBytes) _ (by decide)]
    exact this⟩
  refs := {
    Refs := CountRefs
    keep := fun h h1 h2 => h.keep h1 h2
    drop := fun {m p ps} hm h => by
      rw [withAsk_oracle, ask_other (f := decRef) _ (by decide)]
      exact (runtimeModel A hR).refs.drop hm h }

/-- **`Asks` can be met.** -/
theorem askModel_asks (A : Allocator) (hR : A.Room = BumpRoom) : Asks (withAsk A) (askModel A hR).refs where
  ask := by
    intro m p ps _ h
    obtain ⟨_, c, c1, _, c3⟩ := h p (List.mem_cons_self ..)
    refine ⟨if c = 1 ∧ (m.allocs.any fun k => k.base == p.toNat && k.writable) = true then 1 else 0, ?_, fun hb => ?_⟩
    · rw [withAsk_oracle]
      show (if isExclusive = isExclusive then askObj [.ptr p] m else _) = _
      simp only [ite_true, askObj, c1, Option.map_some]; rfl
    · split at hb
      case isFalse => exact absurd hb (by decide)
      case isTrue h' =>
        obtain ⟨rfl, h'⟩ := h'
        rw [List.count_cons_self] at c3
        refine ⟨List.count_eq_zero.mp (by omega), ?_⟩
        obtain ⟨k, k1, k2⟩ := List.any_eq_true.mp h'
        rw [Bool.and_eq_true, beq_iff_eq] at k2
        exact ⟨k, k1, k2⟩
  write := by
    intro m m' ps h al hb p hp
    obtain ⟨⟨k, a1, a2, a3⟩, c, b1, b2⟩ := h p hp
    refine ⟨⟨k, al ▸ a1, a2, a3⟩, c, ?_, b2⟩
    exact (refCount_congr fun a x y => hb k a1 a ⟨by omega, by omega⟩ (by omega)).trans b1

end LeanNative.Loop
