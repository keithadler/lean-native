import LeanNative.Roadmap.Loop.WrapConsume
import LeanNative.Roadmap.Loop.LifeParDesc
import LeanNative.Driver.LifeSlabsFit

/-!
# `life` in the user's file, on several threads

As `WrapGrid.lean` and `WrapConsume.lean`, for a module whose kernel is the stage `slabStage`. The premise about threads is
`Threads`, the same one as for the other stages (`Starts`). If a `pthread_create` fails, `Threads` has this case, and the
answer is the same.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Life (Accepts scratch bands slabStage)
open LeanNative.KRules (binary)
open E3 (tagged tagged_bit tagged_shr tagged_shl)

/-- The memory of a call on `W` threads: that of the phase and of the sequential kernel, and the result. -/
def lifeNeedPar (W cost n : Nat) (g : ByteArray) : Nat :=
  slabStage.need W cost (scratch n) (Life.args n g) + allocCost (24 + n * n)

theorem scratch_le (W cost n : Nat) (g : ByteArray) : scratch n ≤ lifeNeedPar W cost n g :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem Checked.stage_links {v : Checked} {W : Nat} {c : K} {M : LLVMModule} (h : v.stagePlaced slabStage W c M = true) :
    (v.inner.staged slabStage).Linked M ∧ slabStage.Linked W M ∧ (v.staged slabStage).Linked M ∧ v.check = c.name ∧
    fnOf M c.name = some (lower c) := by
  simp only [stagePlaced, Desc.stagePlaced, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hd := Desc.alone_linked h1
  exact ⟨hd, PipeStage.placed_linked h1', ⟨h2, h6, h3, hd.old⟩, h5, h4⟩

theorem CheckedOwn.stage_links {v : CheckedOwn} {W : Nat} {k' c : K} {M : LLVMModule}
    (h : v.stagePlaced slabStage W k' c M = true) :
    (v.base.inner.staged slabStage).Linked M ∧ slabStage.Linked W M ∧ (v.staged slabStage W).front.Linked M ∧
    v.base.check = c.name ∧ fnOf M c.name = some (lower c) ∧ (v.staged slabStage W).Linked M ∧ v.kernel = k'.name ∧
    Hosts M k' := by
  simp only [stagePlaced, Desc.stagePlaced, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have hd := Desc.alone_linked h1
  have hs := PipeStage.placed_linked h1'
  exact ⟨hd, hs, ⟨h2, h6, h3, hd.old⟩, h5, h4, ⟨h7, h8, h11⟩, h10, h9, hs.whole.2.2.calloc, hs.whole.2.2.free⟩

/-- As `grid_inner`, for the wrapper around the stage. -/
theorem grid_inner_par {A : Allocator} (R : Runtime A) {inner : String} {owned : Bool} {W : Nat} {M : LLVMModule}
    (hD : ((gridDesc inner (inner ++ "_old") owned).staged slabStage).Linked M) (hS : slabStage.Linked W M)
    (st : ExecState) (T : Starts A M st.globals slabStage.pars) (hal : ∀ k, A.Heap k → k.base % 8 = 0) (hm : WF st.mem)
    {p : Ptr} {g : ByteArray} (ho : Object st.mem p 1 g.size g) {n : Nat} (hn : n < 2 ^ 63) (hg : g.size < 2 ^ 63)
    (ha : Accepts n g ↔ (0 < n ∧ n < 2 ^ 31 ∧ 64 ∣ n ∧ g.size = n * n)) {rest : List Ptr}
    (href : R.refs.Refs st.mem ((if owned then [p] else []) ++ rest))
    (hr : Accepts n g → A.Room (lifeNeedPar W T.cost n g) st.mem) :
    GridCall R M st inner (inner ++ "_old") owned p g n rest := by
  have hs : g.size < 2 ^ 64 := by omega
  have hrep : ObjRep st.mem ((gridDesc inner (inner ++ "_old") owned).staged slabStage).params
      (Life.args n g) [.bits .i64 (BitVec.ofNat 64 n), .ptr p] := by
    have h := ObjRep.word .i64 .i64 (BitVec.ofNat 64 n) (.bytes owned g p ho .nil)
    have e : (BitVec.ofNat 64 n).setWidth 64 = BitVec.ofNat 64 n := BitVec.setWidth_eq _
    exact (congrArg (fun v => ObjRep st.mem (gridDesc inner (inner ++ "_old") owned).params
      [.word .i64 v, .bytes g] [.bits .i64 (BitVec.ofNat 64 n), .ptr p]) e).mp h
  have hown : ownedPtrs ((gridDesc inner (inner ++ "_old") owned).staged slabStage).params
      [.bits .i64 (BitVec.ofNat 64 n), .ptr p] = if owned then [p] else [] := by cases owned <;> rfl
  have hit : ((gridDesc inner (inner ++ "_old") owned).staged slabStage).hit (Life.args n g) = true ↔ Accepts n g :=
    (grid_hit inner (inner ++ "_old") owned (n := n) (by omega) hs).trans ha.symm
  have hz : (((gridDesc inner (inner ++ "_old") owned).staged slabStage).size (Life.args n g)).toNat = g.size :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hs)
  have hd := wrap_does R hD st hm hrep (r := bands.denote (Life.args n g))
    (need := slabStage.need W T.cost (scratch n) (Life.args n g)) (fun hh => by
      have h' := hit.mp hh
      obtain ⟨_, _, used, _⟩ := Life.user_life Grid.life_eq n g h'
      obtain ⟨a1, a2, a3, _⟩ := ha.mp h'
      refine ⟨pipe_gives hS T hal (Life.slab_stage_fits W n g a1 a3 a2 ((Life.accepts_iff n g).mp h').2.2.2) (Nat.le_of_eq used), ?_⟩
      show (((gridDesc inner (inner ++ "_old") owned).staged slabStage).size _).toNat < 2 ^ 63
      rw [hz]; exact hg)
    (rest := rest) (by rw [hown]; exact href) (fun hh => by
      have h' := hit.mp hh
      have : ((gridDesc inner (inner ++ "_old") owned).staged slabStage).cost (Life.args n g) = allocCost (24 + n * n) := by
        show allocCost (24 + (((gridDesc inner (inner ++ "_old") owned).staged slabStage).size _).toNat) = _
        rw [hz, (ha.mp h').2.2.2]
      rw [this]; exact hr h')
  constructor
  · intro h'
    obtain ⟨v, m', e, k1, k2, k3, k4⟩ := hd.fast (hit.mpr h')
    obtain ⟨q, b, e, rfl, e'⟩ : ∃ q b, bands.denote (Life.args n g) = .buf b ∧
      v = .ptr q ∧ New st.mem m' q 1 248 1 b.size b := e
    obtain rfl : Grid.life n g = b := Res.buf.inj ((Life.user_life Grid.life_eq n g h').2.1.symm.trans e)
    rw [hown] at k1
    exact ⟨q, m', e', k1, k2, k3, k4⟩
  · intro h'
    have h2 := hd.fallback (Bool.eq_false_iff.mpr fun hh => h' (hit.mp hh))
    refine ⟨1, 1, fun k hk dst => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact h2 j dst

/-- As `ComputesGrid`, on `W` threads, for every `W` that passes the check. -/
def ComputesGridPar (f : Nat → ByteArray → ByteArray) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old inner : String) (owned : Bool) (W : Nat) (M : LLVMModule),
    (gridChecked name old inner owned).stagePlaced slabStage W binary M = true →
  ∀ (st : ExecState) (T : Starts A M st.globals slabStage.pars), (∀ k, A.Heap k → k.base % 8 = 0) → WF st.mem →
  ∀ (p : Ptr) (g : ByteArray), Object st.mem p 1 g.size g →
    (∀ n, n < 2 ^ 63 → ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
      (Accepts n g → A.Room (lifeNeedPar W T.cost n g) st.mem) →
      (Accepts n g → ∃ q m', New st.mem m' q 1 248 1 (f n g).size (f n g) ∧
        Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
        ∃ F, ∀ k, F ≤ k → ∀ dst, runCallWith M k st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr p] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
      (¬ Accepts n g → Leads M A.oracle st name [.ptr (tagged n), .ptr p] old [.ptr (tagged n), .ptr p])) ∧
    (∀ t : Ptr, t &&& 1#64 ≠ 1#64 → Leads M A.oracle st name [.ptr t, .ptr p] old [.ptr t, .ptr p])

/-- As `ReusesGrid`, on `W` threads. -/
def ReusesGridPar (f : Nat → ByteArray → ByteArray) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (_ : Asks A R.refs) (old inner mid : String) (ext : Option ParamAttr) (W : Nat)
    (M : LLVMModule), (gridCheckedOwn name old inner mid ext).stagePlaced slabStage W gridOwn binary M = true →
  ∀ (st : ExecState) (T : Starts A M st.globals slabStage.pars), (∀ k, A.Heap k → k.base % 8 = 0) → WF st.mem →
  ∀ (p : Ptr) (g : ByteArray), Object st.mem p 1 g.size g →
    (∀ n, n < 2 ^ 63 → ∀ (rest : List Ptr), R.refs.Refs st.mem (p :: rest) →
      (Accepts n g → A.Room (lifeNeedPar W T.cost n g) st.mem) →
      (Accepts n g → Hands A R M st name [.ptr (tagged n), .ptr p] p rest (f n g)) ∧
      (¬ Accepts n g → Leads M A.oracle st name [.ptr (tagged n), .ptr p] old [.ptr (tagged n), .ptr p])) ∧
    (∀ t : Ptr, t &&& 1#64 ≠ 1#64 → Leads M A.oracle st name [.ptr t, .ptr p] old [.ptr t, .ptr p])

/-- What the driver proves for the user's function on threads. -/
def ComputesGridBothPar (f : Nat → ByteArray → ByteArray) (name : String) : Prop :=
  ComputesGridPar f name ∧ ReusesGridPar f name

/-- **From the function in the user's file to the called function, on threads.** -/
theorem user_grid_both_par {f : Nat → ByteArray → ByteArray} (h : f = Grid.life) (name : String) :
    ComputesGridBothPar f name := by
  subst h
  constructor
  · intro A R old inner owned W M hf st T hal hm p g ho
    obtain ⟨hD, hS, hL, hv, hC⟩ := Checked.stage_links hf
    exact ⟨fun n hn rest href hr => front_grid R hL hv hC st hm ho hn
        (fun hs ha => grid_inner_par R hD hS st T hal hm ho hn hs ha href hr),
      fun t ht => Checked.front_big hL st ht p⟩
  · intro A R Q old inner mid ext W M hf st T hal hm p g op
    obtain ⟨hD, hS, hL, hv, hC, hN, hk, hM⟩ := CheckedOwn.stage_links hf
    exact ⟨fun n hn rest href hr => front_reuses R Q hL hv hC hN hk hM
        (fun e h => by
          have h' := (truth_andE _ _ _).symm.trans h
          exact (Bool.and_eq_true _ _ ▸ h').1) st hm op hn href
        (fun h => A.room_mono (hr h) (scratch_le ..))
        (fun hs ha => grid_inner_par R (owned := true) hD hS st T hal hm op hn hs ha href hr),
      fun t ht => Checked.front_big hL st ht p⟩

end LeanNative.Loop
