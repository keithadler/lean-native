import LeanNative.Roadmap.Loop.WrapPar
import LeanNative.Roadmap.Loop.WrapExamples

/-!
# Two parallel kernels behind wrappers

* `scale`: `ByteArray → ByteArray → UInt64 → ByteArray`, the slices of `scaleP`. The guard asks that the
  second array has at least as many whole words as the first.
* `sum`: `ByteArray → ByteArray`, the reduction `sumWordsP`, for all arrays.

`scale_correct` and `sum_correct` hold for all arguments and all numbers of chunks that `Par.ok` accepts;
no premise about the kernel is left. `scale_call` and `sum_call` are concrete calls that meet all premises,
for all refused threads and any interleaving of the others.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open ThreadRules (startName)

/-- The assumption about threads does not see the functions of the runtime. -/
def Threads.withRt {A : Allocator} {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym}
    {e : BitVec 64} (T : Threads A M gl g e) : Threads (withRt A) M gl g e where
  Live := T.Live
  cost := T.cost
  none := T.none
  call := fun h => nomatch h
  work := T.work
  create := by
    intro m L J t h0 h1 h2 h3 h4 h5 h6 h7
    have := T.create h0 h1 h2 h3 h4 h5 h6 h7
    rwa [← rt_other A.oracle (f := "pthread_create") (by decide)] at this
  join := by
    intro m L L' J id q h1 h2 h3 h4
    have := T.join h1 h2 h3 h4
    rwa [← rt_other A.oracle (f := "pthread_join") (by decide)] at this

namespace Demo

theorem mul_num {e : Env} {a b : Exp .i64} {x y : Nat} (ha : EvN e a x) (hb : EvN e b y)
    (h : x * y < 2 ^ 64) : EvN e (.bin .mul a b) (x * y) := by
  show (a.eval e * b.eval e).toNat = _
  unfold EvN at ha hb
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h

theorem sub_num {e : Env} {a b : Exp .i64} {x y : Nat} (ha : EvN e a x) (hb : EvN e b y)
    (h : y ≤ x) : EvN e (.bin .sub a b) (x - y) := by
  unfold EvN at ha hb
  have : (a.eval e - b.eval e).toNat = (a.eval e).toNat - (b.eval e).toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha, hb]; exact h)
  exact this.trans (by rw [ha, hb])

/-- The number of whole words in an argument. -/
theorem words_of {e : Env} {j : Nat} {b : ByteArray} (h : b.size < 2 ^ 64)
    (he : e.get (.i64, j) = BitVec.ofNat 64 b.size) : EvN e (.bin .lshr (v64 j) (c64 3)) (b.size / 8) :=
  EvN.lshr (k := 3) (EvN.var ((congrArg BitVec.toNat he).trans
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h)))) (by decide)

/-! ## Slices -/

def scaleD : Desc where
  name := "scale"
  old := "scale_original"
  kernel := "k1p_scale"
  params := [.bytes false, .bytes false, .word .i64 .i64]
  guard := .cmp .ule (.bin .lshr (v64 0) (c64 3)) (.bin .lshr (v64 1) (c64 3))
  ret := .bytes (.bin .mul (.bin .lshr (v64 0) (c64 3)) (lit64 8))

theorem scale_wraps : scaleD.WrapsPar scaleP := ⟨rfl, rfl, rfl⟩

theorem scale_inBounds (a b : ByteArray) (c : BitVec 64) (ha : a.size < 2 ^ 63)
    (h : a.size / 8 ≤ b.size / 8) : scaleP.seq.inBounds [.bytes a, .bytes b, .word .i64 c] = true := by
  let s0 := scaleP.seq.start [.bytes a, .bytes b, .word .i64 c]
  have v0 : s0.vars.get (.i64, 0) = BitVec.ofNat 64 a.size := rfl
  have v1 : s0.vars.get (.i64, 1) = BitVec.ofNat 64 b.size := rfl
  have hn := words_of (by omega) v0
  have hz : EvN s0.vars (.bin .mul (.bin .lshr (v64 0) (c64 3)) (lit64 8)) (a.size / 8 * 8) :=
    mul_num hn (EvN.lit 8 (by decide)) (by omega)
  have hsize : (s0.bufs.get 0).size = a.size / 8 * 8 := by
    refine Eq.trans ?_ hz
    show ((Bufs.put #[] 0 (zeros _)).get 0).size = _
    rw [Bufs.get_put_same]; exact Array.size_replicate ..
  have hok : s0.ok = true := by
    show (true && decide _) = true
    rw [Bool.true_and, decide_eq_true_eq]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq hz) (by omega)
  refine (for_rule (fun _ _ => True) (l := 0) (h := a.size / 8) (d := 1) (EvN.lit 0 (by decide)) hn
    (EvN.lit 1 (by decide)) (by decide) (by omega) hok (fun _ _ _ _ => trivial) trivial ?_).1
  intro k t hk _ tok hA hx
  have hk : k < a.size / 8 := by omega
  have hx : (t.vars.get (.i64, 5)).toNat = k := hx.trans (by omega)
  have u0 := (hA.vars (.i64, 0) (by decide) (by decide)).trans v0
  have u1 := (hA.vars (.i64, 1) (by decide) (by decide)).trans v1
  have us := (hA.size 0).trans hsize
  -- the first load
  have e1 := exec_load (inp := inputBuf [.bytes a, .bytes b, .word .i64 c]) (s := t) (w := .i64) (x := 20)
    (src := .inp 0) (off := .bin .shl (v64 5) (c64 3)) (i := k) (EvN.shl (k := 3) (EvN.var hx) (by decide) (by omega))
    (show k * 8 + 8 ≤ a.size by omega)
  generalize rd .i64 _ k = r1 at e1
  let t1 := t.setVar (.i64, 20) r1
  have w0 : t1.vars.get (.i64, 0) = BitVec.ofNat 64 a.size := (setVar_ne _ _ (by decide)).trans u0
  have w5 : (t1.vars.get (.i64, 5)).toNat = k := (congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans hx
  -- the second one, from the end
  have e2 := exec_load (inp := inputBuf [.bytes a, .bytes b, .word .i64 c]) (s := t1) (w := .i64) (x := 21)
    (src := .inp 1) (off := .bin .shl (.bin .lshr (v64 0) (c64 3) - c64 1 - v64 5) (c64 3))
    (i := a.size / 8 - 1 - k)
    (EvN.shl (k := 3) (sub_num (sub_num (words_of (by omega) w0) (EvN.lit 1 (by decide)) (by omega))
      (EvN.var w5) (by omega)) (by decide) (by omega))
    (show (a.size / 8 - 1 - k) * 8 + 8 ≤ b.size by omega)
  generalize rd .i64 _ (a.size / 8 - 1 - k) = r2 at e2
  let t2 := t1.setVar (.i64, 21) r2
  have x5 : (t2.vars.get (.i64, 5)).toNat = k := (congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans w5
  have e3 := exec_store (inp := inputBuf [.bytes a, .bytes b, .word .i64 c]) (s := t2) (w := .i64) (b := 0)
    (off := .bin .shl (v64 5) (c64 3)) (e := v64 2 * v64 20 + v64 21) (i := k)
    (EvN.shl (k := 3) (EvN.var x5) (by decide) (by omega))
    (show k * 8 + 8 ≤ (t.bufs.get 0).size by omega)
  have : scaleP.elem.exec (inputBuf [.bytes a, .bytes b, .word .i64 c]) t =
      t2.put .i64 0 k ((v64 2 * v64 20 + v64 21).eval t2.vars) := by
    refine Eq.trans ?_ e3
    exact (congrArg (Stmt.exec (inputBuf [.bytes a, .bytes b, .word .i64 c]) (.store .i64 0
      (.bin .shl (v64 5) (c64 3)) (v64 2 * v64 20 + v64 21))) ((congrArg (Stmt.exec _ _) e1).trans e2))
  rw [this]
  exact ⟨tok, trivial⟩

/-- The comparison of the two lengths. -/
theorem words_le {e : Env} {i j : Nat} {a b : ByteArray} (ha : a.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (h1 : e.get (.i64, i) = BitVec.ofNat 64 a.size) (h2 : e.get (.i64, j) = BitVec.ofNat 64 b.size) :
    truth ((Exp.cmp .ule (.bin .lshr (v64 i) (c64 3)) (.bin .lshr (v64 j) (c64 3))).eval e) =
      decide (a.size / 8 ≤ b.size / 8) := by
  refine (truth_ofBool _).trans ?_
  have h1 := words_of ha h1
  have h2 := words_of hb h2
  unfold EvN at h1 h2
  show decide (((Exp.bin .lshr (v64 i) (c64 3)).eval e).toNat ≤ ((Exp.bin .lshr (v64 j) (c64 3)).eval e).toNat) = _
  rw [h1, h2]

theorem scale_hit {a b : ByteArray} (c : BitVec 64) (ha : a.size < 2 ^ 64) (hb : b.size < 2 ^ 64) :
    scaleD.hit [.bytes a, .bytes b, .word .i64 c] = true ↔
      a.size < 2 ^ 63 ∧ b.size < 2 ^ 63 ∧ a.size / 8 ≤ b.size / 8 := by
  have v0 : (scaleD.env [.bytes a, .bytes b, .word .i64 c]).get (.i64, 0) = BitVec.ofNat 64 a.size := rfl
  have v1 : (scaleD.env [.bytes a, .bytes b, .word .i64 c]).get (.i64, 1) = BitVec.ofNat 64 b.size := rfl
  have h : scaleD.hit [.bytes a, .bytes b, .word .i64 c] =
      ((decide (a.size < 2 ^ 63) && (decide (b.size < 2 ^ 63) && true)) &&
        decide (a.size / 8 ≤ b.size / 8)) :=
    (truth_andE _ _ _).trans (congr (congrArg and ((truth_andE _ _ _).trans
      (congr (congrArg and (small_eval ha v0)) ((truth_andE _ _ _).trans
        (congr (congrArg and (small_eval hb v1)) rfl))))) (words_le ha hb v0 v1))
  rw [h]; simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem scale_size {a b : ByteArray} (c : BitVec 64) (ha : a.size < 2 ^ 64) :
    (scaleD.size [.bytes a, .bytes b, .word .i64 c]).toNat = a.size / 8 * 8 := by
  have v0 : (scaleD.env [.bytes a, .bytes b, .word .i64 c]).get (.i64, 0) = BitVec.ofNat 64 a.size := rfl
  exact mul_num (words_of ha v0) (EvN.lit 8 (by decide)) (by omega)

theorem scale_safe {a b : ByteArray} (c : BitVec 64) (ha : a.size < 2 ^ 64) (hb : b.size < 2 ^ 64) :
    scaleD.SafePar scaleP [.bytes a, .bytes b, .word .i64 c] := by
  intro h
  obtain ⟨h1, h2, h3⟩ := (scale_hit c ha hb).mp h
  have v0 : (scaleD.env [.bytes a, .bytes b, .word .i64 c]).get (.i64, 0) = BitVec.ofNat 64 a.size := rfl
  refine ⟨scale_inBounds a b c h1 h3, ?_, ?_⟩
  · have hn : scaleP.rounds [.bytes a, .bytes b, .word .i64 c] = a.size / 8 := words_of ha v0
    show scaleP.rounds _ * 8 < 2 ^ 63
    rw [hn]; omega
  · show (scaleD.size _).toNat < 2 ^ 63
    rw [scale_size c ha]; omega

variable {A : Allocator} {e : BitVec 64}

/-- **`scale`, for all arrays and every number of chunks.** `p` and `q` are borrowed objects for `a` and
`b`. If the guard holds (`scale_hit` says when) the call returns a new `ByteArray` with
`scaleP.seq.denote`; else it is the call of the original function. -/
theorem scale_correct (R : Runtime A) {W : Nat} (hp : scaleP.ok W = true)
    (hf : scaleD.fresh (scaleP.parModule W) = true) (st : ExecState)
    (T : Threads A (wrapPar scaleD scaleP W) st.globals (startName scaleP.name) e)
    (he : st.globals.lookup (startName scaleP.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF st.mem) {p q : Ptr} {a b : ByteArray} (c : BitVec 64)
    (h1 : Object st.mem p 1 a.size a) (h2 : Object st.mem q 1 b.size b) {rest : List Ptr}
    (href : R.refs.Refs st.mem rest)
    (hr : a.size < 2 ^ 63 → A.Room (W * T.cost + allocCost (scaleP.ctlSize W) + allocCost (24 + a.size / 8 * 8)) st.mem) :
    scaleD.Does R (wrapPar scaleD scaleP W) st [.bytes a, .bytes b, .word .i64 c]
      [.ptr p, .ptr q, .bits .i64 c] (scaleP.seq.denote [.bytes a, .bytes b, .word .i64 c]) rest := by
  have hrep : ObjRep st.mem scaleD.params [.bytes a, .bytes b, .word .i64 c]
      [.ptr p, .ptr q, .bits .i64 c] := .bytes false a p h1 (.bytes false b q h2 (.word .i64 .i64 c .nil))
  have ha := hrep.lt hm a (by simp)
  have hb := hrep.lt hm b (by simp)
  refine wrapped_par_correct R hp hf scale_wraps st T he hal hm hrep (scale_safe c ha hb) href fun h => ?_
  have : scaleD.cost [.bytes a, .bytes b, .word .i64 c] = allocCost (24 + a.size / 8 * 8) :=
    congrArg (fun n => allocCost (24 + n)) (scale_size c ha)
  rw [this]; exact hr ((scale_hit c ha hb).mp h).1

/-! ## A reduction -/

def sumD (owned : Bool) : Desc where
  name := "sum"
  old := "sum_original"
  kernel := "k1p_sum_words"
  params := [.bytes owned]
  guard := .lit 1#1
  ret := .bytes (lit64 8)

theorem sum_wraps (o : Bool) : (sumD o).WrapsPar sumWordsP := ⟨rfl, rfl, rfl⟩

theorem sum_inBounds (a : ByteArray) (ha : a.size < 2 ^ 64) : sumWordsP.seq.inBounds [.bytes a] = true := by
  let s0 := sumWordsP.seq.start [.bytes a]
  let s1 := s0.setVar (.i64, 4) 0
  have v0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 a.size := rfl
  have hn := words_of ha v0
  have hsize : (s1.bufs.get 0).size = 8 := by
    show ((Bufs.put #[] 0 (zeros _)).get 0).size = _
    rw [Bufs.get_put_same]; exact Array.size_replicate ..
  have L := for_rule (inp := inputBuf [.bytes a]) (x := 3) (lo := lit64 0)
    (hi := .bin .lshr (v64 0) (c64 3)) (step := lit64 1)
    (body := sumWordsP.foldS [v64 20] [v64 4 + v64 5]) (s := s1)
    (fun _ t => (t.bufs.get 0).size = 8) (l := 0) (h := a.size / 8) (d := 1) (EvN.lit 0 (by decide)) hn
    (EvN.lit 1 (by decide)) (by decide) (by omega) (by rfl) (fun _ _ _ h => h) hsize (by
      intro k t hk ht tok hA hx
      have hk : k < a.size / 8 := by omega
      have hx : (t.vars.get (.i64, 3)).toNat = k := hx.trans (by omega)
      have e1 := exec_load (inp := inputBuf [.bytes a]) (s := t) (w := .i64) (x := 20)
        (src := .inp 0) (off := .bin .shl (v64 3) (c64 3)) (i := k)
        (EvN.shl (k := 3) (EvN.var hx) (by decide) (by omega)) (show k * 8 + 8 ≤ a.size by omega)
      have e2 := congrArg (Stmt.exec (inputBuf [.bytes a])
        (.seq (setAll 5 [v64 20]) (sumWordsP.joinS [v64 4 + v64 5]))) e1
      have e3 : (sumWordsP.foldS [v64 20] [v64 4 + v64 5]).exec (inputBuf [.bytes a]) t = _ := e2
      rw [e3]
      exact ⟨tok, ht⟩)
  have e := exec_store (inp := inputBuf [.bytes a]) (w := .i64) (b := 0) (off := lit64 0) (e := v64 4)
    (i := 0) (EvN.lit 0 (by decide)) (show 0 * 8 + 8 ≤ _ by rw [L.2]; decide)
  exact (congrArg St.ok e).trans L.1

theorem sum_hit (o : Bool) {a : ByteArray} (ha : a.size < 2 ^ 64) :
    (sumD o).hit [.bytes a] = true ↔ a.size < 2 ^ 63 := by
  have v0 : ((sumD o).env [.bytes a]).get (.i64, 0) = BitVec.ofNat 64 a.size := rfl
  have h : (sumD o).hit [.bytes a] = ((decide (a.size < 2 ^ 63) && true) && true) :=
    (truth_andE _ _ _).trans (congr (congrArg and ((truth_andE _ _ _).trans
      (congr (congrArg and (small_eval ha v0)) rfl))) rfl)
  rw [h, Bool.and_true, Bool.and_true, decide_eq_true_eq]

theorem sum_safe (o : Bool) {a : ByteArray} (ha : a.size < 2 ^ 64) :
    (sumD o).SafePar sumWordsP [.bytes a] := fun _ =>
  ⟨sum_inBounds a ha, ⟨_, Splits.of_assoc (add_assoc1 fun _ _ => rfl) rfl (fun _ _ => rfl) _ (fun _ => rfl) _⟩,
    show (8#64).toNat < 2 ^ 63 by decide⟩

/-- **`sum`, for all arrays and every number of chunks**, with a borrowed or an owned argument. -/
theorem sum_correct (R : Runtime A) {W : Nat} (hp : sumWordsP.ok W = true) {o : Bool}
    (hf : (sumD o).fresh (sumWordsP.parModule W) = true) (st : ExecState)
    (T : Threads A (wrapPar (sumD o) sumWordsP W) st.globals (startName sumWordsP.name) e)
    (he : st.globals.lookup (startName sumWordsP.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF st.mem) {p : Ptr} {a : ByteArray} (ho : Object st.mem p 1 a.size a) {rest : List Ptr}
    (href : R.refs.Refs st.mem ((if o then [p] else []) ++ rest))
    (hr : A.Room (W * T.cost + allocCost (sumWordsP.ctlSize W) + allocCost 32) st.mem) :
    (sumD o).Does R (wrapPar (sumD o) sumWordsP W) st [.bytes a] [.ptr p]
      (sumWordsP.seq.denote [.bytes a]) rest := by
  have hrep : ObjRep st.mem (sumD o).params [.bytes a] [.ptr p] := .bytes o a p ho .nil
  have ha := hrep.lt hm a (by simp)
  have hown : ownedPtrs (sumD o).params [.ptr p] = if o then [p] else [] := by cases o <;> rfl
  exact wrapped_par_correct R hp hf (sum_wraps o) st T he hal hm hrep (sum_safe o ha)
    (by rw [hown]; exact href) fun _ => hr

/-! ## Concrete calls -/

/-- The three words as a Lean `ByteArray` of capacity 40. -/
def bytesMem (rc : Nat) : ByteMem := objMem rc 248 1 1 24 40 threeWords

theorem three_object (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Object (bytesMem rc) 4096 1 threeWords.size threeWords := by
  refine ⟨⟨_, by rw [bytesMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide +kernel⟩,
    by decide, ?_, by decide, by decide +kernel, ?_⟩
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> (unfold Holds; decide +kernel)

theorem three_refs (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    (runtimeModel bump rfl).refs.Refs (bytesMem rc) ([4096] ++ []) := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨⟨_, by rw [bytesMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide⟩, rc, ?_⟩
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- The system of a wrapped parallel kernel. -/
noncomputable abbrev wsys (d : Desc) (P : Par) (W : Nat) (refuse : BitVec 64 → ByteMem → Bool)
    (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) : Allocator :=
  sched (wrapPar d P W) (startAt P) (startName P.name) 1048576 refuse mix

/-- `scale` with the same borrowed array twice and three chunks, whichever threads start and however they interleave. -/
theorem scale_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) (refuse : BitVec 64 → ByteMem → Bool)
    (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) : ∃ q m',
    New (bytesMem rc) m' q 1 248 1 24 (ofWords [13, -21, 11]) ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith (wrapPar scaleD scaleP 3) f
      { mem := bytesMem rc, globals := startAt scaleP } (some dst) .ccc ptrTy "scale"
      [.ptr 4096, .ptr 4096, .bits .i64 2] (rtOracle (wsys scaleD scaleP 3 refuse mix).oracle) =
        .inr (bindReg { mem := m', globals := startAt scaleP } dst (.ptr q)) := by
  have D := scale_correct (runtimeModel (wsys scaleD scaleP 3 refuse mix) rfl) (W := 3)
    (by decide +kernel) (by decide +kernel) { mem := bytesMem rc, globals := startAt scaleP }
    schedThreads.withRt (by simp [startAt])
    (fun k hk => by have : k.base % 16 = 0 := hk; omega)
    (objMem_wf _ _ _ _ _ _ _ (by decide)) 2 (three_object rc h) (three_object rc h) (rest := [])
    (fun _ h => (List.not_mem_nil h).elim)
    (fun _ => objMem_room _ _ _ _ _ _ _ (by show _ + _ + (_ * 0 + _ + _) < _; decide +kernel))
  obtain ⟨v, m', g, _, _, h2, h3⟩ := D.1 ((scale_hit _ (by decide +kernel) (by decide +kernel)).mpr
    (by decide +kernel))
  obtain ⟨q, b, e, rfl, g⟩ : ∃ q b, scaleP.seq.denote [.bytes threeWords, .bytes threeWords, .word .i64 2] =
    .buf b ∧ v = .ptr q ∧ New (bytesMem rc) m' q 1 248 1 b.size b := g
  obtain rfl : ofWords [13, -21, 11] = b := Res.buf.inj (threads_values.2.symm.trans e)
  exact ⟨q, m', g, h2, h3⟩

/-- `sum` with an owned array, exclusive, shared or persistent, and three chunks: 5 - 7 + 3 = 1. -/
theorem sum_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) (refuse : BitVec 64 → ByteMem → Bool)
    (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) : ∃ q m',
    New (bytesMem rc) m' q 1 248 1 8 (ofWords [1]) ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith (wrapPar (sumD true) sumWordsP 3) f
      { mem := bytesMem rc, globals := startAt sumWordsP } (some dst) .ccc ptrTy "sum"
      [.ptr 4096] (rtOracle (wsys (sumD true) sumWordsP 3 refuse mix).oracle) =
        .inr (bindReg { mem := m', globals := startAt sumWordsP } dst (.ptr q)) := by
  have D := sum_correct (runtimeModel (wsys (sumD true) sumWordsP 3 refuse mix) rfl) (W := 3)
    (by decide +kernel) (by decide +kernel) { mem := bytesMem rc, globals := startAt sumWordsP }
    schedThreads.withRt (by simp [startAt])
    (fun k hk => by have : k.base % 16 = 0 := hk; omega)
    (objMem_wf _ _ _ _ _ _ _ (by decide)) (three_object rc h) (rest := []) (three_refs rc h)
    (objMem_room _ _ _ _ _ _ _ (by show _ + _ + (_ * 0 + _ + _) < _; decide +kernel))
  obtain ⟨v, m', g, _, _, h2, h3⟩ := D.1 ((sum_hit _ (by decide +kernel)).mpr (by decide +kernel))
  obtain ⟨q, b, e, rfl, g⟩ : ∃ q b, sumWordsP.seq.denote [.bytes threeWords] =
    .buf b ∧ v = .ptr q ∧ New (bytesMem rc) m' q 1 248 1 b.size b := g
  obtain rfl : ofWords [1] = b := Res.buf.inj
    ((show sumWordsP.seq.denote [.bytes threeWords] = .buf (ofWords [1]) by decide +kernel).symm.trans e)
  exact ⟨q, m', g, h2, h3⟩

end Demo

end LeanNative.Loop
