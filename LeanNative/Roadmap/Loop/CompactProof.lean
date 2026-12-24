import LeanNative.Roadmap.Loop.CompactK
import LeanNative.Roadmap.Loop.WalshProof
import LeanNative.Roadmap.Loop.Own

/-!
# `compactK p` writes the array of the numbers that pass the test

`kept p b t`: the numbers among the first `t` that pass. `Inv` is the invariant of both loops.
-/

set_option linter.unusedSimpArgs false
set_option allowUnsafeReducibility true

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open LeanNative.Backend.LLVMAst (compress keptLanes)
open Pred (M16 V16 B16)

section
attribute [local reducible] IntWidth.bits

/-! ## One block -/

theorem range16 : List.range 16 = (List.finRange 16).map fun i => i.val := by decide

theorem keptLanes_eq (g : Nat → Bool) (f : Nat → W32) :
    keptLanes (B16 g) (L16 f) = ((List.range 16).filter g).map f := by
  rw [range16]; unfold keptLanes
  generalize List.finRange 16 = l
  have hb (i : Fin 16) : ((B16 g)[i] == 1#1) = g i := by
    rw [show (B16 g)[i] = BitVec.ofBool (g i) from Vector.getElem_ofFn _]; cases g i <;> rfl
  have hf (i : Fin 16) : (L16 f)[i] = f i := Vector.getElem_ofFn _
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons, hb, hf, List.map_cons, List.filter_cons]
    cases g i
    · exact ih
    · exact congrArg (f i :: ·) ih

/-- The kept numbers of a block. -/
def blockOf (g : Nat → Bool) (f : Nat → W32) : List (BitVec 32) := ((List.range 16).filter g).map f

theorem compress_eq (g : Nat → Bool) (f : Nat → W32) :
    compress (B16 g) (L16 f) = L16 fun i => (blockOf g f).getD i 0 := by
  unfold compress; rw [keptLanes_eq]; rfl

theorem blockOf_length (g : Nat → Bool) (f : Nat → W32) : (blockOf g f).length = (List.range 16).countP g := by
  rw [blockOf, List.length_map, List.countP_eq_length_filter]

theorem blockOf_le (g : Nat → Bool) (f : Nat → W32) : (blockOf g f).length ≤ 16 := by
  rw [blockOf, List.length_map]; exact List.length_filter_le _ _

/-- The 32 words that a block writes. -/
def halves (l : List (BitVec 32)) (k : Nat) : BitVec 32 :=
  if k % 2 = 0 then l.getD (k / 2) 0 <<< 1 ||| 1#32 else l.getD (k / 2) 0 >>> 31

theorem zip_lo (i : Nat) (hi : i < 16) :
    maskAt (zipMask 0) 16 i = if i % 2 = 0 then i / 2 else 16 + i / 2 := by
  revert i; decide
theorem zip_hi (i : Nat) (hi : i < 16) :
    maskAt (zipMask 8) 16 i = if i % 2 = 0 then 8 + i / 2 else 24 + i / 2 := by
  revert i; decide

theorem u_eval {env : Env} (i : Nat) : (u i).eval env = env.get (.vec 16 .i32, i) := rfl

theorem pack16_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {P J : Nat} (hP : rg s 2 = P * 4)
    (hp : (P + 16) * 4 ≤ (inp 0).size) (hJ : rg s 3 = J * 4) (hj : (J + 32) * 4 ≤ (s.bufs.get 0).size)
    (hs : (s.bufs.get 0).size < 2 ^ 64) :
    ((block (pack16 p)).exec inp s).ok = s.ok ∧
    ((block (pack16 p)).exec inp s).vars.get (.vec 16 .i1, 0) = B16 (fun i => p.bit (rd .i32 (inp 0) (P + i))) ∧
    ∀ x, rd .i32 (((block (pack16 p)).exec inp s).bufs.get 0) x =
      if J ≤ x ∧ x < J + 32 then
        halves (blockOf (fun i => p.bit (rd .i32 (inp 0) (P + i))) fun i => rd .i32 (inp 0) (P + i)) (x - J)
      else rd .i32 (s.bufs.get 0) x := by
  obtain ⟨f, ef⟩ : ∃ f : Nat → W32, f = fun i => rd .i32 (inp 0) (P + i) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g : Nat → Bool, g = fun i => p.bit (f i) := ⟨_, rfl⟩
  have eg' : (fun i => p.bit (rd .i32 (inp 0) (P + i))) = g := by rw [eg, ef]
  rw [eg', ← ef]
  generalize hl : blockOf g f = l
  unfold pack16
  simp only [exec_block_cons]
  rw [exec_vload (src := .inp 0) (p := P) (show EvN s.vars (q 2) (P * 4) from hP) hp]
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 16 .i32, 0) (L16 f) := ⟨_, rfl⟩
  rw [show (Src.inp 0).get inp s = inp 0 from rfl, show (L16 fun l => rd .i32 (inp 0) (P + l)) = L16 f by rw [ef], ← e1]
  have v1 : (u 0).eval s1.vars = L16 f := by rw [e1]; exact setVar_same _ _ _
  have r1 : (Stmt.vset 16 .i1 0 (p.vec (u 0))).exec inp s1 = s1.setVar (.vec 16 .i1, 0) (B16 g) :=
    congrArg (s1.setVar _) ((Pred.vec_eval v1 p).trans (by rw [eg]))
  rw [r1]
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = s1.setVar (.vec 16 .i1, 0) (B16 g) := ⟨_, rfl⟩
  rw [← e2]
  have v2 : (u 0).eval s2.vars = L16 f := by rw [e2]; exact (setVar_ne _ _ (by decide)).trans v1
  have m2 : mk0.eval s2.vars = B16 g := by rw [e2]; exact setVar_same _ _ _
  have r2 : (Stmt.vset 16 .i32 1 (.compress mk0 (u 0))).exec inp s2 =
      s2.setVar (.vec 16 .i32, 1) (L16 fun i => l.getD i 0) :=
    congrArg (s2.setVar _) ((congr (congrArg compress m2) v2).trans ((compress_eq g f).trans (by rw [hl])))
  rw [r2]
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.setVar (.vec 16 .i32, 1) (L16 fun i => l.getD i 0) := ⟨_, rfl⟩
  rw [← e3]
  have v3 : (u 1).eval s3.vars = L16 fun i => l.getD i 0 := by rw [e3]; exact setVar_same _ _ _
  obtain ⟨lo, elo⟩ : ∃ lo : Nat → W32, lo = fun i => (l.getD i 0 <<< 1 ||| 1#32 : BitVec 32) := ⟨_, rfl⟩
  obtain ⟨hi, ehi⟩ : ∃ hi : Nat → W32, hi = fun i => (l.getD i 0 >>> 31 : BitVec 32) := ⟨_, rfl⟩
  have r3 : (Stmt.vset 16 .i32 2 (.bin .or_ (.bin .shl (u 1) (d32 1)) (d32 1))).exec inp s3 =
      s3.setVar (.vec 16 .i32, 2) (L16 lo) :=
    congrArg (s3.setVar _) ((Pred.bin_splat .or_ (Pred.bin_splat .shl v3 1#32) 1#32).trans (by rw [elo]; rfl))
  rw [r3]
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = s3.setVar (.vec 16 .i32, 2) (L16 lo) := ⟨_, rfl⟩
  rw [← e4]
  have v4 : (u 1).eval s4.vars = L16 fun i => l.getD i 0 := by
    rw [e4]; exact (setVar_ne _ _ (by decide)).trans v3
  have r4 : (Stmt.vset 16 .i32 3 (.bin .lshr (u 1) (d32 31))).exec inp s4 =
      s4.setVar (.vec 16 .i32, 3) (L16 hi) :=
    congrArg (s4.setVar _) ((Pred.bin_splat .lshr v4 31#32).trans (by rw [ehi]; rfl))
  rw [r4]
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = s4.setVar (.vec 16 .i32, 3) (L16 hi) := ⟨_, rfl⟩
  rw [← e5]
  have a2 : (u 2).eval s5.vars = L16 lo := by
    rw [e5]; refine (setVar_ne _ _ (by decide)).trans ?_; rw [e4]; exact setVar_same _ _ _
  have a3 : (u 3).eval s5.vars = L16 hi := by rw [e5]; exact setVar_same _ _ _
  have j5 : rg s5 3 = J * 4 := by
    rw [← hJ, e5, e4, e3, e2, e1]; refine congrArg BitVec.toNat ?_
    iterate 4 refine (setVar_ne _ _ (by decide)).trans ?_
    exact setVar_ne _ _ (by decide)
  have b5 : s5.bufs = s.bufs := by rw [e5, e4, e3, e2, e1]; rfl
  have m5 : s5.vars.get (.vec 16 .i1, 0) = B16 g := by
    rw [e5, e4, e3]
    iterate 3 refine (setVar_ne _ _ (by decide)).trans ?_
    exact m2
  have o5 : s5.ok = s.ok := by rw [e5, e4, e3, e2, e1]; rfl
  rw [exec_vstore (p := J) (show EvN s5.vars (q 3) (J * 4) from j5) (eval_shuffle a2 a3) (by rw [b5]; omega)]
  have j6 : EvN s5.vars (q 3 + c 64) ((J + 16) * 4) :=
    (EvN.add (show EvN s5.vars (q 3) (J * 4) from j5) (EvN.lit 64 (by decide)) (by omega)).to (by omega)
  have z5 : (J + 16) * 4 ≤ (s5.bufs.get 0).size := by rw [b5]; omega
  rw [exec_vstore (p := J + 16) (by exact j6) (eval_shuffle (by exact a2) (by exact a3))
    (by rw [size_putV z5, b5]; omega)]
  refine ⟨o5, m5, fun x => ?_⟩
  show rd .i32 ((putV _ _ _ _).bufs.get 0) x = _
  rw [rd_putV (by rw [size_putV z5, b5]; omega), rd_putV z5, b5]
  by_cases h1 : J + 16 ≤ x ∧ x < J + 16 + 16
  · rw [ite_eq_left h1, ite_eq_left (show J ≤ x ∧ x < J + 32 by omega), zip_hi _ (by omega)]
    unfold halves
    by_cases h2 : (x - (J + 16)) % 2 = 0
    · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_left (by omega), elo]
      show (l.getD _ 0 <<< 1 ||| 1#32 : BitVec 32) = _
      rw [show 8 + (x - (J + 16)) / 2 = (x - J) / 2 by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), ehi]
      show (l.getD _ 0 >>> 31 : BitVec 32) = _
      rw [show 24 + (x - (J + 16)) / 2 - 16 = (x - J) / 2 by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : J ≤ x ∧ x < J + 16
    · rw [ite_eq_left h2, ite_eq_left (show J ≤ x ∧ x < J + 32 by omega), zip_lo _ (by omega)]
      unfold halves
      by_cases h3 : (x - J) % 2 = 0
      · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_left h3, elo]
      · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h3, ehi]
        show (l.getD _ 0 >>> 31 : BitVec 32) = _
        rw [show 16 + (x - J) / 2 - 16 = (x - J) / 2 by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-! ## The count -/

theorem from_at (k i : Nat) (hi : i < 16) : maskAt (from_ k) 16 i = (i + k) % 16 := by
  unfold maskAt from_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  omega

theorem fold_step {inp : Nat → ByteArray} {s : St} {h : Nat → Nat} (k : Nat)
    (hv : s.vars.get (.vec 16 .i32, 4) = L16 fun i => BitVec.ofNat 32 (h i)) :
    (Stmt.vset 16 .i32 4 (.bin .add (u 4) (.shuffle (from_ k) (u 4) (u 4)))).exec inp s =
      s.setVar (.vec 16 .i32, 4) (L16 fun i => BitVec.ofNat 32 (h i + h ((i + k) % 16))) := by
  refine congrArg (s.setVar _) ?_
  refine (congr (congrArg (Vector.zipWith _) (show (u 4).eval s.vars = _ from hv))
    (eval_shuffle (mask := from_ k) (show (u 4).eval s.vars = _ from hv) (show (u 4).eval s.vars = _ from hv))).trans ?_
  refine (L16_bin _ _ _).trans (L16_congr fun i hi => ?_)
  show BitVec.ofNat 32 (h i) + (if maskAt (from_ k) 16 i < 16 then BitVec.ofNat 32 (h (maskAt (from_ k) 16 i)) else _) = _
  rw [from_at k i hi, ite_eq_left (Nat.mod_lt _ (by decide)), BitVec.ofNat_add]

theorem count_sum (g : Nat → Bool) (h : Nat → Nat) (e : ∀ i, h i = if g i then 1 else 0) :
    h 0 + h 8 + (h 4 + h 12) + (h 2 + h 10 + (h 6 + h 14)) +
      (h 1 + h 9 + (h 5 + h 13) + (h 3 + h 11 + (h 7 + h 15))) = (List.range 16).countP g := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide]
  simp only [List.countP_cons, List.countP_nil, ← e]
  omega

theorem count16_exec {inp : Nat → ByteArray} {s : St} {g : Nat → Bool}
    (hm : s.vars.get (.vec 16 .i1, 0) = B16 g) :
    ((block count16).exec inp s).ok = s.ok ∧ ((block count16).exec inp s).bufs = s.bufs ∧
    ((block count16).exec inp s).vars.get (.i32, 0) = BitVec.ofNat 32 ((List.range 16).countP g) := by
  obtain ⟨h, eh⟩ : ∃ h : Nat → Nat, h = fun i => if g i then 1 else 0 := ⟨_, rfl⟩
  unfold count16
  simp only [exec_block_cons]
  have r0 : (Stmt.vset 16 .i32 4 (.sel (w' := .i1) .ne mk0 (.splat (.lit 0#1)) (d32 1) (d32 0))).exec inp s =
      s.setVar (.vec 16 .i32, 4) (L16 fun i => BitVec.ofNat 32 (h i)) := by
    refine congrArg (s.setVar _) ?_
    show Vector.ofFn (fun i : Fin 16 => if CmpOp.eval .ne (mk0.eval s.vars)[i] (Vector.replicate 16 0#1)[i] then
      (Vector.replicate 16 1#32)[i] else (Vector.replicate 16 0#32)[i]) = _
    rw [show mk0.eval s.vars = _ from hm]
    refine congrArg Vector.ofFn (funext fun i => ?_)
    rw [show (B16 g)[i] = BitVec.ofBool (g i) from Vector.getElem_ofFn _,
      show (Vector.replicate 16 0#1)[i] = 0#1 from Vector.getElem_replicate _,
      show (Vector.replicate 16 1#32)[i] = 1#32 from Vector.getElem_replicate _,
      show (Vector.replicate 16 0#32)[i] = 0#32 from Vector.getElem_replicate _, eh]
    show _ = BitVec.ofNat 32 (if g i then 1 else 0)
    cases g i <;> rfl
  rw [r0, fold_step 8 (setVar_same _ _ _), fold_step 4 (h := fun i => h i + h ((i + 8) % 16)) (setVar_same _ _ _),
    fold_step 2 (setVar_same _ _ _), fold_step 1 (setVar_same _ _ _)]
  refine ⟨rfl, rfl, ?_⟩
  refine (setVar_same _ _ _).trans ?_
  rw [u_eval, setVar_same, ← count_sum g h fun i => by rw [eh]]
  rfl

/-! ## The invariant -/

def kept (p : Pred) (b : ByteArray) (t : Nat) : List (BitVec 32) := ((List.range t).map (rd .i32 b)).filter p.bit

theorem kept_le (p : Pred) (b : ByteArray) (t : Nat) : (kept p b t).length ≤ t := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, List.length_range]; exact Nat.le_refl _

theorem kept_block (p : Pred) (b : ByteArray) (t : Nat) :
    kept p b (t + 16) = kept p b t ++ blockOf (fun i => p.bit (rd .i32 b (t + i))) fun i => rd .i32 b (t + i) := by
  unfold kept blockOf
  rw [List.range_add, List.map_append]
  refine (List.filter_append ..).trans (congrArg (HAppend.hAppend _) ?_)
  rw [List.map_map]
  exact List.filter_map ..

theorem kept_succ (p : Pred) (b : ByteArray) (t : Nat) :
    kept p b (t + 1) = kept p b t ++ if p.bit (rd .i32 b t) then [rd .i32 b t] else [] := by
  unfold kept
  rw [List.range_succ, List.map_append]
  refine (List.filter_append ..).trans (congrArg (HAppend.hAppend _) ?_)
  exact List.filter_cons

structure Inv (p : Pred) (b : ByteArray) (n t : Nat) (s : St) : Prop where
  j : rg s 3 = 16 + 8 * (kept p b t).length
  slot : ∀ i, i < (kept p b t).length → rd .i64 (s.bufs.get 0) (2 + i) = box32 ((kept p b t).getD i 0)
  cap : rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 n

theorem halves_box (l : List (BitVec 32)) (b : ByteArray) (i k : Nat)
    (h1 : rd .i32 b (2 * i) = halves l (2 * k)) (h2 : rd .i32 b (2 * i + 1) = halves l (2 * k + 1)) :
    rd .i64 b i = box32 (l.getD k 0) := by
  unfold halves at h1 h2
  rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega] at h1
  rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega] at h2
  generalize l.getD k 0 = v at h1 h2 ⊢
  refine rd_whole (h1.trans ?_) (h2.trans ?_)
  · show (BitVec.or (BitVec.shiftLeft v 1) 1#32 : BitVec 32) = _
    rw [← box32_eq]
    change BitVec 32 at v
    show (v <<< 1 ||| 1#32) = ((v.setWidth 64 <<< 1) + 1#64).setWidth 32
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    have ho : (v <<< 1 ||| 1#32) = (v <<< 1) + 1#32 := by
      refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
      ext i hi
      cases i <;> simp
    rw [ho]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · change BitVec 32 at v
    show (v >>> 31) = ((box32 v) >>> 32).setWidth 32
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    rw [box32]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

theorem getD_append_lt {l l' : List (BitVec 32)} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_append_ge {l l' : List (BitVec 32)} {i : Nat} (h : l.length ≤ i) : (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- A word of 64 bits outside the words of 32 bits that have changed. -/
theorem rd_keep {b b' : ByteArray} {i : Nat} (h1 : rd .i32 b' (2 * i) = rd .i32 b (2 * i))
    (h2 : rd .i32 b' (2 * i + 1) = rd .i32 b (2 * i + 1)) : rd .i64 b' i = rd .i64 b i := by
  apply BitVec.eq_of_toNat_eq
  rw [rd_nat, rd_nat, h1, h2]

theorem next_exec {inp : Nat → ByteArray} {s : St} {e : Exp .i64} {J m : Nat} (hj : rg s 3 = J)
    (he : EvN s.vars e m) (h : J + m * 8 < 2 ^ 64) : rg ((next e).exec inp s) 3 = J + m * 8 :=
  (set_ok (inp := inp) (s := s) (i := 3) (EvN.add (show EvN s.vars (q 3) J from hj)
    (EvN.mul he (EvN.lit 8 (by decide)) (by omega)) h)).1

theorem sixteen_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p (inp 0) n t s)
    (h2 : rg s 2 = t * 4) (ht : t + 16 ≤ n) (hn : n * 4 ≤ (inp 0).size) (hb : (s.bufs.get 0).size = 16 + 8 * n)
    (hs : n < 2 ^ 60) :
    ((sixteen p).exec inp s).ok = s.ok ∧ Inv p (inp 0) n (t + 16) ((sixteen p).exec inp s) := by
  have hm := kept_le p (inp 0) t
  have hk := kept_block p (inp 0) t
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) t := ⟨_, rfl⟩
  have I1 := I.j; have I2 := I.slot; have I3 := I.cap
  rw [← eK] at hm hk I1 I2
  obtain ⟨a1, a2, a3⟩ := pack16_exec (inp := inp) (s := s) p (P := t) (J := 2 * (2 + K.length)) h2 (by omega)
    (by omega) (by omega) (by omega)
  have a4 : rg ((block (pack16 p)).exec inp s) 3 = rg s 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [pack16, block, Stmt.assigned]) s)
  obtain ⟨t1, e1⟩ : ∃ t1, t1 = (block (pack16 p)).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4
  obtain ⟨b1, b2, b3⟩ := count16_exec (inp := inp) a2
  have b4 : rg ((block count16).exec inp t1) 3 = rg t1 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [count16, block, Stmt.assigned]) t1)
  obtain ⟨t2, e2⟩ : ∃ t2, t2 = (block count16).exec inp t1 := ⟨_, rfl⟩
  rw [← e2] at b1 b2 b3 b4
  obtain ⟨B, eB⟩ : ∃ B, B = blockOf (fun i => p.bit (rd .i32 (inp 0) (t + i))) fun i => rd .i32 (inp 0) (t + i) := ⟨_, rfl⟩
  have hB : B.length ≤ 16 := by rw [eB]; exact blockOf_le _ _
  rw [← blockOf_length _ fun i => rd .i32 (inp 0) (t + i), ← eB] at b3
  rw [← eB] at a3 hk
  have hc : EvN t2.vars (.conv false .i64 (.var 0 : Exp .i32)) B.length := by
    show ((t2.vars.get (.i32, 0)).setWidth 64).toNat = _
    rw [b3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show B.length % 2 ^ 32 % 2 ^ 64 = _
    omega
  have ex : (sixteen p).exec inp s = (next (.conv false .i64 (.var 0 : Exp .i32))).exec inp t2 := by
    rw [e2, e1]; rfl
  have hbuf : ((sixteen p).exec inp s).bufs = t1.bufs := by rw [ex]; exact b2
  have hj := next_exec (inp := inp) (b4.trans (a4.trans I1)) hc (by omega)
  refine ⟨by rw [ex]; exact b1.trans a1, ?_, ?_, ?_⟩
  · rw [ex, hj, hk, List.length_append]; omega
  · intro i hi
    rw [hk] at hi ⊢
    rw [List.length_append] at hi
    rw [hbuf]
    by_cases h : i < K.length
    · rw [getD_append_lt h, ← I2 i h]
      exact rd_keep ((a3 _).trans (ite_eq_right (by omega))) ((a3 _).trans (ite_eq_right (by omega)))
    · rw [getD_append_ge (by omega)]
      exact halves_box B _ _ _ ((a3 _).trans ((ite_eq_left (by omega)).trans (congrArg (halves B) (by omega))))
        ((a3 _).trans ((ite_eq_left (by omega)).trans (congrArg (halves B) (by omega))))
  · rw [hbuf, ← I3]
    exact rd_keep ((a3 _).trans (ite_eq_right (by omega))) ((a3 _).trans (ite_eq_right (by omega)))

theorem one_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p (inp 0) n t s)
    (h2 : rg s 2 = t * 4) (ht : t < n) (hn : n * 4 ≤ (inp 0).size) (hb : (s.bufs.get 0).size = 16 + 8 * n)
    (hs : n < 2 ^ 60) :
    ((one p).exec inp s).ok = s.ok ∧ Inv p (inp 0) n (t + 1) ((one p).exec inp s) := by
  have hm := kept_le p (inp 0) t
  have hk := kept_succ p (inp 0) t
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) t := ⟨_, rfl⟩
  have I1 := I.j; have I2 := I.slot; have I3 := I.cap
  rw [← eK] at hm hk I1 I2
  obtain ⟨v, ev⟩ : ∃ v, v = rd .i32 (inp 0) t := ⟨_, rfl⟩
  rw [← ev] at hk
  have r1 : (Stmt.load .i32 0 (.inp 0) (q 2)).exec inp s = s.setVar (.i32, 0) v := by
    rw [ev]; exact exec_load (i := t) (show EvN s.vars (q 2) (t * 4) from h2) (by show t * 4 + 4 ≤ (inp 0).size; omega)
  obtain ⟨t1, e1⟩ : ∃ t1, t1 = s.setVar (.i32, 0) v := ⟨_, rfl⟩
  have j1 : rg t1 3 = 16 + 8 * K.length := by
    rw [← I1, e1]; exact congrArg BitVec.toNat (setVar_ne _ _ (by decide))
  have b1 : t1.bufs = s.bufs := by rw [e1]; rfl
  have w1 : t1.vars.get (.i32, 0) = v := by rw [e1]; exact setVar_same _ _ _
  have z1 : (2 + K.length) * 8 + 8 ≤ (t1.bufs.get 0).size := by rw [b1]; omega
  obtain ⟨E, eE⟩ : ∃ E : Exp .i64, E = .bin .add (.bin .shl (.conv false .i64 (.var 0 : Exp .i32)) (c 1)) (c 1) := ⟨_, rfl⟩
  have hE : E.eval t1.vars = box32 v := by
    rw [eE]
    show ((t1.vars.get (.i32, 0)).setWidth 64 <<< 1) + 1#64 = _
    rw [w1]; exact box32_eq v
  have r2 : (Stmt.store .i64 0 (q 3) E).exec inp t1 = t1.put .i64 0 (2 + K.length) (box32 v) := by
    rw [← hE]
    exact exec_store (i := 2 + K.length) (show EvN t1.vars (q 3) ((2 + K.length) * 8) from j1.trans (by omega)) z1
  obtain ⟨t2, e2⟩ : ∃ t2, t2 = t1.put .i64 0 (2 + K.length) (box32 v) := ⟨_, rfl⟩
  have rb : ∀ i, rd .i64 (t2.bufs.get 0) i = if i = 2 + K.length then box32 v else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [e2, put_rd (by decide) _ _ z1, b1]
  have w2 : t2.vars = t1.vars := by rw [e2]; rfl
  have ex : (one p).exec inp s = (next (.conv false .i64 (p.scalar (.var 0)))).exec inp t2 := by
    rw [e2, ← r2, e1, ← r1, eE]; rfl
  have hc : EvN t2.vars (.conv false .i64 (p.scalar (.var 0))) (if p.bit v then 1 else 0) := by
    show ((Exp.eval t2.vars (p.scalar (.var 0))).setWidth 64).toNat = _
    rw [Pred.scalar_eval, w2, show (Exp.var 0 : Exp .i32).eval t1.vars = v from w1]
    cases p.bit v <;> rfl
  have hj := next_exec (inp := inp) (J := 16 + 8 * K.length) (by unfold rg; rw [w2]; exact j1) hc (by split <;> omega)
  have hbuf : ((one p).exec inp s).bufs = t2.bufs := by rw [ex]; rfl
  refine ⟨by rw [ex, show ((next (.conv false .i64 (p.scalar (.var 0)))).exec inp t2).ok = t2.ok from rfl, e2, e1]; rfl, ?_, ?_, ?_⟩
  · rw [ex, hj, hk, List.length_append]; cases p.bit v <;> simp <;> omega
  · intro i hi
    rw [hk] at hi ⊢
    rw [hbuf, rb]
    by_cases h : i < K.length
    · rw [getD_append_lt h, ← I2 i h, ite_eq_right (by omega)]
    · rw [List.length_append] at hi
      rw [getD_append_ge (by omega)]
      cases hb : p.bit v
      · rw [hb] at hi; simp at hi; omega
      · rw [hb] at hi; simp at hi
        rw [ite_eq_left (by omega), show i - K.length = 0 by omega]; rfl
  · rw [hbuf, rb, ite_eq_right (by omega), I3]

theorem Inv.setVar {p : Pred} {b : ByteArray} {n t : Nat} {s : St} (I : Inv p b n t s) (a : BitVec 64) :
    Inv p b n t (s.setVar (.i64, 2) a) :=
  ⟨(congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans I.j, I.slot, I.cap⟩

theorem setVar_bufs {inp : Nat → ByteArray} (s : St) (i : Nat) (e : Exp .i64) :
    ((Stmt.set .i64 i e).exec inp s).bufs = s.bufs ∧ ((Stmt.set .i64 i e).exec inp s).ok = s.ok := ⟨rfl, rfl⟩

theorem evDiv {env : Env} {a : Exp .i64} {x : Nat} (ha : EvN env a x) (d : Nat) (hd : d < 2 ^ 64) :
    EvN env (.bin .udiv a (c d)) (x / d) := by
  show (a.eval env / BitVec.ofNat 64 d).toNat = _
  unfold EvN at ha
  rw [BitVec.toNat_udiv, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

/-- **The whole program**, from any content of the buffer. -/
theorem body_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n z : Nat} (h0 : rg s 0 = z) (hz : z = (inp 0).size)
    (hn : n = z / 4) (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : z < 2 ^ 60) (ok : s.ok = true) :
    ((compactBody p).exec inp s).ok = true ∧
      rd .i64 (((compactBody p).exec inp s).bufs.get 0) 0 = BitVec.ofNat 64 (kept p (inp 0) n).length ∧
      rd .i64 (((compactBody p).exec inp s).bufs.get 0) 1 = BitVec.ofNat 64 n ∧
      ∀ i, i < (kept p (inp 0) n).length →
        rd .i64 (((compactBody p).exec inp s).bufs.get 0) (2 + i) = box32 ((kept p (inp 0) n).getD i 0) := by
  have d64 := Nat.div_mul_le_self z 64
  have d4 := Nat.div_mul_le_self z 4
  -- the four steps before the loops
  obtain ⟨a1, a1'⟩ := set_ok (inp := inp) (s := s) (i := 1) (x := z / 64 * 64)
    (e := .bin .mul (.bin .udiv (q 0) (c 64)) (c 64)) (EvN.mul (evDiv (show EvN s.vars (q 0) z from h0) 64 (by decide)) (EvN.lit 64 (by decide)) (by omega))
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (Stmt.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 64)) (c 64))).exec inp s := ⟨_, rfl⟩
  have x1 : s1.bufs = s.bufs ∧ s1.ok = s.ok := by rw [e1]; exact setVar_bufs _ _ _
  rw [← e1] at a1 a1'
  have h1 := (a1' 0 (by decide)).trans h0
  obtain ⟨a2, a2'⟩ := set_ok (inp := inp) (s := s1) (i := 5) (x := z / 4 * 4)
    (e := .bin .mul (.bin .udiv (q 0) (c 4)) (c 4)) (EvN.mul (evDiv (show EvN s1.vars (q 0) z from h1) 4 (by decide)) (EvN.lit 4 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 4)) (c 4))).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact setVar_bufs _ _ _
  rw [← e2] at a2 a2'
  have h2 := (a2' 0 (by decide)).trans h1
  have v3 : EvN s2.vars (.bin .udiv (q 0) (c 4)) n := by rw [hn]; exact evDiv (show EvN s2.vars (q 0) z from h2) 4 (by decide)
  have b2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, x1.1, hb]
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by omega
  have r3 : (Stmt.store .i64 0 (c 8) (.bin .udiv (q 0) (c 4))).exec inp s2 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := by
    rw [show BitVec.ofNat 64 n = Exp.eval s2.vars (.bin .udiv (q 0) (c 4)) from
      (congrArg (BitVec.ofNat 64) v3).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 1) (EvN.lit 8 (by decide)) z3
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := ⟨_, rfl⟩
  have w3 : s3.vars = s2.vars ∧ s3.ok = s2.ok := by rw [e3]; exact ⟨rfl, rfl⟩
  have b3 : (s3.bufs.get 0).size = 16 + 8 * n := by rw [e3, put_size _ _ z3, b2]
  have c3 : rd .i64 (s3.bufs.get 0) 1 = BitVec.ofNat 64 n := by
    rw [e3, put_rd (by decide) _ _ z3, ite_eq_left rfl]
  obtain ⟨a4, a4'⟩ := set_ok (inp := inp) (s := s3) (i := 3) (x := 16) (e := c 16) (EvN.lit 16 (by decide))
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = (Stmt.set .i64 3 (c 16)).exec inp s3 := ⟨_, rfl⟩
  have x4 : s4.bufs = s3.bufs ∧ s4.ok = s3.ok := by rw [e4]; exact setVar_bufs _ _ _
  rw [← e4] at a4 a4'
  have g1 : rg s4 1 = z / 64 * 64 := by
    rw [a4' 1 (by decide)]; unfold rg; rw [w3.1]; exact (a2' 1 (by decide)).trans a1
  have g5 : rg s4 5 = z / 4 * 4 := by
    rw [a4' 5 (by decide)]; unfold rg; rw [w3.1]; exact a2
  have b4 : (s4.bufs.get 0).size = 16 + 8 * n := by rw [x4.1, b3]
  have ok4 : s4.ok = true := by rw [x4.2, w3.2, x2.2, x1.2, ok]
  have I4 : Inv p (inp 0) n (0 * 16) s4 := ⟨a4, fun i hi => absurd hi (by simp [kept]), by rw [x4.1, c3]⟩
  -- the blocks of 16 numbers
  obtain ⟨o5, I5⟩ := for_rule (inp := inp) (x := 2) (lo := c 0) (hi := q 1) (step := c 64) (body := sixteen p) (s := s4)
    (fun k t => Inv p (inp 0) n (k * 16) t) (EvN.lit 0 (by decide)) (show EvN s4.vars (q 1) _ from g1)
    (EvN.lit 64 (by decide)) (by decide) (by omega) ok4 (fun k t a I => I.setVar a) I4
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := sixteen_exec (inp := inp) p I (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans b4) (by omega)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2⟩)
  have g5' : rg ((Stmt.for_ 2 (c 0) (q 1) (c 64) (sixteen p)).exec inp s4) 5 = z / 4 * 4 := by
    rw [← g5]; exact congrArg BitVec.toNat (exec_vars inp _ (by
      simp [sixteen, next, pack16, count16, block, Stmt.assigned]) s4)
  have g1' : rg ((Stmt.for_ 2 (c 0) (q 1) (c 64) (sixteen p)).exec inp s4) 1 = z / 64 * 64 := by
    rw [← g1]; exact congrArg BitVec.toNat (exec_vars inp _ (by
      simp [sixteen, next, pack16, count16, block, Stmt.assigned]) s4)
  have b5 := (exec_size inp (Stmt.for_ 2 (c 0) (q 1) (c 64) (sixteen p)) s4 0).trans b4
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = (Stmt.for_ 2 (c 0) (q 1) (c 64) (sixteen p)).exec inp s4 := ⟨_, rfl⟩
  rw [← e5] at o5 I5 g5' g1' b5
  rw [trip_mul (by decide)] at I5
  -- the rest
  obtain ⟨o6, I6⟩ := for_rule (inp := inp) (x := 2) (lo := q 1) (hi := q 5) (step := c 4) (body := one p) (s := s5)
    (fun k t => Inv p (inp 0) n (z / 64 * 16 + k) t) (show EvN s5.vars (q 1) _ from g1') (show EvN s5.vars (q 5) _ from g5')
    (EvN.lit 4 (by decide)) (by decide) (by omega) o5 (fun k t a I => I.setVar a) I5
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := one_exec (inp := inp) p I (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans b5) (by omega)
      exact ⟨y1.trans ot, y2⟩)
  have b6 := (exec_size inp (Stmt.for_ 2 (q 1) (q 5) (c 4) (one p)) s5 0).trans b5
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.for_ 2 (q 1) (q 5) (c 4) (one p)).exec inp s5 := ⟨_, rfl⟩
  rw [← e6] at o6 I6 b6
  have et : z / 64 * 16 + trip (z / 64 * 64) (z / 4 * 4) 4 = n := by
    unfold trip; rw [ite_eq_right (by decide)]; omega
  rw [et] at I6
  -- the size
  have hm := kept_le p (inp 0) n
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) n := ⟨_, rfl⟩
  have I1 := I6.j; have I2 := I6.slot; have I3 := I6.cap
  rw [← eK] at hm I1 I2 ⊢
  have v7 : EvN s6.vars (.bin .udiv (q 3 - c 16) (c 8)) K.length :=
    (evDiv (EvN.sub (show EvN s6.vars (q 3) _ from I1) (EvN.lit 16 (by decide)) (by omega)) 8 (by decide)).to (by omega)
  have z7 : 0 * 8 + 8 ≤ (s6.bufs.get 0).size := by omega
  have r7 : (Stmt.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8))).exec inp s6 =
      s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [show BitVec.ofNat 64 K.length = Exp.eval s6.vars (.bin .udiv (q 3 - c 16) (c 8)) from
      (congrArg (BitVec.ofNat 64) v7).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 0) (EvN.lit 0 (by decide)) z7
  have ex : (compactBody p).exec inp s = s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2, e1]; rfl
  have rb : ∀ i, rd .i64 (((compactBody p).exec inp s).bufs.get 0) i =
      if i = 0 then BitVec.ofNat 64 K.length else rd .i64 (s6.bufs.get 0) i := by
    intro i; rw [ex, put_rd (by decide) _ _ z7]
  refine ⟨by rw [ex]; exact o6, (rb 0).trans (ite_eq_left rfl), (rb 1).trans ((ite_eq_right (by decide)).trans I3), fun i hi => ?_⟩
  rw [rb, ite_eq_right (by omega)]; exact I2 i hi

#print axioms body_exec
end
end LeanNative.Loop.Compact
