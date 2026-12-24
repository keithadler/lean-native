import LeanNative.Roadmap.Loop.WalshParGroups
import LeanNative.Roadmap.Loop.WrapPipe

/-! # The Walsh transform on several threads: the rounds of the two loops, and the obligation of the stage -/

namespace LeanNative.Loop.WalshP
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open _root_.Walsh (row val)
open LeanNative.Loop.Walsh (slots size_slots rd_slots)

/-! ## The first loop -/

/-- Word `x` of the first result, for the input words `f`. -/
def FA (ρ : Nat) (f : Nat → UInt32) (x : Nat) : W32 :=
  (row (2 ^ ρ) (x / 16 % 2 ^ ρ) fun j => f (16 * (x / 16 / 2 ^ ρ + j * 256) + x % 16)).toBitVec

theorem passA_round {inp : Nat → ByteArray} {s : St} {ρ N k : Nat} {f : Nat → UInt32}
    (I : E3.In inp 0 (N * 65536) fun i => (f i).toBitVec) (hρ : ρ ≤ 12) (hN : 2 ^ ρ = 16 * N) (hk : k < N)
    (ok : s.ok = true) (z : (s.bufs.get 0).size = N * 65536 * 4) (r0 : rg s 0 = N * 524288) (r3 : rg s 3 = k) :
    (passAS.exec inp s).ok = true ∧ Wrote (FA ρ f) (k * 65536) 65536 s (passAS.exec inp s) := by
  have h12 : 2 ^ ρ ≤ 4096 := Nat.pow_le_pow_right (n := 2) (by omega) hρ
  have S : Sl 3 262144 k 65536 (N * 65536 * 4) := ⟨rfl, by omega, by omega, Or.inl rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ ρ * Q = 4096 := ⟨2 ^ (12 - ρ), by rw [← Nat.pow_add, Nat.add_sub_cancel' hρ]⟩
  have hNQ : N * Q = 256 := by rw [hN, Nat.mul_assoc] at hQ; omega
  have R0 : E3.Regs s [0, 3] [N * 524288, k] := by simp only [E3.Regs, List.map, r0, r3]
  have R1 := R0.set (inp := inp) (i := 14) (e := q 0 >>> c 15) ((EvN.lshr (a := q 0) (k := 15) r0 (by omega)).to
    (show _ = 2 ^ ρ by omega)) (by decide)
  unfold passAS
  rw [exec_append]
  rw [exec_block_cons, exec_block_cons, exec_block_cons, exec_block_cons]
  have o1 : ((Stmt.set .i64 14 (q 0 >>> c 15)).exec inp s).ok = true := ok
  have f1 : ((Stmt.set .i64 14 (q 0 >>> c 15)).exec inp s).bufs = s.bufs := rfl
  generalize (Stmt.set .i64 14 (q 0 >>> c 15)).exec inp s = s1 at R1 o1 f1 ⊢
  have R1' := R1
  simp only [E3.Regs, List.map, List.cons.injEq, and_true] at R1'
  have R2 := R1.set (inp := inp) (i := 15) (e := .bin .udiv (c 4096) (q 14)) (x := Q)
    ((udiv_ok (a := c 4096) (b := q 14) (.lit 4096 (by omega)) R1'.1).to
      (Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos ρ) hQ.symm)) (by decide)
  have o2 : ((Stmt.set .i64 15 (.bin .udiv (c 4096) (q 14))).exec inp s1).ok = true := o1
  have f2 : ((Stmt.set .i64 15 (.bin .udiv (c 4096) (q 14))).exec inp s1).bufs = s.bufs := f1
  generalize (Stmt.set .i64 15 (.bin .udiv (c 4096) (q 14))).exec inp s1 = s2 at R2 o2 f2 ⊢
  have R3 := R2.set (inp := inp) (i := 16) (e := c 256) (.lit 256 (by omega)) (by decide)
  have o3 : ((Stmt.set .i64 16 (c 256)).exec inp s2).ok = true := o2
  have f3 : ((Stmt.set .i64 16 (c 256)).exec inp s2).bufs = s.bufs := f2
  generalize (Stmt.set .i64 16 (c 256)).exec inp s2 = s3 at R3 o3 f3 ⊢
  have R3' := R3
  simp only [E3.Regs, List.map, List.cons.injEq, and_true] at R3'
  have kQ : k * Q + Q ≤ 256 := by rw [← hNQ]; exact word_le hk
  have R4 := R3.set (inp := inp) (i := 17) (e := q 3 * q 15) (x := k * Q)
    (EvN.mul (a := q 3) (b := q 15) R3'.2.2.2.2 R3'.2.1 (by omega)) (by decide)
  have o4 : ((Stmt.set .i64 17 (q 3 * q 15)).exec inp s3).ok = true := o3
  have f4 : ((Stmt.set .i64 17 (q 3 * q 15)).exec inp s3).bufs = s.bufs := f3
  generalize (Stmt.set .i64 17 (q 3 * q 15)).exec inp s3 = s4 at R4 o4 f4 ⊢
  simp only [E3.Regs, List.map, List.cons.injEq, and_true] at R4
  obtain ⟨g17, g16, g15, g14, _, g3⟩ := R4
  have C : Cx 3 k (N * 65536 * 4) s4 := ⟨o4, g3, by rw [f4]; exact z⟩
  rw [← exec_append]
  show ((block (gather (slots16 0 (src * c 128) 50 ++ [stv 3 262144 dst (unbox16 50)]) :: groups 3 262144)).exec inp s4).ok = true ∧
    Wrote (FA ρ f) (k * 65536) 65536 s ((block (gather (slots16 0 (src * c 128) 50 ++ [stv 3 262144 dst (unbox16 50)]) :: groups 3 262144)).exec inp s4)
  obtain ⟨w1, w2, w3⟩ := phase_ok (inp := inp) S C hρ (fun i j l => (f (16 * (k * Q + i + j * 256) + l)).toBitVec) g14 g15 hQ
    (body := slots16 0 (src * c 128) 50 ++ [stv 3 262144 dst (unbox16 50)])
    (fun n => by simp [slots16, block, Stmt.assigned, stv]) (fun u i j hu h18 h19 hi hj Cu => by
      have u17 := (hu 17 (by decide) (by decide)).trans g17
      have u16 := (hu 16 (by decide) (by decide)).trans g16
      have u14 := (hu 14 (by decide) (by decide)).trans g14
      have pl : 2 ^ ρ * i + j < 4096 := by
        have := Nat.mul_le_mul_left (2 ^ ρ) (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ, hQ] at this; omega
      have es : ∀ v : St, (∀ n, rg v n = rg u n) → EvN v.vars (src * c 128) (16 * (k * Q + i + j * 256) * 8) := fun v hv =>
        ((((EvN.add (a := q 17) (b := q 19) ((hv 17).trans u17) ((hv 19).trans h19) (by omega)).add
          (EvN.mul (a := q 18) (b := q 16) ((hv 18).trans h18) ((hv 16).trans u16) (by omega)) (by omega)).mul
          (.lit 128 (by omega)) (by omega))).to (by omega)
      have ed : ∀ v : St, (∀ n, rg v n = rg u n) → EvN v.vars dst (2 ^ ρ * i + j) := fun v hv =>
        (EvN.mul (a := q 14) (b := q 19) ((hv 14).trans u14) ((hv 19).trans h19) (by omega)).add (b := q 18)
          ((hv 18).trans h18) (by omega)
      have hw : 16 * (k * Q + i + j * 256) + 16 ≤ N * 65536 := by omega
      obtain ⟨m1, m2⟩ := slots16_ok (s := u) (t := 50) I (es u fun _ => rfl)
        (fun v hv => ((es v hv.rg).add (.lit 64 (by omega)) (by omega)).to (by omega)) hw
      refine ⟨_, ?_, m1.ok.trans Cu.ok, m1.bufs⟩
      rw [exec_append, exec_block_cons]
      exact stv_ok (inp := inp) S ⟨m1.ok.trans Cu.ok, (m1.rg 3).trans Cu.k, by rw [m1.bufs]; exact Cu.z⟩
        (ed _ m1.rg) pl m2)
  refine ⟨w1.ok, fun y => ?_⟩
  by_cases hy : k * 65536 ≤ y ∧ y < k * 65536 + 65536
  · rw [ite_eq_left hy]
    obtain ⟨p, l, hp, hl, rfl⟩ : ∃ p l, p < 4096 ∧ l < 16 ∧ y = k * 65536 + 16 * p + l :=
      ⟨(y - k * 65536) / 16, y % 16, by omega, by omega, by omega⟩
    have pj := Nat.mod_lt p (Nat.two_pow_pos ρ)
    have pi : p / 2 ^ ρ < Q := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ρ)).2 (by rw [Nat.mul_comm, hQ]; exact hp)
    have h := w3 l hl (p / 2 ^ ρ) (p % 2 ^ ρ) pi pj
    rw [Nat.div_add_mod] at h
    refine (congrArg UInt32.toBitVec h).trans ?_
    have e1 : (k * 65536 + 16 * p + l) / 16 = 2 ^ ρ * (k * Q) + p := by
      have : 2 ^ ρ * (k * Q) = k * 4096 := by rw [Nat.mul_left_comm, hQ]
      omega
    have e2 : (k * 65536 + 16 * p + l) % 16 = l := by omega
    unfold FA
    rw [e1, e2, Nat.mul_add_mod, Nat.mul_add_div (Nat.two_pow_pos ρ)]
  · rw [ite_eq_right hy, w2 y (by omega), f4]

/-! ## The lanes, and the slots -/

/-- Lanes as the machine has them. -/
def bv (X : Nat → UInt32) (l : Nat) : W32 := (X l).toBitVec

theorem laneStep_ok {inp : Nat → ByteArray} {s : St} {X : Nat → UInt32} (d : Nat)
    (h1 : ∀ i, i < 16 → maskAt ((List.range 16).map (· ^^^ d)) 16 i = i ^^^ d ∧ i ^^^ d < 16)
    (h2 : ∀ i, i < 16 → maskAt ((List.range 16).map fun i => if i &&& d = 0 then i else 16 + i) 16 i = if i &&& d = 0 then i else 16 + i)
    (h : (w 0).eval s.vars = L16 (bv X)) :
    Same s ((block (laneStep d)).exec inp s) ∧
      (w 0).eval ((block (laneStep d)).exec inp s).vars = L16 (bv (laneF d X)) := by
  let Y : Nat → W32 := fun l => bv X (l ^^^ d)
  have a : (VExp.shuffle (n := 16) ((List.range 16).map (· ^^^ d)) (w 0) (w 0)).eval s.vars = L16 Y :=
    (eval_shuffle h h).trans (L16_congr fun l hl => by rw [(h1 l hl).1]; exact ite_eq_left (h1 l hl).2)
  let s1 := s.setVar (.vec 16 .i32, 1) (L16 Y)
  have x0 : (w 0).eval s1.vars = L16 (bv X) := (vget s _ (by decide)).trans h
  have x1 : (w 1).eval s1.vars = L16 Y := setVar_same _ _ _
  have b : (VExp.shuffle (n := 16) ((List.range 16).map fun i => if i &&& d = 0 then i else 16 + i) (addv 0 1) (subv 1 0)).eval s1.vars =
      L16 (bv (laneF d X)) :=
    (eval_shuffle (add_ev x0 x1) (sub_ev x1 x0)).trans (L16_congr fun l hl => by
      rw [h2 l hl]
      by_cases e : l &&& d = 0
      · rw [ite_eq_left e, ite_eq_left hl]; exact (congrArg UInt32.toBitVec (show laneF d X l = _ from ite_eq_left e)).symm
      · rw [ite_eq_right e, ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact (congrArg UInt32.toBitVec (show laneF d X l = _ from ite_eq_right e)).symm)
  rw [laneStep, exec_block_cons, vset_ev a, exec_block_cons, show (Stmt.vset 16 .i32 0 _).exec inp s1 = _ from vset_ev b]
  exact ⟨(Same.vec _ _ _).trans (Same.vec _ _ _), setVar_same _ _ _⟩

theorem laneSteps_ok {inp : Nat → ByteArray} {s : St} {X : Nat → UInt32}
    (h : (w 0).eval s.vars = L16 (bv X)) :
    Same s ((block ([1, 2, 4, 8].flatMap laneStep)).exec inp s) ∧
      (w 0).eval ((block ([1, 2, 4, 8].flatMap laneStep)).exec inp s).vars = L16 (bv fun l => row 16 l X) := by
  obtain ⟨a1, a2⟩ := laneStep_ok (inp := inp) 1 (by decide) (by decide) h
  obtain ⟨b1, b2⟩ := laneStep_ok (inp := inp) 2 (by decide) (by decide) a2
  obtain ⟨c1, c2⟩ := laneStep_ok (inp := inp) 4 (by decide) (by decide) b2
  obtain ⟨d1, d2⟩ := laneStep_ok (inp := inp) 8 (by decide) (by decide) c2
  have e : (block ([1, 2, 4, 8].flatMap laneStep)).exec inp s = (block (laneStep 8)).exec inp ((block (laneStep 4)).exec inp
    ((block (laneStep 2)).exec inp ((block (laneStep 1)).exec inp s))) := rfl
  rw [e]
  exact ⟨((a1.trans b1).trans c1).trans d1, d2.trans (L16_congr fun l hl => congrArg _ (lanes_ok X hl))⟩

theorem ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] {x y : α} (h : p ↔ q) :
    (if p then x else y) = if q then x else y := by
  by_cases e : p
  · rw [ite_eq_left e, ite_eq_left (h.1 e)]
  · rw [ite_eq_right e, ite_eq_right fun e' => e (h.2 e')]

theorem ite_three {α : Type} {p p' q r : Prop} [Decidable p] [Decidable p'] [Decidable q] [Decidable r] {x x' z y : α}
    (h1 : p → x = z) (h2 : p' → x' = z) (h : p ∨ p' ∨ q ↔ r) :
    (if p then x else if p' then x' else if q then z else y) = if r then z else y := by
  by_cases e : p
  · rw [ite_eq_left e, ite_eq_left (h.1 (.inl e)), h1 e]
  · rw [ite_eq_right e]
    by_cases e' : p'
    · rw [ite_eq_left e', ite_eq_left (h.1 (.inr (.inl e'))), h2 e']
    · rw [ite_eq_right e']
      exact ite_iff ⟨fun a => h.1 (.inr (.inr a)), fun a => (h.2 a).resolve_left e |>.resolve_left e'⟩

theorem two_stores {inp : Nat → ByteArray} {u : St} {o : Nat} {e1 e2 : Q} {v : Nat → W32} (h1 : EvN u.vars e1 (o * 4))
    (h2 : EvN u.vars e2 ((o + 16) * 4)) (hw : (w 0).eval u.vars = L16 v) (z : (o + 32) * 4 ≤ (u.bufs.get 0).size) :
    ((block [.vstore 16 .i32 0 e1 (box8 0 0), .vstore 16 .i32 0 e2 (box8 0 8)]).exec inp u).ok = u.ok ∧
      ∀ y, rd .i32 (((block [.vstore 16 .i32 0 e1 (box8 0 0), .vstore 16 .i32 0 e2 (box8 0 8)]).exec inp u).bufs.get 0) y =
        if o + 16 ≤ y ∧ y < o + 16 + 16 then half v (2 * 8 + (y - (o + 16))) else
        if o ≤ y ∧ y < o + 16 then half v (2 * 0 + (y - o)) else rd .i32 (u.bufs.get 0) y := by
  have z1 : (o + 16) * 4 ≤ (u.bufs.get 0).size := by omega
  rw [exec_block_cons, exec_vstore (inp := inp) h1 (box8_ok (Or.inl rfl) hw) z1]
  generalize hu : putV u 0 o (fun l => half v (2 * 0 + l)) = u'
  have k1 : u'.vars = u.vars := by rw [← hu]; rfl
  have k2 : u'.ok = u.ok := by rw [← hu]; rfl
  have z2 : (o + 16 + 16) * 4 ≤ (u'.bufs.get 0).size := by rw [← hu, size_putV z1]; omega
  rw [exec_block_cons, exec_vstore (inp := inp) (k1 ▸ h2) (box8_ok (Or.inr rfl) (k1 ▸ hw)) z2]
  refine ⟨k2, fun y => ?_⟩
  refine (rd_putV z2 y).trans ?_
  rw [← hu, rd_putV z1]

/-- After `i` rounds: the last `32 * i` words are done, the others are as before. -/
def Fin1 (b : Nat) (F : Nat → W32) (s : St) (i : Nat) (t : St) : Prop :=
  ∀ y, rd .i32 (t.bufs.get 0) y = if b + 131072 ≤ y + 32 * i ∧ y < b + 131072 then F y else rd .i32 (s.bufs.get 0) y

/-- The vectors `4095, …, 0` become slots, each in the place of two vectors. -/
theorem finish_ok {inp : Nat → ByteArray} {s : St} {K Z : Nat} {R : Nat → UInt32} (C : Cx 4 K Z s)
    (S : Sl 4 524288 K 131072 Z) (hz : K * 524288 + 524288 ≤ Z)
    (hR : ∀ p l, p < 4096 → l < 16 → row 16 l (fun l' => ln (K * 131072) s l' p) = R (K * 65536 + 16 * p + l)) :
    ((finish 4 524288).exec inp s).ok = true ∧
      Wrote (half fun i => (R i).toBitVec) (K * 131072) 131072 s ((finish 4 524288).exec inp s) := by
  have hz' := S.h
  have key := for_rule (inp := inp) (x := 19) (lo := c 0) (hi := c 4096) (step := c 1)
    (body := block ([ldv 4 524288 0 (c 4095 - q 19)] ++ ([1, 2, 4, 8].flatMap laneStep ++
      [.vstore 16 .i32 0 (q 4 * c 524288 + ((c 4095 - q 19) &&& c 4095) * c 128) (box8 0 0),
       .vstore 16 .i32 0 (q 4 * c 524288 + (((c 4095 - q 19) &&& c 4095) * c 128 + c 64)) (box8 0 8)]))) (s := s)
    (fun i t => Fin1 (K * 131072) (half fun i => (R i).toBitVec) s i t)
    (.lit 0 (by omega)) (.lit 4096 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) C.ok (fun _ _ _ h => h)
    (fun y => by rw [ite_eq_right (by omega)]) ?_
  · rw [trip_one] at key
    refine ⟨key.1, fun y => (key.2 y).trans ?_⟩
    exact ite_iff (by omega)
  · intro i t hi T ht A h19
    rw [Nat.zero_add, Nat.mul_one] at hi h19
    have Ct : Cx 4 K Z t := C.around A ht (by decide)
      (by simp [block, Stmt.assigned, ldv, laneStep])
    obtain ⟨p, hp⟩ : ∃ p, p = 4095 - i := ⟨_, rfl⟩
    have ei : ∀ v : St, (∀ n, rg v n = rg t n) → EvN v.vars (c 4095 - q 19) p := fun v hv =>
      (EvN.sub (a := c 4095) (b := q 19) (.lit 4095 (by omega)) ((hv 19).trans h19) (by omega)).to hp.symm
    have eo : ∀ v : St, (∀ n, rg v n = rg t n) →
        EvN v.vars (q 4 * c 524288 + ((c 4095 - q 19) &&& c 4095) * c 128) ((K * 131072 + 32 * p) * 4) ∧
        EvN v.vars (q 4 * c 524288 + (((c 4095 - q 19) &&& c 4095) * c 128 + c 64)) ((K * 131072 + 32 * p + 16) * 4) := fun v hv => by
      have a := EvN.mul (a := q 4) ((hv 4).trans Ct.k) (.lit 524288 (by omega)) (by omega)
      have b := ((and_ok (ei v hv)).to (Nat.mod_eq_of_lt (by omega : p < 4096))).mul (.lit 128 (by omega)) (by omega)
      exact ⟨(a.add b (by omega)).to (by omega), (a.add (b.add (.lit 64 (by omega)) (by omega)) (by omega)).to (by omega)⟩
    have hl0 : ∀ l, l < 16 → ln (K * 131072) t l p = ln (K * 131072) s l p := fun l hl =>
      congrArg UInt32.ofBitVec ((T _).trans (ite_eq_right (by omega)))
    rw [exec_append, exec_block_cons, show (ldv 4 524288 0 (c 4095 - q 19)).exec inp t =
      t.setVar (.vec 16 .i32, 0) (L16 (bv fun l => ln (K * 131072) t l p)) from ldv_ok S Ct (ei t fun _ => rfl) (by omega), exec_append]
    obtain ⟨u1, u2⟩ := laneSteps_ok (inp := inp) (X := fun l => ln (K * 131072) t l p)
      (s := t.setVar (.vec 16 .i32, 0) (L16 (bv fun l => ln (K * 131072) t l p))) (setVar_same _ _ _)
    have u1 := (Same.vec _ _ _).trans u1
    rw [show ∀ z : St, (block []).exec inp z = z from fun _ => rfl]
    generalize (block ([1, 2, 4, 8].flatMap laneStep)).exec inp (t.setVar (.vec 16 .i32, 0) (L16 (bv fun l => ln (K * 131072) t l p))) = u at u1 u2 ⊢
    let v := fun l => (R (K * 65536 + 16 * p + l)).toBitVec
    have u2 : (w 0).eval u.vars = L16 v := u2.trans (L16_congr fun l hl => congrArg _
      ((row_congr fun j hj => hl0 j hj).trans (hR p l (by omega) hl)))
    have ev := eo u u1.rg
    obtain ⟨o, ho⟩ : ∃ o, o = K * 131072 + 32 * p := ⟨_, rfl⟩
    obtain ⟨t1, t2⟩ := two_stores (inp := inp) (o := o) (ev.1.to (by omega)) (ev.2.to (by omega)) u2 (by rw [u1.bufs, Ct.z]; omega)
    rw [t1]
    refine ⟨u1.ok.trans ht, ?_⟩
    unfold Fin1
    intro y
    rw [t2 y, u1.bufs, T y]
    have hv : ∀ l, half v l = half (fun i => (R i).toBitVec) (K * 131072 + 32 * p + l) := fun l =>
      (half_shift (fun i => (R i).toBitVec) (K * 65536 + 16 * p) l).trans (congrArg _ (by omega))
    refine ite_three (fun a => ?_) (fun a => ?_) (by omega)
    · rw [hv]; exact congrArg _ (by omega)
    · rw [hv]; exact congrArg _ (by omega)

/-! ## The second loop -/

theorem passB_round {inp : Nat → ByteArray} {s : St} {ρ N k : Nat} {f : Nat → UInt32}
    (I : Words inp 1 (N * 65536) (FA ρ f)) (hρ : ρ ≤ 12) (hN : 2 ^ ρ = 16 * N) (hk : k < N)
    (ok : s.ok = true) (z : (s.bufs.get 0).size = N * 131072 * 4) (r0 : rg s 0 = N * 524288) (r4 : rg s 4 = k) :
    (passBS.exec inp s).ok = true ∧
      Wrote (half fun i => (row (2 ^ (ρ + 12)) i f).toBitVec) (k * 131072) 131072 s (passBS.exec inp s) := by
  have h12 : 2 ^ ρ ≤ 4096 := Nat.pow_le_pow_right (n := 2) (by omega) hρ
  have S : Sl 4 524288 k 131072 (N * 131072 * 4) := ⟨rfl, by omega, by omega, Or.inr rfl⟩
  have R0 : E3.Regs s [0, 4] [N * 524288, k] := by simp only [E3.Regs, List.map, r0, r4]
  have R1 := R0.set (inp := inp) (i := 14) (e := c 256) (.lit 256 (by omega)) (by decide)
  have R2 := R1.set (inp := inp) (i := 15) (e := c 16) (.lit 16 (by omega)) (by decide)
  have R2' := R2
  simp only [E3.Regs, List.map, List.cons.injEq, and_true] at R2'
  have R3 := R2.set (inp := inp) (i := 16) (e := q 0 >>> c 15) ((EvN.lshr (a := q 0) (k := 15) R2'.2.2.1 (by omega)).to
    (show _ = 2 ^ ρ by omega)) (by decide)
  have R3' := R3
  simp only [E3.Regs, List.map, List.cons.injEq, and_true] at R3'
  have R4 := R3.set (inp := inp) (i := 17) (e := q 4 * q 15) (x := k * 16)
    (EvN.mul (a := q 4) (b := q 15) R3'.2.2.2.2 R3'.2.1 (by omega)) (by decide)
  let bd : List Stmt := [.vload 16 .i32 50 (.inp 1) (src * c 64), stv 4 524288 dst (w 50)]
  have e : passBS.exec inp s = (finish 4 524288).exec inp ((block (gather bd :: groups 4 524288)).exec inp
      ((Stmt.set .i64 17 (q 4 * q 15)).exec inp ((Stmt.set .i64 16 (q 0 >>> c 15)).exec inp
        ((Stmt.set .i64 15 (c 16)).exec inp ((Stmt.set .i64 14 (c 256)).exec inp s))))) := by
    show (block ([.set .i64 14 (c 256), .set .i64 15 (c 16), .set .i64 16 (q 0 >>> c 15), .set .i64 17 (q 4 * q 15)] ++
      ((gather bd :: groups 4 524288) ++ [finish 4 524288]))).exec inp s = _
    rw [exec_append, exec_append]; rfl
  rw [e]
  have o4 : ((Stmt.set .i64 17 (q 4 * q 15)).exec inp ((Stmt.set .i64 16 (q 0 >>> c 15)).exec inp
        ((Stmt.set .i64 15 (c 16)).exec inp ((Stmt.set .i64 14 (c 256)).exec inp s)))).ok = true := ok
  have f4 : ((Stmt.set .i64 17 (q 4 * q 15)).exec inp ((Stmt.set .i64 16 (q 0 >>> c 15)).exec inp
        ((Stmt.set .i64 15 (c 16)).exec inp ((Stmt.set .i64 14 (c 256)).exec inp s)))).bufs = s.bufs := rfl
  generalize (Stmt.set .i64 17 (q 4 * q 15)).exec inp ((Stmt.set .i64 16 (q 0 >>> c 15)).exec inp
        ((Stmt.set .i64 15 (c 16)).exec inp ((Stmt.set .i64 14 (c 256)).exec inp s))) = s4 at R4 o4 f4 ⊢
  simp only [E3.Regs, List.map, List.cons.injEq, and_true] at R4
  obtain ⟨g17, g16, g15, g14, _, g4⟩ := R4
  have C : Cx 4 k (N * 131072 * 4) s4 := ⟨o4, g4, by rw [f4]; exact z⟩
  obtain ⟨w1, w2, w3⟩ := phase_ok (inp := inp) (ρ := 8) (Q := 16) S C (by omega)
    (fun i j l => rd .i32 (inp 1) (16 * (k * 16 + i + j * 2 ^ ρ) + l)) g14 g15 (by decide)
    (body := bd) (fun n => by simp [bd, block, Stmt.assigned, stv]) (fun u i j hu h18 h19 hi hj Cu => by
      have hj : j < 256 := hj
      have u17 := (hu 17 (by decide) (by decide)).trans g17
      have u16 := (hu 16 (by decide) (by decide)).trans g16
      have u14 := (hu 14 (by decide) (by decide)).trans g14
      have ej : j * 2 ^ ρ = 16 * (j * N) := by rw [hN, Nat.mul_left_comm]
      have jN : j * N + N ≤ 256 * N := word_le hj
      have es : EvN u.vars (src * c 64) (16 * (k * 16 + i + j * 2 ^ ρ) * 4) :=
        ((((EvN.add (a := q 17) (b := q 19) u17 h19 (by omega)).add
          (EvN.mul (a := q 18) (b := q 16) h18 u16 (by omega)) (by omega)).mul
          (.lit 64 (by omega)) (by omega))).to (by omega)
      have e1 := exec_vload (inp := inp) (s := u) (x := 50) (src := .inp 1) es
        (by show _ ≤ (inp 1).size; rw [I.size]; omega)
      refine ⟨u.setVar (.vec 16 .i32, 50) (L16 fun l => rd .i32 (Src.get inp u (.inp 1)) (16 * (k * 16 + i + j * 2 ^ ρ) + l)), ?_, Cu.ok, rfl⟩
      rw [exec_block_cons, e1, exec_block_cons]
      refine stv_ok (inp := inp) S (Cu.vec _ _) (e := w 50) ?_ (p := 2 ^ 8 * i + j) (by omega) (setVar_same _ _ _)
      have h := (Same.vec u 50 (L16 fun l => rd .i32 (Src.get inp u (.inp 1)) (16 * (k * 16 + i + j * 2 ^ ρ) + l))).rg
      exact ((EvN.mul (a := q 14) (b := q 19) ((h 14).trans u14) ((h 19).trans h19) (by omega)).add (b := q 18)
          ((h 18).trans h18) (by omega)))
  have f := finish_ok (inp := inp) (R := fun i => row (2 ^ (ρ + 12)) i f) w1 S (by omega) (fun p l hp hl => by
    have hu : k * 16 + p / 256 < 2 ^ ρ := by omega
    have e2 : ∀ l', l' < 16 → ln (k * 131072) ((block (gather bd :: groups 4 524288)).exec inp s4) l' p =
        row (2 ^ (8 + ρ)) (k * 4096 + p) fun v => f (2 ^ 4 * v + l') := fun l' hl' => by
      have h := w3 l' hl' (p / 256) (p % 256) (by omega) (Nat.mod_lt _ (by decide))
      rw [show 2 ^ 8 * (p / 256) + p % 256 = p from Nat.div_add_mod p 256] at h
      rw [h, show k * 4096 + p = 2 ^ 8 * (k * 16 + p / 256) + p % 256 by omega,
        row_two 8 ρ _ (Nat.mod_lt _ (by decide)) hu (by omega)]
      refine row_congr fun j hj => ?_
      have hj : j < 256 := hj
      have ej : j * 2 ^ ρ = 16 * (j * N) := by rw [hN, Nat.mul_left_comm]
      have jN : j * N + N ≤ 256 * N := word_le hj
      refine (congrArg UInt32.ofBitVec (I.word _ (by omega))).trans ?_
      unfold FA
      rw [show (16 * (k * 16 + p / 256 + j * 2 ^ ρ) + l') / 16 = 2 ^ ρ * j + (k * 16 + p / 256) by
          rw [Nat.mul_comm (2 ^ ρ)]; omega,
        show (16 * (k * 16 + p / 256 + j * 2 ^ ρ) + l') % 16 = l' by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hu,
        Nat.mul_add_div (Nat.two_pow_pos ρ), Nat.div_eq_of_lt hu]
      exact row_congr fun j' _ => congrArg f (by omega)
    rw [row_congr (n := 16) fun l' hl' => e2 l' hl']
    show _ = row (2 ^ (ρ + 12)) _ f
    rw [show ρ + 12 = 4 + (8 + ρ) by omega, show k * 65536 + 16 * p + l = 2 ^ 4 * (k * 4096 + p) + l by omega]
    exact (row_two 4 (8 + ρ) f hl (by rw [Nat.pow_add]; omega) (by omega)).symm)
  refine ⟨f.1, fun y => (f.2 y).trans ?_⟩
  by_cases hy : k * 131072 ≤ y ∧ y < k * 131072 + 131072
  · rw [ite_eq_left hy, ite_eq_left hy]
  · rw [ite_eq_right hy, ite_eq_right hy, w2 y (by omega), f4]

/-! ## The stage -/

/-- **The obligation of the stage**, for every number of chunks. -/
theorem walsh_fits (W : Nat) {a : Array UInt32} {p : Nat} (hp : a.size = 2 ^ p) (hN : a.size < 2 ^ 32) :
    walshS.Fits W [.bytes (slots a)] := by
  obtain ⟨h1, h2, _⟩ := Walsh.callerK_correct (elt := .var 0) (bias := .lit 0) (e := id) (c := 0)
    (fun _ => rfl) (fun _ => rfl) a ⟨p, hp⟩ hN
  refine ⟨h1, fun ht => ?_⟩
  have e0 : (BitVec.ofNat 64 (slots a).size).toNat = a.size * 8 := by rw [size_slots]; exact ofNat_toNat (by omega)
  have ⟨lo, hi⟩ : 2 ^ 16 ≤ a.size ∧ a.size ≤ 2 ^ 24 := by
    replace ht : truth ((Exp.bin .and_ (.cmp .ule (c (walshPays W)) (q 0)) (.bin .and_ (.cmp .ule (c (2 ^ 19)) (q 0))
      (.cmp .ule (q 0) (c (2 ^ 27))))).eval (initVars 0 LoopABI.plain.params [.bytes (slots a)] []).1) = true := ht
    rw [truth_andE, truth_andE, Bool.and_eq_true, Bool.and_eq_true] at ht
    obtain ⟨_, t1, t2⟩ := ht
    have t1 : truth (BitVec.ofBool (decide ((BitVec.ofNat 64 (2 ^ 19)).toNat ≤ (BitVec.ofNat 64 (slots a).size).toNat))) = true := t1
    have t2 : truth (BitVec.ofBool (decide ((BitVec.ofNat 64 (slots a).size).toNat ≤ (BitVec.ofNat 64 (2 ^ 27)).toNat))) = true := t2
    rw [truth_ofBool, e0, ofNat_toNat (by omega)] at t1 t2
    exact ⟨by have := of_decide_eq_true t1; omega, by have := of_decide_eq_true t2; omega⟩
  clear ht
  rw [hp] at lo hi
  have p1 : 16 ≤ p := (Nat.pow_le_pow_iff_right (by omega)).1 lo
  have p2 : p ≤ 24 := (Nat.pow_le_pow_iff_right (by omega)).1 hi
  obtain ⟨ρ, rfl⟩ : ∃ ρ, p = ρ + 12 := ⟨p - 12, by omega⟩
  obtain ⟨N, hNρ⟩ : ∃ N, 2 ^ ρ = 16 * N := ⟨2 ^ (ρ - 4), by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega⟩
  have hs : a.size = N * 65536 := by rw [hp, Nat.pow_add]; omega
  have hρ : ρ ≤ 12 := by omega
  have hN0 : 0 < N := by omega
  have hN1 : N ≤ 256 := by omega
  have r0 : (BitVec.ofNat 64 (slots a).size).toNat = N * 524288 := by rw [e0]; omega
  have cn : ∀ {env : Env}, EvN env (q 0) (N * 524288) → EvN env (q 0 >>> c 19) N := fun h =>
    (EvN.lshr (a := q 0) (k := 19) h (by omega)).to (by omega)
  -- the first loop
  obtain ⟨b1, b2, b3, B, b4, b5, b6⟩ := slices_run (P := passA) (m := 65536) (N := N) (n := N * 524288) (F := FA ρ (val a))
    (xs := [.bytes (slots a)]) rfl rfl (cn r0) (by omega) (by omega) (by decide) (by decide +kernel) r0
    (fun k t hk ok z r0 r3 _ => passA_round (slots_in rfl hs) hρ hNρ hk ok z r0 r3)
  refine ⟨b1, b2, b3 ▸ (ofNat_pos (by omega) (by omega)).1, b3 ▸ (ofNat_pos (by omega) (by omega)).2, B, b4, ?_⟩
  -- the second loop
  obtain ⟨d1, d2, d3, D, d4, d5, d6⟩ := slices_run (P := passB) (m := 131072) (N := N) (n := N * 524288)
    (F := half fun i => (row (2 ^ (ρ + 12)) i (val a)).toBitVec)
    (xs := [.bytes (slots a), .bytes B]) rfl rfl (cn r0) (by omega) (by omega) (by decide) (by decide +kernel) r0
    (fun k t hk ok z r0 r4 _ => passB_round ⟨b5, b6⟩ hρ hNρ hk ok z r0 r4)
  have hz : LoopABI.plain.outSize [.bytes (slots a)] = BitVec.ofNat 64 (N * 131072 * 4) :=
    BitVec.eq_of_toNat_eq (Eq.trans r0 (by rw [ofNat_toNat (by omega)]; omega))
  refine ⟨d1, d2, d3.trans hz.symm, d4.trans ?_⟩
  refine Eq.trans (congrArg Res.buf ?_) h2.symm
  have w1 : (Walsh.naiveG id 0 a).size = a.size := by rw [Walsh.naiveG_build, _root_.Walsh.build_size]
  refine eq_packW (by decide) (by rw [w1]; exact d5.trans (by show _ = a.size * 8; omega)) fun x hx => ?_
  have e : (row (2 ^ (ρ + 12)) x (val a)) = val (Walsh.naiveG id 0 a) x := by
    rw [Walsh.naiveG_build, _root_.Walsh.build_val _ _ _ (by omega), hp, UInt32.add_zero]; rfl
  refine Eq.trans ?_ (congrArg (fun v : UInt32 => box32 v.toBitVec) e)
  exact rd_whole ((d6 _ (by omega)).trans (half_even _ x)) ((d6 _ (by omega)).trans (half_odd _ x))
end LeanNative.Loop.WalshP
