import LeanNative.Roadmap.Loop.VecReason
import LeanNative.Roadmap.Loop.MatmulK

/-! # `matmulK`: slots, and the two packings -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

/-- Input `j` is the slots of the `N` numbers `f 0, f 1, …`. -/
structure In (inp : Nat → ByteArray) (j N : Nat) (f : Nat → W32) : Prop where
  size : (inp j).size = N * 8
  slot : ∀ r, r < N → rd .i64 (inp j) r = box32 (f r)

/-- `t` is `s` but for vectors and narrow words. -/
structure Same (s t : St) : Prop where
  ok : t.ok = s.ok
  bufs : t.bufs = s.bufs
  rg : ∀ i, rg t i = rg s i

theorem Same.trans {s t u : St} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.ok.trans h.ok, h'.bufs.trans h.bufs, fun i => (h'.rg i).trans (h.rg i)⟩

theorem Same.set (s : St) (v : Var) (a : v.1.Val) (h : ∀ i, (Ty.i64, i) ≠ v) : Same s (s.setVar v a) :=
  ⟨rfl, rfl, fun i => congrArg BitVec.toNat (setVar_ne _ _ (h i))⟩

theorem Same.regs {s t : St} (h : Same s t) {ks vs : List Nat} (R : Regs s ks vs) : Regs t ks vs :=
  R.to fun i _ => h.rg i

theorem halves (v : BitVec 32) :
    ((box32 v).setWidth 32 >>> 1) ||| (((box32 v) >>> 32).setWidth 32 <<< 31) = v := by
  have h : ∀ x : BitVec 64, (x.setWidth 32 >>> 1) ||| ((x >>> 32).setWidth 32 <<< 31) =
      (x >>> 1).setWidth 32 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft]
    by_cases e : i = 31
    · subst e; simp
    · simp [show i < 31 by omega, show 1 + i < 32 by omega, hi]
  rw [h, unbox_box]

theorem eval_wc (env : Env) (n : Nat) : (wc n).eval env = L16 fun _ => BitVec.ofNat IntWidth.i32.bits n := rfl

theorem eval_vbin {env : Env} {o : VBin} {a b : W16} {f g : Nat → W32} (ha : a.eval env = L16 f)
    (hb : b.eval env = L16 g) : (VExp.bin o a b).eval env = L16 fun i => o.eval (f i) (g i) := by
  show Vector.zipWith _ (a.eval env) (b.eval env) = _
  rw [ha, hb, L16_bin]

theorem slots16_ok {inp : Nat → ByteArray} {s : St} {j N p t : Nat} {f : Nat → W32} {off : Q}
    (I : In inp j N f) (h1 : EvN s.vars off (p * 8)) (h2 : ∀ t : St, Same s t →
      EvN t.vars (off + c 64) ((p + 8) * 8)) (hp : p + 16 ≤ N) :
    Same s ((block (slots16 j off t)).exec inp s) ∧
      (unbox16 t).eval ((block (slots16 j off t)).exec inp s).vars = L16 fun l => f (p + l) := by
  let g := fun l => rd .i32 (inp j) (2 * p + l)
  let g' := fun l => rd .i32 (inp j) (2 * (p + 8) + l)
  let s1 := s.setVar (.vec 16 .i32, t) (L16 g)
  let s2 := s1.setVar (.vec 16 .i32, t + 1) (L16 g')
  have v1 : Same s s1 := Same.set _ _ _ (by simp)
  have e : (block (slots16 j off t)).exec inp s = s2 := by
    have a := exec_vload (inp := inp) (s := s) (x := t) (src := .inp j) (p := 2 * p) (h1.to (by omega))
      (by show _ ≤ (inp j).size; rw [I.size]; omega)
    have b := exec_vload (inp := inp) (s := s1) (x := t + 1) (src := .inp j) (p := 2 * (p + 8))
      ((h2 _ v1).to (by omega)) (by show _ ≤ (inp j).size; rw [I.size]; omega)
    show (Stmt.vload 16 .i32 (t + 1) (.inp j) (off + c 64)).exec inp
      ((Stmt.vload 16 .i32 t (.inp j) off).exec inp s) = _
    rw [a]; exact b
  rw [e]
  refine ⟨v1.trans (Same.set _ _ _ (by simp)), ?_⟩
  have x0 : (w t).eval s2.vars = L16 g :=
    (setVar_ne s1 _ (by simp)).trans (setVar_same _ _ _)
  have x1 : (w (t + 1)).eval s2.vars = L16 g' := setVar_same _ _ _
  refine (eval_vbin (eval_vbin (eval_shuffle x0 x1) (eval_wc _ _))
    (eval_vbin (eval_shuffle x0 x1) (eval_wc _ _))).trans (L16_congr fun i hi => ?_)
  have m : ∀ i, i < 16 → maskAt ((List.range 16).map (2 * ·)) 16 i = 2 * i ∧
      maskAt ((List.range 16).map (2 * · + 1)) 16 i = 2 * i + 1 := by decide
  rw [(m i hi).1, (m i hi).2]
  obtain ⟨q1, q2⟩ := rd_half (I.slot (p + i) (by omega))
  have r1 : (if 2 * i < 16 then g (2 * i) else g' (2 * i - 16)) = (box32 (f (p + i))).setWidth 32 := by
    rw [← q1]; split
    · show rd _ _ _ = _; congr 1; omega
    · show rd _ _ _ = _; congr 1; omega
  have r2 : (if 2 * i + 1 < 16 then g (2 * i + 1) else g' (2 * i + 1 - 16)) =
      ((box32 (f (p + i))) >>> 32).setWidth 32 := by
    rw [← q2]; split
    · show rd _ _ _ = _; congr 1; omega
    · show rd _ _ _ = _; congr 1; omega
  rw [r1, r2]
  exact halves _

/-- One slot of an input, as a number. -/
theorem slot_ok {inp : Nat → ByteArray} {s : St} {j N p : Nat} {f : Nat → W32} {off : Q}
    (I : In inp j N f) (h1 : EvN s.vars off (p * 8)) (hp : p < N) :
    ((Stmt.load .i64 19 (.inp j) off).exec inp s) = s.setVar (.i64, 19) (box32 (f p)) ∧
      ∀ t : St, t.vars.get (.i64, 19) = box32 (f p) → unbox1.eval t.vars = f p := by
  refine ⟨?_, fun t h => ?_⟩
  · refine (exec_load (w := .i64) (i := p) h1 (by show _ ≤ (inp j).size; rw [I.size]; show p * 8 + 8 ≤ _; omega)).trans ?_
    exact congrArg (s.setVar _) (I.slot p hp)
  · have e : (q 19 >>> c 1).eval t.vars = box32 (f p) >>> 1 := by
      rw [← h]; rfl
    show ((q 19 >>> c 1).eval t.vars).setWidth 32 = _
    rw [e]; exact unbox_box _

/-- Copy one number from an input to a packed buffer. -/
theorem copy_ok {inp : Nat → ByteArray} {s : St} {j N p b r0 : Nat} {f : Nat → W32} {off off' : Q}
    (I : In inp j N f) (h1 : EvN s.vars off (p * 8)) (hp : p < N)
    (h2 : ∀ t : St, (∀ i, i ≠ 19 → rg t i = rg s i) → EvN t.vars off' (r0 * 4))
    (hz : r0 * 4 + 4 ≤ (s.bufs.get b).size) :
    ((block [.load .i64 19 (.inp j) off, .store .i32 b off' unbox1]).exec inp s).ok = s.ok ∧
    ∀ r, rd .i32 (((block [.load .i64 19 (.inp j) off, .store .i32 b off' unbox1]).exec inp s).bufs.get b) r =
      if r = r0 then f p else rd .i32 (s.bufs.get b) r := by
  obtain ⟨a, u⟩ := slot_ok I h1 hp
  let s1 := s.setVar (.i64, 19) (box32 (f p))
  have e := exec_store (inp := inp) (s := s1) (w := .i32) (b := b) (e := unbox1) (i := r0)
    (h2 s1 fun i hi => congrArg BitVec.toNat (setVar_ne _ _ (by simpa using hi))) hz
  have e' : (block [.load .i64 19 (.inp j) off, .store .i32 b off' unbox1]).exec inp s =
      s1.put .i32 b r0 (f p) := by
    show (Stmt.store .i32 b off' unbox1).exec inp ((Stmt.load .i64 19 (.inp j) off).exec inp s) = _
    rw [a, e, u s1 (setVar_same _ _ _)]
  rw [e']
  exact ⟨rfl, fun r => put_rd (s := s1) (w := .i32) (by decide) (f p) r hz⟩

/-! ## Panels of `b` -/

theorem two_idx {p k p' k' ld : Nat} (h : k < ld) (h' : k' < ld) (e : p * ld + k = p' * ld + k') :
    p = p' ∧ k = k' := by
  have h0 : 0 < ld := by omega
  have a := congrArg (· / ld) e
  have b := congrArg (· % ld) e
  simp only [Nat.mul_comm _ ld, Nat.mul_add_div h0, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', Nat.mul_add_mod,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h', Nat.add_zero] at a b
  exact ⟨a, b⟩

theorem idx_lt {p k P ld : Nat} (h : p < P) (h' : k < ld) : p * ld + k < P * ld := by
  have := word_le (sz := ld) h; omega

/-- The full row `k` of panel `p`. -/
theorem packbRow_ok {inp : Nat → ByteArray} {s : St} {n ld k0 k p P : Nat} {f : Nat → W32}
    (I : In inp 2 (n * n) f) (hn : n < 2 ^ 20) (hld : ld ≤ 1024) (hk : k < ld) (hkn : k0 + k < n)
    (hp : p * 48 + 48 ≤ n) (hP : p < P) (hz : (s.bufs.get 1).size = P * 48 * ld * 4)
    (R : Regs s [0, 12, 14, 15, 22] [n, k0, p * 48, k, ld]) :
    ((block packbRow).exec inp s).ok = s.ok ∧ ∀ r, rd .i32 (((block packbRow).exec inp s).bufs.get 1) r =
      if 48 * (p * ld + k) ≤ r ∧ r < 48 * (p * ld + k) + 48 then
        f ((k0 + k) * n + (p * 48 + (r - 48 * (p * ld + k)))) else rd .i32 (s.bufs.get 1) r := by
  have hb := idx_lt (ld := ld) hP hk
  have hsz : P * 48 * ld = 48 * (P * ld) := by rw [Nat.mul_comm P, Nat.mul_assoc]
  have hin := idx_lt (p := k0 + k) (k := n - 1) (ld := n) hkn (by omega)
  have key := range_rule (inp := inp) (s := s) (f := fun h =>
      slots16 2 (((q 12 + q 15) * q 0 + q 14 + c (16 * h)) * c 8) (50 + 2 * h) ++
      [.vstore 16 .i32 1 ((q 14 * q 22 + q 15 * c 48 + c (16 * h)) * c 4) (unbox16 (50 + 2 * h))])
    (fun h t => (t.ok = s.ok ∧ (t.bufs.get 1).size = (s.bufs.get 1).size ∧ ∀ i, rg t i = rg s i) ∧
      ∀ r, rd .i32 (t.bufs.get 1) r = if 48 * (p * ld + k) ≤ r ∧ r < 48 * (p * ld + k) + 16 * h then
        f ((k0 + k) * n + (p * 48 + (r - 48 * (p * ld + k)))) else rd .i32 (s.bufs.get 1) r) 3
    ⟨⟨rfl, rfl, fun _ => rfl⟩, fun r => by rw [ite_eq_right (by omega)]⟩ ?_
  · exact ⟨key.1.1, key.2⟩
  · intro h t hh ⟨⟨t1, t2, t3⟩, t4⟩
    have ea : ∀ u, (∀ i, rg u i = rg s i) → EvN u.vars (((q 12 + q 15) * q 0 + q 14 + c (16 * h)) * c 8) (((k0 + k) * n + (p * 48 + 16 * h)) * 8) ∧
        EvN u.vars (((q 12 + q 15) * q 0 + q 14 + c (16 * h)) * c 8 + c 64) (((k0 + k) * n + (p * 48 + 16 * h) + 8) * 8) ∧
        EvN u.vars ((q 14 * q 22 + q 15 * c 48 + c (16 * h)) * c 4) ((48 * (p * ld + k) + 16 * h) * 4) := by
      intro u hu
      have R := R.to fun i _ => hu i
      simp only [Regs, List.map, List.cons.injEq, and_true] at R
      obtain ⟨r0, r12, r14, r15, r22⟩ := R
      have m := Nat.mul_right_comm p 48 ld
      have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        exact ⟨by ev [r0, r12, r14, r15, r22], by ev [r0, r12, r14, r15, r22], by ev [r0, r12, r14, r15, r22]⟩
    obtain ⟨u1, u2⟩ := slots16_ok (s := t) (t := 50 + 2 * h) I (ea t t3).1
      (fun u hu => (ea u fun i => (hu.rg i).trans (t3 i)).2.1) (by omega)
    rw [exec_append]
    generalize (block (slots16 2 (((q 12 + q 15) * q 0 + q 14 + c (16 * h)) * c 8) (50 + 2 * h))).exec inp t = u at u1 u2 ⊢
    have hz' : (48 * (p * ld + k) + 16 * h + 16) * 4 ≤ (u.bufs.get 1).size := by
      rw [u1.bufs, t2, hz]; omega
    have e := exec_vstore (inp := inp) (ea u fun i => (u1.rg i).trans (t3 i)).2.2 u2 hz'
    rw [exec_block_cons, e]
    refine ⟨⟨u1.ok.trans t1, ?_, fun i => (u1.rg i).trans (t3 i)⟩, fun r => ?_⟩
    · show ((putV u 1 _ _).bufs.get 1).size = _
      rw [size_putV hz', u1.bufs, t2]
    · show rd .i32 ((putV u 1 _ _).bufs.get 1) r = _
      rw [rd_putV hz', u1.bufs, t4]
      by_cases a : 48 * (p * ld + k) + 16 * h ≤ r ∧ r < 48 * (p * ld + k) + 16 * h + 16
      · rw [ite_eq_left a, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right a]
        by_cases b : 48 * (p * ld + k) ≤ r ∧ r < 48 * (p * ld + k) + 16 * h
        · rw [ite_eq_left b, ite_eq_left (by omega)]
        · rw [ite_eq_right b, ite_eq_right (by omega)]

/-- The facts at the start of a row of a panel. -/
structure PanelRow (inp : Nat → ByteArray) (f : Nat → W32) (n ld k0 k p P : Nat) (s : St) : Prop where
  I : In inp 2 (n * n) f
  hn : n < 2 ^ 20
  hld : ld ≤ 1024
  hk : k < ld
  hkn : k0 + k < n
  hP : p < P
  hz : (s.bufs.get 1).size = P * 48 * ld * 4
  R : Regs s [0, 12, 14, 15, 22] [n, k0, p * 48, k, ld]

/-- A row of a panel is written, as far as the matrix goes. -/
structure RowDone (f : Nat → W32) (n ld k0 k p : Nat) (s t : St) : Prop where
  ok : t.ok = s.ok
  row : ∀ c, c < 48 → p * 48 + c < n →
    rd .i32 (t.bufs.get 1) (48 * (p * ld + k) + c) = f ((k0 + k) * n + (p * 48 + c))
  rest : ∀ r, ¬ (48 * (p * ld + k) ≤ r ∧ r < 48 * (p * ld + k) + 48) →
    rd .i32 (t.bufs.get 1) r = rd .i32 (s.bufs.get 1) r

theorem packbRow_done {inp : Nat → ByteArray} {s : St} {n ld k0 k p P : Nat} {f : Nat → W32}
    (H : PanelRow inp f n ld k0 k p P s) (hp : p * 48 + 48 ≤ n) :
    RowDone f n ld k0 k p s ((block packbRow).exec inp s) := by
  obtain ⟨a, b⟩ := packbRow_ok H.I H.hn H.hld H.hk H.hkn hp H.hP H.hz H.R
  generalize (block packbRow).exec inp s = t at a b ⊢
  exact ⟨a, fun c hc _ => by rw [b, ite_eq_left (by omega)]; congr 1; omega,
    fun r hr => by rw [b, ite_eq_right hr]⟩

theorem packbRest_done {inp : Nat → ByteArray} {s : St} {n ld k0 k p P : Nat} {f : Nat → W32}
    (H : PanelRow inp f n ld k0 k p P s) (ok : s.ok = true) (hp : p * 48 < n) (hp' : n < p * 48 + 48) :
    RowDone f n ld k0 k p s ((block packbRest).exec inp s) := by
  obtain ⟨I, hn, hld, hk, hkn, hP, hz, R⟩ := H
  have hb := idx_lt (ld := ld) hP hk
  have hsz : P * 48 * ld = 48 * (P * ld) := by rw [Nat.mul_comm P, Nat.mul_assoc]
  have hin := idx_lt (p := k0 + k) (k := n - 1) (ld := n) hkn (by omega)
  have m1 := Nat.mul_right_comm p 48 ld
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r12, r14, r15, r22⟩ := R0
  have key := for_rule (inp := inp) (x := 18) (lo := q 14) (hi := q 0) (step := c 1) (s := s)
    (body := block [.load .i64 19 (.inp 2) (((q 12 + q 15) * q 0 + q 18) * c 8),
      .store .i32 1 ((q 14 * q 22 + q 15 * c 48 + (q 18 - q 14)) * c 4) unbox1])
    (fun m t => ∀ r, rd .i32 (t.bufs.get 1) r =
      if 48 * (p * ld + k) ≤ r ∧ r < 48 * (p * ld + k) + m then
        f ((k0 + k) * n + (p * 48 + (r - 48 * (p * ld + k)))) else rd .i32 (s.bufs.get 1) r)
    (.var r14) (.var r0) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun r => by rw [ite_eq_right (by omega)]) ?_
  · have tr := trip_from (l := p * 48) (h := n) (by omega)
    obtain ⟨a, b⟩ := key
    exact ⟨a.trans ok.symm, fun c hc hn => (b _).trans (by rw [ite_eq_left (by omega)]; congr 1; omega),
      fun r hr => (b _).trans (by rw [ite_eq_right (by omega)])⟩
  · intro m t hm T ht A h18
    rw [Nat.mul_one] at hm h18
    have R := R.around A (by decide)
    have ea : ∀ u, (∀ i, i ≠ 19 → rg u i = rg t i) →
        EvN u.vars (((q 12 + q 15) * q 0 + q 18) * c 8) (((k0 + k) * n + (p * 48 + m)) * 8) ∧
        EvN u.vars ((q 14 * q 22 + q 15 * c 48 + (q 18 - q 14)) * c 4) ((48 * (p * ld + k) + m) * 4) := by
      intro u hu
      have h18 := (hu 18 (by decide)).trans h18
      have R := R.to fun i hi => hu i (by revert i; decide)
      simp only [Regs, List.map, List.cons.injEq, and_true] at R
      obtain ⟨r0, r12, r14, r15, r22⟩ := R
      exact ⟨by ev [r0, r12, r14, r15, r22, h18], by ev [r0, r12, r14, r15, r22, h18]⟩
    obtain ⟨a, b⟩ := copy_ok (s := t) (b := 1) I (ea t fun _ _ => rfl).1 (by omega)
      (fun u hu => (ea u hu).2) (by rw [A.size, hz]; omega)
    refine ⟨a.trans ht, fun r => ?_⟩
    rw [b, T]
    by_cases e : r = 48 * (p * ld + k) + m
    · rw [ite_eq_left e, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right e]
      by_cases e' : 48 * (p * ld + k) ≤ r ∧ r < 48 * (p * ld + k) + m
      · rw [ite_eq_left e', ite_eq_left (by omega)]
      · rw [ite_eq_right e', ite_eq_right (by omega)]

/-- What the packed panels hold. -/
def Packed (f : Nat → W32) (n ld k0 kn : Nat) (p : Nat) (t : St) : Prop :=
  ∀ p' k c, p' < p → k < kn → c < 48 → p' * 48 + c < n →
    rd .i32 (t.bufs.get 1) (48 * (p' * ld + k) + c) = f ((k0 + k) * n + (p' * 48 + c))

/-- One panel, for either kind of row. -/
theorem panel_ok {inp : Nat → ByteArray} {s : St} {n ld k0 kn p P : Nat} {f : Nat → W32} {body : List Stmt}
    (ha : ∀ i ∈ [0, 12, 14, 22], i ≠ 15 ∧ (Ty.i64, i) ∉ (block body).assigned)
    (I : In inp 2 (n * n) f) (hn : n < 2 ^ 20) (hld : ld ≤ 1024) (hk : kn ≤ ld) (hkn : k0 + kn ≤ n)
    (hP : p < P) (hz : (s.bufs.get 1).size = P * 48 * ld * 4)
    (R : Regs s [0, 12, 13, 14, 22] [n, k0, kn, p * 48, ld]) (ok : s.ok = true)
    (hb : ∀ k t, t.ok = true → PanelRow inp f n ld k0 k p P t →
      RowDone f n ld k0 k p t ((block body).exec inp t))
    (T : Packed f n ld k0 kn p s) :
    ((for' 15 (c 0) (q 13) 1 body).exec inp s).ok = true ∧
      Packed f n ld k0 kn (p + 1) ((for' 15 (c 0) (q 13) 1 body).exec inp s) := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r12, r13, r14, r22⟩ := R0
  have R' : Regs s [0, 12, 14, 22] [n, k0, p * 48, ld] := by
    simp only [Regs, List.map, r0, r12, r14, r22]
  have key := for_rule (inp := inp) (x := 15) (lo := c 0) (hi := q 13) (step := c 1) (s := s)
    (body := block body)
    (fun m t => Packed f n ld k0 kn p t ∧ ∀ k c, k < m → c < 48 → p * 48 + c < n →
      rd .i32 (t.bufs.get 1) (48 * (p * ld + k) + c) = f ((k0 + k) * n + (p * 48 + c)))
    (.lit 0 (by omega)) (.var r13) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    ⟨T, fun k c hk => by omega⟩ ?_
  · rw [trip_one] at key
    refine ⟨key.1, fun p' k c hp hk hc hn => ?_⟩
    by_cases e : p' = p
    · subst e; exact key.2.2 k c hk hc hn
    · exact key.2.1 p' k c (by omega) hk hc hn
  · intro m t hm ⟨T1, T2⟩ ht A h15
    rw [Nat.zero_add, Nat.mul_one] at hm h15
    have R := R'.around A ha
    simp only [Regs, List.map, List.cons.injEq, and_true] at R
    obtain ⟨r0, r12, r14, r22⟩ := R
    obtain ⟨a, b, d⟩ := hb m t ht ⟨I, hn, hld, by omega, by omega, hP, (A.size 1).trans hz, by
      have h15 : rg t 15 = m := h15
      simp only [Regs, List.map, r0, r12, r14, r22, h15]⟩
    refine ⟨a.trans ht, fun p' k c hp hk hc hn => ?_, fun k c hk hc hn => ?_⟩
    · rw [d _ fun h => ?_]
      · exact T1 p' k c hp hk hc hn
      · have := two_idx (ld := ld) (by omega) (by omega) (show p * ld + m = p' * ld + k by omega)
        omega
    · by_cases e : k = m
      · subst e; exact b c hc hn
      · rw [d _ fun h => by omega]
        exact T2 k c (by omega) hc hn

theorem packb_ok {inp : Nat → ByteArray} {s : St} {n ld k0 kn P : Nat} {f : Nat → W32}
    (I : In inp 2 (n * n) f) (hn : n < 2 ^ 20) (hld : ld ≤ 1024) (hk : kn ≤ ld) (hkn : k0 + kn ≤ n)
    (hP : P * 48 < n + 48) (hz : (s.bufs.get 1).size = P * 48 * ld * 4)
    (R : Regs s [0, 10, 12, 13, 22] [n, P * 48, k0, kn, ld]) (ok : s.ok = true) :
    (packb.exec inp s).ok = true ∧ Packed f n ld k0 kn P (packb.exec inp s) := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r10, r12, r13, r22⟩ := R0
  have key := for_rule (inp := inp) (x := 14) (lo := c 0) (hi := q 10) (step := c 48) (s := s)
    (body := block [.ite (.cmp .ule (q 14 + c 48) (q 0)) (for' 15 (c 0) (q 13) 1 packbRow)
      (for' 15 (c 0) (q 13) 1 packbRest)])
    (fun p t => Packed f n ld k0 kn p t)
    (.lit 0 (by omega)) (.var r10) (.lit 48 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun p' k c hp => by omega) ?_
  · rw [trip_mul (by omega)] at key
    exact key
  · intro p t hp T ht A h14
    rw [Nat.zero_add] at hp h14
    have R := R.around A (by decide)
    have h14 : rg t 14 = p * 48 := h14
    simp only [Regs, List.map, List.cons.injEq, and_true] at R
    obtain ⟨r0, r10, r12, r13, r22⟩ := R
    have R' : Regs t [0, 12, 13, 14, 22] [n, k0, kn, p * 48, ld] := by
      simp only [Regs, List.map, r0, r12, r13, r22, h14]
    have hP' : p < P := by omega
    show ((Stmt.ite _ _ _).exec inp t).ok = true ∧ Packed f n ld k0 kn (p + 1) ((Stmt.ite _ _ _).exec inp t)
    rw [exec_ite (c := .cmp .ule (q 14 + c 48) (q 0)) (p := p * 48 + 48 ≤ n) (EvN.ule (by ev [h14]) r0)]
    split
    · exact panel_ok (by decide) I hn hld hk hkn hP' ((A.size 1).trans hz) R' ht
        (fun k t _ H => packbRow_done H (by assumption)) T
    · exact panel_ok (by decide) I hn hld hk hkn hP' ((A.size 1).trans hz) R' ht
        (fun k t ht H => packbRest_done H ht (by omega) (by omega)) T

/-! ## The block of `a` -/

/-- What the packed rows hold. -/
def PackedA (f : Nat → W32) (n ld k0 kn i0 m : Nat) (t : St) : Prop :=
  ∀ r k, r < m → k < kn → rd .i32 (t.bufs.get 2) (r * ld + k) = f ((i0 + r) * n + (k0 + k))

/-- The two inner loops: row `i0 + r`. -/
theorem packaRow_ok {inp : Nat → ByteArray} {s : St} {n ld k0 kn i0 r C : Nat} {f : Nat → W32}
    (I : In inp 1 (n * n) f) (hn : n < 2 ^ 20) (hld : ld ≤ 1024) (hk : kn ≤ ld) (hkn : k0 + kn ≤ n)
    (hr : r < C) (hC : C ≤ 96) (hi : i0 + r < n) (hz : (s.bufs.get 2).size = C * ld * 4)
    (R : Regs s [0, 12, 13, 17, 21, 23] [n, k0, kn, i0 + r, r * ld * 4, kn - kn % 16]) (ok : s.ok = true) :
    ((block [for' 15 (c 0) (q 23) 16 packaVec, for' 15 (q 23) (q 13) 1 packaRest]).exec inp s).ok = true ∧
      Seg (rd .i32 (s.bufs.get 2)) (fun k => f ((i0 + r) * n + (k0 + k))) (r * ld) kn
        (rd .i32 (((block [for' 15 (c 0) (q 23) 16 packaVec, for' 15 (q 23) (q 13) 1 packaRest]).exec inp s).bufs.get 2)) := by
  have hb := word_le (sz := ld) hr
  have hin := word_le (sz := n) hi
  have hrl : r * ld ≤ 96 * 1024 := Nat.mul_le_mul (by omega) hld
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r12, r13, r17, r21, r23⟩ := R0
  have ea : ∀ (u : St) (k : Nat), Regs u [0, 12, 13, 17, 21, 23] [n, k0, kn, i0 + r, r * ld * 4, kn - kn % 16] →
      rg u 15 = k → k < kn → EvN u.vars ((q 17 * q 0 + q 12 + q 15) * c 8) (((i0 + r) * n + (k0 + k)) * 8) ∧
        EvN u.vars ((q 17 * q 0 + q 12 + q 15) * c 8 + c 64) (((i0 + r) * n + (k0 + k) + 8) * 8) ∧
        EvN u.vars (q 21 + q 15 * c 4) ((r * ld + k) * 4) := by
    intro u k R h15 hk
    simp only [Regs, List.map, List.cons.injEq, and_true] at R
    obtain ⟨r0, r12, r13, r17, r21, r23⟩ := R
    exact ⟨by ev [r0, r12, r17, r21, h15], by ev [r0, r12, r17, r21, h15], by ev [r0, r12, r17, r21, h15]⟩
  have k1 := for_rule (inp := inp) (x := 15) (lo := c 0) (hi := q 23) (step := c 16) (s := s) (body := block packaVec)
    (fun m t => Seg (rd .i32 (s.bufs.get 2)) (fun k => f ((i0 + r) * n + (k0 + k))) (r * ld) (m * 16) (rd .i32 (t.bufs.get 2)))
    (.lit 0 (by omega)) (.var r23) (.lit 16 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (by rw [Nat.zero_mul]; exact Seg.start fun _ => rfl) ?_
  · have h16 : trip 0 (kn - kn % 16) 16 * 16 = kn - kn % 16 := by
      have : kn - kn % 16 = kn / 16 * 16 := by omega
      rw [this, trip_mul (by omega)]
    rw [h16] at k1
    have R1 : Regs ((for' 15 (c 0) (q 23) 16 packaVec).exec inp s) _ _ := R.exec (by decide)
    have z1 : (((for' 15 (c 0) (q 23) 16 packaVec).exec inp s).bufs.get 2).size = _ := (exec_size _ _ _ _).trans hz
    rw [exec_block_cons]
    change ((for' 15 (c 0) (q 23) 16 packaVec).exec inp s).ok = true ∧ Seg _ _ _ _ (rd .i32 (((for' 15 (c 0) (q 23) 16 packaVec).exec inp s).bufs.get 2)) at k1
    generalize (for' 15 (c 0) (q 23) 16 packaVec).exec inp s = s1 at k1 R1 z1 ⊢
    have R2 := R1
    simp only [Regs, List.map, List.cons.injEq, and_true] at R2
    obtain ⟨r0, r12, r13, r17, r21, r23⟩ := R2
    have k2 := for_rule (inp := inp) (x := 15) (lo := q 23) (hi := q 13) (step := c 1) (s := s1) (body := block packaRest)
      (fun m t => Seg (rd .i32 (s.bufs.get 2)) (fun k => f ((i0 + r) * n + (k0 + k))) (r * ld) (kn - kn % 16 + m) (rd .i32 (t.bufs.get 2)))
      (.var r23) (.var r13) (.lit 1 (by omega)) (by omega) (by omega) k1.1 (fun _ _ _ h => h) k1.2 ?_
    · rw [trip_from (by omega)] at k2
      exact k2
    · intro m t hm T ht A h15
      rw [Nat.mul_one] at hm h15
      obtain ⟨e1, _, _⟩ := ea t _ (R1.around A (by decide)) h15 hm
      obtain ⟨a, b⟩ := copy_ok (inp := inp) (s := t) (b := 2) (r0 := r * ld + (kn - kn % 16 + m)) I e1 (by omega)
        (off' := q 21 + q 15 * c 4)
        (fun u hu => (ea u _ ((R1.around A (by decide)).to fun i hi => hu i (by revert i; decide))
          ((hu 15 (by decide)).trans h15) hm).2.2) (by rw [A.size, z1]; omega)
      refine ⟨a.trans ht, T.step 1 (g' := fun _ => f ((i0 + r) * n + (k0 + (kn - kn % 16 + m)))) (fun x => (b x).trans ?_) fun l hl => ?_⟩
      · by_cases e : x = r * ld + (kn - kn % 16 + m)
        · rw [ite_eq_left e, ite_eq_left (by omega)]
        · rw [ite_eq_right e, ite_eq_right (by omega)]
      · exact congrArg f (by omega)
  · intro m t hm T ht A h15
    rw [Nat.zero_add] at hm h15
    have R1 := R.around A (by decide)
    obtain ⟨u1, u2⟩ := slots16_ok (s := t) (t := 50) I (ea t _ R1 h15 (by omega)).1
      (fun u hu => (ea u _ (hu.regs R1) ((hu.rg 15).trans h15) (by omega)).2.1) (by omega)
    rw [packaVec, exec_append]
    generalize (block (slots16 1 ((q 17 * q 0 + q 12 + q 15) * c 8) 50)).exec inp t = u at u1 u2 ⊢
    have hz' : (r * ld + m * 16 + 16) * 4 ≤ (u.bufs.get 2).size := by
      rw [u1.bufs, A.size, hz]; omega
    have e := exec_vstore (inp := inp) (ea u _ (u1.regs R1) ((u1.rg 15).trans h15) (by omega)).2.2 u2 hz'
    rw [exec_block_cons, e]
    refine ⟨u1.ok.trans ht, ?_⟩
    rw [Nat.succ_mul]
    refine T.step 16 (g' := fun l => f ((i0 + r) * n + (k0 + m * 16) + l)) (fun x => (rd_putV hz' x).trans (by rw [u1.bufs])) fun l hl => ?_
    exact congrArg f (by omega)

theorem packa_ok {inp : Nat → ByteArray} {s : St} {n ld k0 kn i0 i1 C : Nat} {f : Nat → W32}
    (I : In inp 1 (n * n) f) (hn : n < 2 ^ 20) (hld : ld ≤ 1024) (hk : kn ≤ ld) (hkn : k0 + kn ≤ n)
    (hr : i1 ≤ i0 + C) (hC : C ≤ 96) (hi : i1 ≤ n) (h01 : i0 ≤ i1) (hz : (s.bufs.get 2).size = C * ld * 4)
    (R : Regs s [0, 12, 13, 16, 20, 22] [n, k0, kn, i0, i1, ld]) (ok : s.ok = true) :
    (packa.exec inp s).ok = true ∧ PackedA f n ld k0 kn i0 (i1 - i0) (packa.exec inp s) := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r12, r13, r16, r20, r22⟩ := R0
  have key := for_rule (inp := inp) (x := 17) (lo := q 16) (hi := q 20) (step := c 1) (s := s)
    (body := block [.set .i64 21 ((q 17 - q 16) * q 22 * c 4), .set .i64 23 (q 13 - .bin .urem (q 13) (c 16)),
      for' 15 (c 0) (q 23) 16 packaVec, for' 15 (q 23) (q 13) 1 packaRest])
    (fun m t => PackedA f n ld k0 kn i0 m t)
    (.var r16) (.var r20) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun r k hr => by omega) ?_
  · have := trip_from h01
    rw [show trip i0 i1 1 = i1 - i0 by omega] at key
    exact key
  · intro m t hm T ht A h17
    rw [Nat.mul_one] at hm h17
    have h17 : rg t 17 = i0 + m := h17
    have R1 := R.around A (by decide)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r12, r13, r16, r20, r22⟩ := R1
    have hml : m * ld ≤ 96 * 1024 := Nat.mul_le_mul (by omega) hld
    have e1 : EvN t.vars ((q 17 - q 16) * q 22 * c 4) (m * ld * 4) := by
      have : i0 + m - i0 = m := by omega
      ev [h17, r16, r22, this]
    rw [exec_block_cons, exec_block_cons]
    obtain ⟨a1, a2⟩ := set_ok (inp := inp) (i := 21) e1
    have b1 : ((Stmt.set .i64 21 ((q 17 - q 16) * q 22 * c 4)).exec inp t).bufs = t.bufs := rfl
    have o1 : ((Stmt.set .i64 21 ((q 17 - q 16) * q 22 * c 4)).exec inp t).ok = t.ok := rfl
    generalize (Stmt.set .i64 21 ((q 17 - q 16) * q 22 * c 4)).exec inp t = t1 at a1 a2 b1 o1 ⊢
    have e2 : EvN t1.vars (q 13 - .bin .urem (q 13) (c 16)) (kn - kn % 16) := by
      have := (a2 13 (by decide)).trans r13
      ev [this]
    obtain ⟨c1, c2⟩ := set_ok (inp := inp) (i := 23) e2
    have b2 : ((Stmt.set .i64 23 (q 13 - .bin .urem (q 13) (c 16))).exec inp t1).bufs = t1.bufs := rfl
    have o2 : ((Stmt.set .i64 23 (q 13 - .bin .urem (q 13) (c 16))).exec inp t1).ok = t1.ok := rfl
    generalize (Stmt.set .i64 23 (q 13 - .bin .urem (q 13) (c 16))).exec inp t1 = t2 at c1 c2 b2 o2 ⊢
    have g : ∀ i, i ≠ 21 → i ≠ 23 → rg t2 i = rg t i := fun i h h' => (c2 i h').trans (a2 i h)
    obtain ⟨k1, k2⟩ := packaRow_ok (s := t2) (i0 := i0) (r := m) (C := C) I hn hld hk hkn (by omega) hC (by omega)
      (by rw [b2, b1, A.size, hz])
      (by simp only [Regs, List.map, g 0 (by decide) (by decide), g 12 (by decide) (by decide),
            g 13 (by decide) (by decide), g 17 (by decide) (by decide), (c2 21 (by decide)).trans a1, c1,
            r0, r12, r13, h17]) (by rw [o2, o1, ht])
    refine ⟨k1, fun r k hr hk' => (k2 _).trans ?_⟩
    by_cases e : r = m
    · subst e
      rw [ite_eq_left (by omega)]; exact congrArg f (by omega)
    · rw [ite_eq_right fun h => e ?_, b2, b1]
      · exact T r k (by omega) hk'
      · exact ((two_idx (ld := ld) (k := r * ld + k - m * ld) (by omega) (by omega)
          (show m * ld + (r * ld + k - m * ld) = r * ld + k by omega)).1).symm

end LeanNative.Loop.E3
