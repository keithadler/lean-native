import LeanNative.Roadmap.Loop.MatmulMul

/-! # `matmulK`: the result as slots -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

/-- The low half of the slot of `x`. -/
def loW (x : W32) : W32 := BitVec.setWidth 32 (box32 x)
/-- The high half of the slot of `x`. -/
def hiW (x : W32) : W32 := BitVec.setWidth 32 (box32 x >>> 32)

theorem lo_box (x : W32) : (show W32 from (show BitVec 32 from x) <<< 1 ||| 1#32) = loW x := by
  have h : ∀ x : BitVec 32, (x <<< 1) ||| 1#32 = (box32 x).setWidth 32 := by
    intro x
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero]
      by_cases e : i = 0 <;> simp [e])]
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [BitVec.toNat_setWidth, box32, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  exact h x

theorem hi_box (x : W32) : (show W32 from (show BitVec 32 from x) >>> 31) = hiW x := by
  have h : ∀ x : BitVec 32, x >>> 31 = ((box32 x) >>> 32).setWidth 32 := by
    intro x
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, box32, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  exact h x

/-- Half `y` of the slots of `f 0, f 1, …`. -/
def half (f : Nat → W32) (y : Nat) : W32 :=
  if y % 2 = 0 then loW (f (y / 2)) else hiW (f (y / 2))

theorem half_even (f : Nat → W32) (x : Nat) : half f (2 * x) = loW (f x) := by
  rw [half, ite_eq_left (by omega), show 2 * x / 2 = x by omega]
theorem half_odd (f : Nat → W32) (x : Nat) : half f (2 * x + 1) = hiW (f x) := by
  rw [half, ite_eq_right (by omega), show (2 * x + 1) / 2 = x by omega]

theorem box8_ok {env : Env} {x s : Nat} {f : Nat → W32} (hs : s = 0 ∨ s = 8) (h : (w x).eval env = L16 f) :
    (box8 x s).eval env = L16 fun l => half f (2 * s + l) := by
  have lo : (lo16 x).eval env = L16 fun l => loW (f l) :=
    (eval_vbin (eval_vbin h (eval_wc _ _)) (eval_wc _ _)).trans (L16_congr fun l _ => lo_box (f l))
  have hi : (hi16 x).eval env = L16 fun l => hiW (f l) :=
    (eval_vbin h (eval_wc _ _)).trans (L16_congr fun l _ => hi_box (f l))
  refine (eval_shuffle lo hi).trans (L16_congr fun l hl => ?_)
  have m : ∀ s, s = 0 ∨ s = 8 → ∀ l, l < 16 →
      maskAt ((List.range 16).map fun i => s + i / 2 + 16 * (i % 2)) 16 l = s + l / 2 + 16 * (l % 2) := by
    intro s hs
    rcases hs with rfl | rfl <;> decide
  rw [m s hs l hl, half]
  by_cases e : l % 2 = 0
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [show s + l / 2 + 16 * (l % 2) = (2 * s + l) / 2 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show s + l / 2 + 16 * (l % 2) - 16 = (2 * s + l) / 2 by omega]

/-- The first `m` slots of the result are written. -/
def Boxed (v : Nat → W32) (m : Nat) (t : St) : Prop := ∀ x, x < m → rd .i64 (t.bufs.get 0) x = box32 (v x)

theorem boxVec_ok {inp : Nat → ByteArray} {s : St} {n i j p : Nat} {v : Nat → W32} {src : Q} (hn : n < 2 ^ 20)
    (hi : i < n) (hj : j + 16 ≤ n) (z0 : (s.bufs.get 0).size = n * n * 8)
    (hs : EvN s.vars src (p * 4)) (z3 : (p + 16) * 4 ≤ (s.bufs.get 3).size)
    (hv : ∀ l, l < 16 → rd .i32 (s.bufs.get 3) (p + l) = v (i * n + j + l))
    (R : Regs s [0, 14, 17] [n, j, i]) (B : Boxed v (i * n + j) s) :
    ((block (boxVec src)).exec inp s).ok = s.ok ∧ Boxed v (i * n + j + 16) ((block (boxVec src)).exec inp s) := by
  have hin := word_le (sz := n) hi
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r14, r17⟩ := R0
  have b2 : i * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have y0 : (2 * (i * n + j) + 16 + 16) * 4 ≤ n * n * 8 := by clear z3 z0 hv B R r0 r14 r17; omega
  have e1 := exec_vload (inp := inp) (s := s) (x := 58) (src := .priv 3) (p := p) hs z3
  let f := fun l => v (i * n + j + l)
  have e1' : (Stmt.vload 16 .i32 58 (.priv 3) src).exec inp s =
      s.setVar (.vec 16 .i32, 58) (L16 f) := e1.trans (congrArg (s.setVar _) (L16_congr hv))
  rw [boxVec, exec_block_cons, exec_block_cons, exec_block_cons, e1']
  have S1 : Same s (s.setVar (.vec 16 .i32, 58) (L16 f)) := Same.vec _ _ _
  have x1 : (w 58).eval (s.setVar (.vec 16 .i32, 58) (L16 f)).vars = L16 f := vg_same _ _ _
  generalize s.setVar (.vec 16 .i32, 58) (L16 f) = s1 at S1 x1 ⊢
  have ea : ∀ u : St, (∀ i, rg u i = rg s i) → EvN u.vars ((q 17 * q 0 + q 14) * c 8) (2 * (i * n + j) * 4) ∧
      EvN u.vars ((q 17 * q 0 + q 14) * c 8 + c 64) ((2 * (i * n + j) + 16) * 4) := by
    intro u hu
    have r0 := (hu 0).trans r0
    have r14 := (hu 14).trans r14
    have r17 := (hu 17).trans r17
    exact ⟨by ev [r0, r14, r17], by ev [r0, r14, r17]⟩
  have y1 : (2 * (i * n + j) + 16) * 4 ≤ (s1.bufs.get 0).size :=
    fits ((S1.sz 0).trans z0) y0 (Nat.le_add_right _ _)
  have e2 := exec_vstore (inp := inp) (ea s1 S1.rg).1 (box8_ok (Or.inl rfl) x1) y1
  rw [e2]
  have o2 : (putV s1 0 (2 * (i * n + j)) fun l => half f (2 * 0 + l)).ok = s.ok := S1.ok
  have x2 : (w 58).eval (putV s1 0 (2 * (i * n + j)) fun l => half f (2 * 0 + l)).vars = L16 f := x1
  have v2 : ∀ x, rg (putV s1 0 (2 * (i * n + j)) fun l => half f (2 * 0 + l)) x = rg s x := S1.rg
  have y2 : (2 * (i * n + j) + 16 + 16) * 4 ≤ ((putV s1 0 (2 * (i * n + j)) fun l => half f (2 * 0 + l)).bufs.get 0).size :=
    fits ((size_putV y1).trans ((S1.sz 0).trans z0)) y0 (Nat.le_refl _)
  have g2 := fun y => rd_putV y1 (f := fun l => half f (2 * 0 + l)) y
  generalize (putV s1 0 (2 * (i * n + j)) fun l => half f (2 * 0 + l)) = s2 at o2 x2 v2 y2 g2 ⊢
  have e3 := exec_vstore (inp := inp) (ea s2 v2).2 (box8_ok (Or.inr rfl) x2) y2
  rw [e3]
  have o3 : (putV s2 0 (2 * (i * n + j) + 16) fun l => half f (2 * 8 + l)).ok = s.ok := o2
  have g3 := fun y => rd_putV y2 (f := fun l => half f (2 * 8 + l)) y
  change (putV s2 0 (2 * (i * n + j) + 16) fun l => half f (2 * 8 + l)).ok = s.ok ∧
    Boxed v (i * n + j + 16) (putV s2 0 (2 * (i * n + j) + 16) fun l => half f (2 * 8 + l))
  generalize (putV s2 0 (2 * (i * n + j) + 16) fun l => half f (2 * 8 + l)) = s3 at o3 g3 ⊢
  refine ⟨o3, fun x hx => ?_⟩
  have g : ∀ y, rd .i32 (s3.bufs.get 0) y =
      if 2 * (i * n + j) ≤ y ∧ y < 2 * (i * n + j) + 32 then half f (y - 2 * (i * n + j)) else rd .i32 (s.bufs.get 0) y := by
    intro y
    refine (g3 y).trans ?_
    by_cases d : 2 * (i * n + j) + 16 ≤ y ∧ y < 2 * (i * n + j) + 16 + 16
    · exact (ite_eq_left d).trans ((congrArg (half f) (by omega)).trans (ite_eq_left (by omega)).symm)
    · refine (ite_eq_right d).trans ((g2 y).trans ?_)
      by_cases d' : 2 * (i * n + j) ≤ y ∧ y < 2 * (i * n + j) + 16
      · exact (ite_eq_left d').trans ((congrArg (half f) (by omega)).trans (ite_eq_left (by omega)).symm)
      · exact (ite_eq_right d').trans ((congrArg (fun b => rd .i32 b y) (congrArg (fun b => Bufs.get b 0) S1.bufs)).trans
          (ite_eq_right (by omega)).symm)
  by_cases d : i * n + j ≤ x
  · obtain ⟨l, rfl⟩ : ∃ l, x = i * n + j + l := ⟨x - (i * n + j), by omega⟩
    refine rd_whole ((g _).trans ((ite_eq_left (by omega)).trans ?_)) ((g _).trans ((ite_eq_left (by omega)).trans ?_))
    · exact (congrArg (half f) (by omega)).trans (half_even f l)
    · exact (congrArg (half f) (by omega)).trans (half_odd f l)
  · obtain ⟨a, b⟩ := rd_half (B x (by omega))
    exact rd_whole ((g _).trans ((ite_eq_right (by omega)).trans a)) ((g _).trans ((ite_eq_right (by omega)).trans b))

theorem box_scalar (x : BitVec 32) : x.setWidth 64 * 2#64 + 1#64 = box32 x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [box32, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem boxRest_ok {inp : Nat → ByteArray} {s : St} {n i j p : Nat} {v : Nat → W32} {src : Q} (hn : n < 2 ^ 20)
    (hi : i < n) (hj : j < n) (z0 : (s.bufs.get 0).size = n * n * 8)
    (hs : EvN s.vars src (p * 4)) (z3 : (p + 1) * 4 ≤ (s.bufs.get 3).size)
    (hv : rd .i32 (s.bufs.get 3) p = v (i * n + j))
    (R : Regs s [0, 14, 17] [n, j, i]) (B : Boxed v (i * n + j) s) :
    ((block (boxRest src)).exec inp s).ok = s.ok ∧ Boxed v (i * n + j + 1) ((block (boxRest src)).exec inp s) := by
  have hin := word_le (sz := n) hi
  simp only [Regs, List.map, List.cons.injEq, and_true] at R
  obtain ⟨r0, r14, r17⟩ := R
  have b2 : i * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have e1 := exec_load (inp := inp) (s := s) (w := .i32) (x := 41) (src := .priv 3) (i := p) hs
    (by show p * 4 + 4 ≤ (s.bufs.get 3).size; omega)
  rw [boxRest, exec_block_cons, exec_block_cons, e1]
  let s1 := s.setVar (.int .i32, 41) (v (i * n + j))
  have e : s.setVar (.int .i32, 41) (rd .i32 ((Src.priv 3).get inp s) p) = s1 := congrArg (s.setVar _) hv
  rw [e]
  have S1 : Same s s1 := Same.set _ _ _ (by simp)
  have r0 := (S1.rg 0).trans r0
  have r14 := (S1.rg 14).trans r14
  have r17 := (S1.rg 17).trans r17
  have hz : (i * n + j) * 8 + 8 ≤ (s1.bufs.get 0).size := by show _ ≤ (s.bufs.get 0).size; omega
  have e2 := exec_store (inp := inp) (s := s1) (w := .i64) (b := 0) (off := (q 17 * q 0 + q 14) * c 8)
    (e := .conv false .i64 (.var (w := .i32) 41) * c 2 + c 1) (i := i * n + j)
    (show EvN _ _ ((i * n + j) * 8) by ev [r0, r14, r17]) hz
  have x : (Exp.conv false .i64 (.var (w := .i32) 41) * c 2 + c 1 : Q).eval s1.vars = box32 (v (i * n + j)) := by
    have h : (s1.vars.get (.int .i32, 41)) = v (i * n + j) := setVar_same _ _ _
    show BitVec.setWidth 64 (s1.vars.get (.int .i32, 41)) * 2#64 + 1#64 = _
    rw [h]; exact box_scalar _
  rw [e2, x]
  refine ⟨rfl, fun y hy => (put_rd (s := s1) (w := .i64) (by decide) _ y hz).trans ?_⟩
  by_cases d : y = i * n + j
  · exact (ite_eq_left d).trans (congrArg (fun z => box32 (v z)) d.symm)
  · exact (ite_eq_right d).trans (B y (by omega))

theorem boxVec_keeps (src : Q) (i : Nat) : (Ty.i64, i) ∉ (block (boxVec src)).assigned := by
  simp [boxVec, block, Stmt.assigned]
theorem boxRest_keeps (src : Q) (i : Nat) : (Ty.i64, i) ∉ (block (boxRest src)).assigned := by
  simp [boxRest, block, Stmt.assigned]

/-- Row `i`, whose words start at word `p` of buffer 3. -/
theorem boxRow_ok {inp : Nat → ByteArray} {s : St} {n i p : Nat} {v : Nat → W32} {src : Q} (hn : n < 2 ^ 20)
    (hi : i < n) (z0 : (s.bufs.get 0).size = n * n * 8)
    (hs : ∀ (u : St) j, (∀ x, x ≠ 14 → rg u x = rg s x) → rg u 14 = j → j < n → EvN u.vars src ((p + j) * 4))
    (z3 : (p + n) * 4 ≤ (s.bufs.get 3).size) (hv : ∀ j, j < n → rd .i32 (s.bufs.get 3) (p + j) = v (i * n + j))
    (R : Regs s [34, 17, 0] [n - n % 16, i, n]) (ok : s.ok = true) (B : Boxed v (i * n) s) :
    ((block (boxRow src)).exec inp s).ok = true ∧ Boxed v ((i + 1) * n) ((block (boxRow src)).exec inp s) := by
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r34, r17, r0⟩ := R0
  have k1 := for_rule (inp := inp) (x := 14) (lo := c 0) (hi := q 34) (step := c 16) (s := s) (body := block (boxVec src))
    (fun m t => Boxed v (i * n + m * 16) t ∧ (∀ x, x ≠ 14 → rg t x = rg s x))
    (.lit 0 (by omega)) (.var r34) (.lit 16 (by omega)) (by omega) (by omega) ok
    (fun _ t a h => ⟨h.1, fun x hx => (congrArg BitVec.toNat (setVar_ne (u := (.i64, x)) (v := (.i64, 14)) t a (by simpa using hx))).trans (h.2 x hx)⟩)
    ⟨by rw [Nat.zero_mul]; exact B, fun _ _ => rfl⟩ ?_
  · have h16 : trip 0 (n - n % 16) 16 * 16 = n - n % 16 := by
      have : n - n % 16 = n / 16 * 16 := by omega
      rw [this, trip_mul (by omega)]
    rw [h16] at k1
    have x0 : (((for' 14 (c 0) (q 34) 16 (boxVec src)).exec inp s).bufs.get 0).size = n * n * 8 := (exec_size _ _ _ _).trans z0
    have x3 : ((for' 14 (c 0) (q 34) 16 (boxVec src)).exec inp s).bufs.get 3 = s.bufs.get 3 :=
      exec_bufs inp _ (by simp [for', boxVec, block, Stmt.writes]) s
    rw [boxRow, exec_block_cons]
    change ((for' 14 (c 0) (q 34) 16 (boxVec src)).exec inp s).ok = true ∧ Boxed _ _ ((for' 14 (c 0) (q 34) 16 (boxVec src)).exec inp s) ∧
      (∀ x, x ≠ 14 → rg ((for' 14 (c 0) (q 34) 16 (boxVec src)).exec inp s) x = rg s x) at k1
    generalize (for' 14 (c 0) (q 34) 16 (boxVec src)).exec inp s = t at k1 x0 x3 ⊢
    obtain ⟨o1, B1, g1⟩ := k1
    have k2 := for_rule (inp := inp) (x := 14) (lo := q 34) (hi := q 0) (step := c 1) (s := t) (body := block (boxRest src))
      (fun m t => Boxed v (i * n + (n - n % 16 + m)) t)
      (.var ((g1 34 (by decide)).trans r34)) (.var ((g1 0 (by decide)).trans r0)) (.lit 1 (by omega)) (by omega) (by omega) o1
      (fun _ _ _ h => h) B1 ?_
    · rw [trip_from (by omega), ← Nat.succ_mul] at k2
      exact k2
    · intro m u hm U hu A h14
      rw [Nat.mul_one] at hm h14
      have h14 : rg u 14 = n - n % 16 + m := h14
      have g : ∀ x, x ≠ 14 → rg u x = rg s x := fun x hx =>
        (congrArg BitVec.toNat (A.vars _ (fun e => hx (Prod.mk.inj e).2) (boxRest_keeps src x))).trans (g1 x hx)
      have b3 := (A.bufs 3 (by simp [boxRest, block, Stmt.writes])).trans x3
      obtain ⟨a, b⟩ := boxRest_ok (inp := inp) (s := u) (v := v) (j := n - n % 16 + m) hn hi hm ((A.size 0).trans x0)
        (hs u _ g h14 hm) (by rw [b3]; omega) (by rw [b3]; exact hv _ hm)
        (by simp only [Regs, List.map, g 0 (by decide), g 17 (by decide), r0, r17, h14]) U
      exact ⟨a.trans hu, b⟩
  · intro m u hm ⟨U, _⟩ hu A h14
    rw [Nat.zero_add] at hm h14
    have h14 : rg u 14 = m * 16 := h14
    have g : ∀ x, x ≠ 14 → rg u x = rg s x := fun x hx =>
      congrArg BitVec.toNat (A.vars _ (fun e => hx (Prod.mk.inj e).2) (boxVec_keeps src x))
    have b3 := A.bufs 3 (by simp [boxVec, block, Stmt.writes])
    obtain ⟨a, b⟩ := boxVec_ok (inp := inp) (s := u) (v := v) (j := m * 16) hn hi (by omega) ((A.size 0).trans z0)
      (hs u _ g h14 (by omega)) (by rw [b3]; omega) (fun l hl => by rw [b3, Nat.add_assoc, hv _ (by omega), Nat.add_assoc])
      (by simp only [Regs, List.map, g 0 (by decide), g 17 (by decide), r0, r17, h14]) U
    refine ⟨a.trans hu, ?_, fun x hx => (congrArg BitVec.toNat (exec_vars inp _ (boxVec_keeps src x) u)).trans (g x hx)⟩
    show Boxed v (i * n + (m + 1) * 16) _
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact b

theorem boxK_ok {inp : Nat → ByteArray} {s : St} {n np mp ld C P M : Nat} {v : Nat → W32} (D : Dim n np mp ld C P M)
    (Z : Room np mp ld C s) (z0 : (s.bufs.get 0).size = n * n * 8) (R : Regs s [0, 10] [n, np]) (ok : s.ok = true)
    (hv : ∀ i j, i < n → j < n → rd .i32 (s.bufs.get 3) (i * np + j) = v (i * n + j)) :
    (boxK.exec inp s).ok = true ∧ Boxed v (n * n) (boxK.exec inp s) := by
  obtain ⟨hn, hP, nnp, npn, hM, nmp, mpn, hld, hC⟩ := D
  have R0 := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r0, r10⟩ := R0
  have key := for_rule (inp := inp) (x := 17) (lo := c 0) (hi := q 0) (step := c 1) (s := s)
    (body := block (.set .i64 34 (q 0 - .bin .urem (q 0) (c 16)) :: boxRow ((q 17 * q 10 + q 14) * c 4)))
    (fun m t => Boxed v (m * n) t)
    (.lit 0 (by omega)) (.var r0) (.lit 1 (by omega)) (by omega) (by omega) ok (fun _ _ _ h => h)
    (fun x hx => by omega) ?_
  · rw [trip_one] at key; exact key
  · intro i t hi T ht A h17
    rw [Nat.zero_add, Nat.mul_one] at hi h17
    have h17 : rg t 17 = i := h17
    have R1 := R.around A (by decide)
    simp only [Regs, List.map, List.cons.injEq, and_true] at R1
    obtain ⟨r0, r10⟩ := R1
    obtain ⟨e1, e2⟩ := set_ok (inp := inp) (s := t) (i := 34) (e := q 0 - .bin .urem (q 0) (c 16)) (x := n - n % 16) (by ev [r0])
    rw [exec_block_cons]
    have b1 : i * np ≤ 2 ^ 20 * (2 ^ 20 + 48) := Nat.mul_le_mul (by omega) (by omega)
    have w3 := word_le (sz := np) (show i < mp by omega)
    have z3 := Z.z3
    have b3 := A.bufs 3 (by decide)
    refine boxRow_ok (p := i * np) hn hi ((A.size 0).trans z0) (fun u j g h14 hj => ?_) ?_ ?_ ?_ ht T
    · have r10 := (g 10 (by decide)).trans ((e2 10 (by decide)).trans r10)
      have r17 := (g 17 (by decide)).trans ((e2 17 (by decide)).trans h17)
      ev [r10, h14, r17]
    · show _ ≤ (t.bufs.get 3).size
      rw [b3]; omega
    · show ∀ j, j < n → rd .i32 (t.bufs.get 3) _ = _
      rw [b3]; exact fun j hj => hv i j hi hj
    · simp only [Regs, List.map, e1, e2 17 (by decide), e2 0 (by decide), h17, r0]

end LeanNative.Loop.E3
