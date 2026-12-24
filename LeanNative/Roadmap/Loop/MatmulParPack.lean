import LeanNative.Roadmap.Loop.MatmulAll
import LeanNative.Roadmap.Loop.HistogramStage
import LeanNative.Roadmap.Loop.MatmulPar

/-!
# The matrix product on several threads: rounds that write slices, and the two packings

`slices_run`: if round `k` of a `Par` with slices of `4 * m` bytes writes the words `F x`, `k * m ≤ x < k * m + m`,
and nothing else, all rounds make the block of the words `F 0, F 1, …`.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

/-- Words `a, …, a + m - 1` of the output are `F a, F (a + 1), …` in `t`; the others are those of `s`. -/
def Wrote (F : Nat → W32) (a m : Nat) (s t : St) : Prop :=
  ∀ x, rd .i32 (t.bufs.get 0) x = if a ≤ x ∧ x < a + m then F x else rd .i32 (s.bufs.get 0) x

theorem Wrote.none {F : Nat → W32} {a : Nat} {s t : St} (h : t.bufs = s.bufs) : Wrote F a 0 s t := fun x => by
  rw [ite_eq_right (by omega), h]

theorem Wrote.step {F : Nat → W32} {a m d : Nat} {s t u : St} {g : Nat → W32} (S : Wrote F a m s t)
    (h : ∀ x, rd .i32 (u.bufs.get 0) x = if a + m ≤ x ∧ x < a + m + d then g (x - (a + m)) else rd .i32 (t.bufs.get 0) x)
    (hg : ∀ l, l < d → g l = F (a + m + l)) : Wrote F a (m + d) s u := by
  intro x
  rw [h, S]
  by_cases c : a + m ≤ x ∧ x < a + m + d
  · rw [ite_eq_left c, ite_eq_left (by omega), hg _ (by omega)]; exact congrArg F (by omega)
  · rw [ite_eq_right c]
    by_cases b : a ≤ x ∧ x < a + m
    · rw [ite_eq_left b, ite_eq_left (by omega)]
    · rw [ite_eq_right b, ite_eq_right (by omega)]

theorem Wrote.to {F : Nat → W32} {a m : Nat} {s s' t : St} (S : Wrote F a m s t) (h : s.bufs = s'.bufs) :
    Wrote F a m s' t := fun x => by rw [← h]; exact S x

theorem udiv_ok {env : Env} {a b : Q} {x y : Nat} (ha : EvN env a x) (hb : EvN env b y) : EvN env (dv a b) (x / y) := by
  unfold EvN at ha hb
  show (a.eval env / b.eval env).toNat = _
  rw [BitVec.toNat_udiv, ha, hb]

theorem urem_ok {env : Env} {a b : Q} {x y : Nat} (ha : EvN env a x) (hb : EvN env b y) : EvN env (md a b) (x % y) := by
  unfold EvN at ha hb
  show (a.eval env % b.eval env).toNat = _
  rw [BitVec.toNat_umod, ha, hb]

/-- The rounds one after the other. -/
theorem slices_run {P : Par} {m N n : Nat} {F : Nat → W32} {xs : List Arg} (hk : P.kind = .slices (4 * m))
    (hi : (initVars 0 P.params xs []).2 = true) (hN : EvN (P.vars0 xs) P.count N) (hz : N * (4 * m) < 2 ^ 63)
    (hm : 0 < m) (hx : P.idx ≠ 0) (ha : (Ty.i64, 0) ∉ P.elem.assigned)
    (r0 : ((P.vars0 xs).get (.i64, 0)).toNat = n)
    (hs : ∀ k t, k < N → t.ok = true → (t.bufs.get 0).size = N * m * 4 → rg t 0 = n → rg t P.idx = k →
      (∀ x, k * m ≤ x → rd .i32 (t.bufs.get 0) x = 0) →
      (P.elem.exec (inputBuf xs) t).ok = true ∧ Wrote F (k * m) m t (P.elem.exec (inputBuf xs) t)) :
    P.seq.inBounds xs = true ∧ P.Splittable xs ∧ P.seq.outSize xs = BitVec.ofNat 64 (N * m * 4) ∧
      ∃ B, P.seq.denote xs = .buf B ∧ B.size = N * m * 4 ∧ ∀ x, x < N * m → rd .i32 B x = F x := by
  have hz' : N * (4 * m) = N * m * 4 := by rw [Nat.mul_comm 4 m, Nat.mul_assoc]
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
  have hp : P.seq.params = P.params := by unfold Par.seq; rw [hk]
  have hb : P.seq.body = .for_ P.idx (lit64 0) P.count (lit64 1) P.elem := by unfold Par.seq; rw [hk]
  have ho : P.seq.out = .into (.bin .mul P.count (.lit (BitVec.ofNat 64 (4 * m)))) := by
    unfold Par.seq; rw [hk]; rfl
  have hr : P.rounds xs = N := hN
  have hsz : P.seq.outSize xs = BitVec.ofNat 64 (N * m * 4) := by
    rw [Par.seq_outSize, Par.total, hk, hr]; exact congrArg _ hz'
  have hse : (Exp.eval (initVars 0 P.seq.params xs []).1 (.bin .mul P.count (.lit (BitVec.ofNat 64 (4 * m))))).toNat =
      N * m * 4 := by
    have : P.seq.outSize xs = Exp.eval (initVars 0 P.seq.params xs []).1 (.bin .mul P.count (.lit (BitVec.ofNat 64 (4 * m)))) := by
      unfold K.outSize; rw [ho]
    rw [← this, hsz]; exact ofNat_toNat (by omega)
  obtain ⟨b0, ok0⟩ := Hist.start_into (k := P.seq) (xs := xs) (z := N * m * 4) ho (by rw [hp]; exact hi) (by omega) hse
  have v0 : (P.seq.start xs).vars = P.vars0 xs := by
    unfold K.start; rw [ho, hp]; rfl
  have key : (P.seq.body.exec (inputBuf xs) (P.seq.start xs)).ok = true ∧
      ∀ x, rd .i32 ((P.seq.body.exec (inputBuf xs) (P.seq.start xs)).bufs.get 0) x = if x < N * m then F x else 0 := by
    have hz1 : ((P.seq.start xs).bufs.get 0).size = N * m * 4 := by rw [b0, size_zeros]
    have r0' : rg (P.seq.start xs) 0 = n := by unfold rg; rw [v0]; exact r0
    have hN' : EvN (P.seq.start xs).vars P.count N := by rw [v0]; exact hN
    have hrd : ∀ x, rd .i32 ((P.seq.start xs).bufs.get 0) x = 0 := fun x => by rw [b0]; exact rd_zeros _ _
    rw [hb]
    generalize P.seq.start xs = s at ok0 hz1 r0' hN' hrd ⊢
    have := for_rule (inp := inputBuf xs) (x := P.idx) (lo := lit64 0) (hi := P.count) (step := lit64 1) (s := s)
      (body := P.elem) (fun k t => ∀ x, rd .i32 (t.bufs.get 0) x = if x < k * m then F x else 0)
      (.lit 0 (by omega)) hN' (.lit 1 (by omega)) (by omega) (by omega) ok0 (fun _ _ _ h => h)
      (fun x => by rw [ite_eq_right (by omega)]; exact hrd x) ?_
    · rw [trip_one] at this; exact this
    · intro k t hk' T ht A h
      rw [Nat.zero_add, Nat.mul_one] at hk' h
      obtain ⟨h1, h2⟩ := hs k t hk' ht ((A.size 0).trans hz1)
        ((congrArg BitVec.toNat (A.vars _ (fun e => hx (Prod.mk.inj e).2.symm) ha)).trans r0') h
        (fun x hx => by rw [T, ite_eq_right (by omega)])
      refine ⟨h1, fun x => ?_⟩
      rw [h2, T, Nat.succ_mul]
      by_cases c : x < k * m
      · rw [ite_eq_right (by omega), ite_eq_left c, ite_eq_left (by omega)]
      · by_cases c' : x < k * m + m
        · rw [ite_eq_left (by omega), ite_eq_left c']
        · rw [ite_eq_right (by omega), ite_eq_right c, ite_eq_right c']
  obtain ⟨j1, j2⟩ := Hist.into_result (k := P.seq) (xs := xs) ho ⟨key.1, rfl⟩
  refine ⟨j1, ?_, hsz, _, j2, ?_, fun x hx => (key.2 x).trans (ite_eq_left hx)⟩
  · unfold Par.Splittable; rw [hk, hr]; exact hz
  · rw [exec_size, b0, size_zeros]

/-! ## Panels of `b` -/

/-- Word `x` of the packed `b`: row `x / 32 % n` of panel `x / 32 / n`. -/
def FB (n : Nat) (f : Nat → W32) (x : Nat) : W32 := f ((x / 32 % n) * n + ((x / 32 / n) * 32 + x % 32))

theorem FB_at (n : Nat) (f : Nat → W32) {k l : Nat} (h : l < 32) :
    FB n f (k * 32 + l) = f ((k % n) * n + ((k / n) * 32 + l)) := by
  unfold FB; rw [show (k * 32 + l) / 32 = k by omega, show (k * 32 + l) % 32 = l by omega]

/-- Quotient and remainder of a round. -/
theorem div_facts {k a n : Nat} (h : k < a * n) : k / n < a ∧ k % n < n := by
  have h0 : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h; omega
  exact ⟨(Nat.div_lt_iff_lt_mul h0).2 h, Nat.mod_lt _ h0⟩

theorem packB_round {inp : Nat → ByteArray} {s : St} {n k : Nat} {f : Nat → W32} (I : In inp 2 (n * n) f)
    (hn : n < 2 ^ 20) (hk : k < n / 32 * n) (ok : s.ok = true) (z : (s.bufs.get 0).size = n / 32 * n * 32 * 4)
    (r0 : rg s 0 = n) (r5 : rg s 5 = k) :
    (packBS.exec inp s).ok = true ∧ Wrote (FB n f) (k * 32) 32 s (packBS.exec inp s) := by
  obtain ⟨d1, d2⟩ := div_facts hk
  have hin := idx_lt (p := k % n) (k := n - 1) (ld := n) d2 (by omega)
  have b1 : n / 32 * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have e1 := set_ok (inp := inp) (s := s) (i := 14) (udiv_ok (a := q 5) (b := q 0) r5 r0)
  let s1 := (Stmt.set .i64 14 (dv (q 5) (q 0))).exec inp s
  have e2 := set_ok (inp := inp) (s := s1) (i := 15) (urem_ok (a := q 5) (b := q 0) ((e1.2 5 (by decide)).trans r5) ((e1.2 0 (by decide)).trans r0))
  rw [packBS, exec_append]
  have g : ∃ t, (block [.set .i64 14 (dv (q 5) (q 0)), .set .i64 15 (md (q 5) (q 0))]).exec inp s = t ∧ t.ok = true ∧
      t.bufs = s.bufs ∧ rg t 14 = k / n ∧ rg t 15 = k % n ∧ rg t 0 = n ∧ rg t 5 = k :=
    ⟨_, rfl, ok, rfl, (e2.2 14 (by decide)).trans e1.1, e2.1, (e2.2 0 (by decide)).trans ((e1.2 0 (by decide)).trans r0),
      (e2.2 5 (by decide)).trans ((e1.2 5 (by decide)).trans r5)⟩
  obtain ⟨t0, e, o0, bf0, r14, r15, r0', r5'⟩ := g
  rw [e]
  clear e e1 e2 s1
  have key := range_rule (inp := inp) (s := t0) (f := fun h =>
      slots16 2 ((q 15 * q 0 + q 14 * c 32 + c (16 * h)) * c 8) (50 + 2 * h) ++
      [.vstore 16 .i32 0 (q 5 * c 128 + c (64 * h)) (unbox16 (50 + 2 * h))])
    (fun h t => (t.ok = true ∧ (t.bufs.get 0).size = n / 32 * n * 32 * 4 ∧ ∀ i, rg t i = rg t0 i) ∧
      Wrote (FB n f) (k * 32) (16 * h) s t) 2
    ⟨⟨o0, by rw [bf0]; exact z, fun _ => rfl⟩, Wrote.none bf0⟩ ?_
  · exact ⟨key.1.1, key.2⟩
  · intro h t hh ⟨⟨t1, t2, t3⟩, t4⟩
    have ea : ∀ u, (∀ i, rg u i = rg t0 i) →
        EvN u.vars ((q 15 * q 0 + q 14 * c 32 + c (16 * h)) * c 8) (((k % n) * n + ((k / n) * 32 + 16 * h)) * 8) ∧
        EvN u.vars ((q 15 * q 0 + q 14 * c 32 + c (16 * h)) * c 8 + c 64) (((k % n) * n + ((k / n) * 32 + 16 * h) + 8) * 8) ∧
        EvN u.vars (q 5 * c 128 + c (64 * h)) ((k * 32 + 16 * h) * 4) := by
      intro u hu
      have r0 := (hu 0).trans r0'; have r5 := (hu 5).trans r5'
      have r14 := (hu 14).trans r14; have r15 := (hu 15).trans r15
      generalize k / n = p at *
      generalize k % n = κ at *
      have b5 : EvN u.vars (q 5) k := r5
      have : h = 0 ∨ h = 1 := by omega
      rcases this with rfl | rfl <;>
        exact ⟨by ev [r0, r14, r15], by ev [r0, r14, r15],
          ((b5.mul (.lit 128 (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)).to (by omega)⟩
    obtain ⟨u1, u2⟩ := slots16_ok (s := t) (t := 50 + 2 * h) I (ea t t3).1
      (fun u hu => (ea u fun i => (hu.rg i).trans (t3 i)).2.1) (by omega)
    rw [exec_append]
    generalize (block (slots16 2 ((q 15 * q 0 + q 14 * c 32 + c (16 * h)) * c 8) (50 + 2 * h))).exec inp t = u at u1 u2 ⊢
    have hz' : (k * 32 + 16 * h + 16) * 4 ≤ (u.bufs.get 0).size := by rw [u1.bufs, t2]; omega
    have e := exec_vstore (inp := inp) (ea u fun i => (u1.rg i).trans (t3 i)).2.2 u2 hz'
    rw [exec_block_cons, e]
    refine ⟨⟨u1.ok.trans t1, ?_, fun i => (u1.rg i).trans (t3 i)⟩, ?_⟩
    · show ((putV u 0 _ _).bufs.get 0).size = _
      rw [size_putV hz', u1.bufs, t2]
    · refine t4.step (d := 16) (g := fun l => f (k % n * n + (k / n * 32 + 16 * h) + l)) (fun x => ?_) fun l hl => ?_
      · show rd .i32 ((putV u 0 _ _).bufs.get 0) x = _
        rw [rd_putV hz', u1.bufs]
        rfl
      · rw [show k * 32 + Nat.mul 16 h + l = k * 32 + (16 * h + l) from Nat.add_assoc .., FB_at n f (by omega)]
        exact congrArg f (by omega)

/-! ## Strips of `a` -/

/-- Word `x` of the packed `a`: column `x / 8 % n` of strip `x / 8 / n`. -/
def FA (n : Nat) (f : Nat → W32) (x : Nat) : W32 := f (((x / 8 / n) * 8 + x % 8) * n + x / 8 % n)

theorem FA_at (n : Nat) (f : Nat → W32) {k l : Nat} (h : l < 8) :
    FA n f (k * 8 + l) = f (((k / n) * 8 + l) * n + k % n) := by
  unfold FA; rw [show (k * 8 + l) / 8 = k by omega, show (k * 8 + l) % 8 = l by omega]

theorem packA_round {inp : Nat → ByteArray} {s : St} {n k : Nat} {f : Nat → W32} (I : In inp 1 (n * n) f)
    (hn : n < 2 ^ 20) (hk : k < n / 8 * n) (ok : s.ok = true) (z : (s.bufs.get 0).size = n / 8 * n * 8 * 4)
    (r0 : rg s 0 = n) (r6 : rg s 6 = k) :
    (packAS.exec inp s).ok = true ∧ Wrote (FA n f) (k * 8) 8 s (packAS.exec inp s) := by
  obtain ⟨d1, d2⟩ := div_facts hk
  have b1 : n / 8 * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have e1 := set_ok (inp := inp) (s := s) (i := 14) (udiv_ok (a := q 6) (b := q 0) r6 r0)
  let s1 := (Stmt.set .i64 14 (dv (q 6) (q 0))).exec inp s
  have e2 := set_ok (inp := inp) (s := s1) (i := 15) (urem_ok (a := q 6) (b := q 0) ((e1.2 6 (by decide)).trans r6) ((e1.2 0 (by decide)).trans r0))
  rw [packAS, exec_append]
  have g : ∃ t, (block [.set .i64 14 (dv (q 6) (q 0)), .set .i64 15 (md (q 6) (q 0))]).exec inp s = t ∧ t.ok = true ∧
      t.bufs = s.bufs ∧ rg t 14 = k / n ∧ rg t 15 = k % n ∧ rg t 0 = n ∧ rg t 6 = k :=
    ⟨_, rfl, ok, rfl, (e2.2 14 (by decide)).trans e1.1, e2.1, (e2.2 0 (by decide)).trans ((e1.2 0 (by decide)).trans r0),
      (e2.2 6 (by decide)).trans ((e1.2 6 (by decide)).trans r6)⟩
  obtain ⟨t0, e, o0, bf0, r14, r15, r0', r6'⟩ := g
  rw [e]
  clear e e1 e2 s1
  have key := range_rule (inp := inp) (s := t0) (f := fun y =>
      [.load .i64 19 (.inp 1) (((q 14 * c 8 + c y) * q 0 + q 15) * c 8), .store .i32 0 (q 6 * c 32 + c (4 * y)) unbox1])
    (fun y t => (t.ok = true ∧ (t.bufs.get 0).size = n / 8 * n * 8 * 4 ∧ ∀ i, i ≠ 19 → rg t i = rg t0 i) ∧
      Wrote (FA n f) (k * 8) y s t) 8
    ⟨⟨o0, by rw [bf0]; exact z, fun _ _ => rfl⟩, Wrote.none bf0⟩ ?_
  · exact ⟨key.1.1, key.2⟩
  · intro y t hy ⟨⟨t1, t2, t3⟩, t4⟩
    have ea : ∀ u, (∀ i, i ≠ 19 → rg u i = rg t0 i) →
        EvN u.vars (((q 14 * c 8 + c y) * q 0 + q 15) * c 8) ((((k / n) * 8 + y) * n + k % n) * 8) ∧
        EvN u.vars (q 6 * c 32 + c (4 * y)) ((k * 8 + y) * 4) := by
      intro u hu
      have r0 := (hu 0 (by decide)).trans r0'; have r6 := (hu 6 (by decide)).trans r6'
      have r14 := (hu 14 (by decide)).trans r14; have r15 := (hu 15 (by decide)).trans r15
      have b6 : EvN u.vars (q 6) k := r6
      have b14 : EvN u.vars (q 14) (k / n) := r14
      have b15 : EvN u.vars (q 15) (k % n) := r15
      have b0 : EvN u.vars (q 0) n := r0
      have hq := idx_lt (p := k / n * 8 + y) (k := k % n) (P := n) (ld := n) (by omega) d2
      have hnn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
      exact ⟨((((b14.mul (.lit 8 (by omega)) (by omega)).add (.lit y (by omega)) (by omega)).mul b0 (by omega)).add b15
          (by omega)).mul (.lit 8 (by omega)) (by omega),
        ((b6.mul (.lit 32 (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)).to (by omega)⟩
    have hq := idx_lt (p := k / n * 8 + y) (k := k % n) (P := n) (ld := n) (by omega) d2
    obtain ⟨a, b⟩ := copy_ok (s := t) (b := 0) I (ea t t3).1 hq
      (fun u hu => (ea u fun i hi => (hu i hi).trans (t3 i hi)).2) (by rw [t2]; omega)
    refine ⟨⟨a.trans t1, (exec_size _ _ _ _).trans t2, fun i hi => ?_⟩, t4.step (d := 1) (g := fun _ => f ((k / n * 8 + y) * n + k % n)) (fun x => ?_) fun l hl => ?_⟩
    · refine (congrArg BitVec.toNat (exec_vars inp _ ?_ t)).trans (t3 i hi)
      simp [Stmt.assigned, block, hi]
    · rw [b]
      by_cases e : x = k * 8 + y
      · rw [ite_eq_left e, ite_eq_left (by omega)]
      · rw [ite_eq_right e, ite_eq_right (by omega)]
    · obtain rfl : l = 0 := by omega
      rw [Nat.add_zero, FA_at n f hy]

end LeanNative.Loop.E3
