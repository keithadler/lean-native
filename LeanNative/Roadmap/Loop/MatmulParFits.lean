import LeanNative.Roadmap.Loop.MatmulParTile
import LeanNative.Roadmap.Loop.WrapPipe

/-! # The matrix product on several threads: the slots, and all four phases -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop
open LeanNative.Loop.Walsh (slots size_slots rd_slots)

theorem half_shift (v : Nat → W32) (x l : Nat) : half (fun l => v (x + l)) l = half v (2 * x + l) := by
  unfold half
  rw [show (2 * x + l) % 2 = l % 2 by omega, show (2 * x + l) / 2 = x + l / 2 by omega]

/-- The two vectors of a round: 32 words from place `o` of the third block go to the round's 64 words. -/
theorem boxes_write {inp : Nat → ByteArray} {s s3 : St} {k o S : Nat} {v : Nat → W32} (o3 : s3.ok = true)
    (f3 : s3.bufs = s.bufs) (z : (s.bufs.get 0).size = S) (hS : (k * 64 + 64) * 4 ≤ S) (hS' : S < 2 ^ 63)
    (r30 : rg s3 30 = o * 4) (r8 : rg s3 8 = k) (hlt : (o + 32) * 4 ≤ (inp 5).size) (ho : o * 4 < 2 ^ 62)
    (hread : ∀ l, l < 32 → rd .i32 (inp 5) (o + l) = v (k * 32 + l)) :
    ((block ((List.range 2).flatMap fun h =>
      [.vload 16 .i32 58 (.inp 5) (q 30 + c (64 * h)),
       .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h)) (box8 58 0),
       .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h + 64)) (box8 58 8)])).exec inp s3).ok = true ∧
    Wrote (half v) (k * 64) 64 s ((block ((List.range 2).flatMap fun h =>
      [.vload 16 .i32 58 (.inp 5) (q 30 + c (64 * h)),
       .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h)) (box8 58 0),
       .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h + 64)) (box8 58 8)])).exec inp s3) := by
  have num : ∀ h, h < 2 → (k * 64 + 32 * h + 16) * 4 ≤ S ∧ (k * 64 + 32 * h + 16 + 16) * 4 ≤ S ∧
      (o + 16 * h + 16) * 4 ≤ (inp 5).size := by
    clear z f3 r30 r8 hread o3; intro h hh; omega
  have ar : ∀ h l, 2 * (k * 32 + 16 * h) + (2 * 0 + l) = k * 64 + 32 * h + l ∧
      2 * (k * 32 + 16 * h) + (2 * 8 + l) = k * 64 + (32 * h + 16) + l := by
    clear z f3 r30 r8 hread o3; intro h l; omega
  have ea : ∀ h, h < 2 → ∀ u, (∀ i, rg u i = rg s3 i) → EvN u.vars (q 30 + c (64 * h)) ((o + 16 * h) * 4) ∧
      EvN u.vars (q 8 * c 256 + c (128 * h)) ((k * 64 + 32 * h) * 4) ∧
      EvN u.vars (q 8 * c 256 + c (128 * h + 64)) ((k * 64 + 32 * h + 16) * 4) := by
    clear z f3 hread o3
    intro h hh u hu
    have b30 : EvN u.vars (q 30) (o * 4) := (hu 30).trans r30
    have b8 : EvN u.vars (q 8) k := (hu 8).trans r8
    clear r30 r8 hu
    exact ⟨(b30.add (.lit _ (by omega)) (by omega)).to (by omega),
      ((b8.mul (.lit 256 (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)).to (by omega),
      ((b8.mul (.lit 256 (by omega)) (by omega)).add (.lit _ (by omega)) (by omega)).to (by omega)⟩
  have key := range_rule (inp := inp) (s := s3) (f := fun h =>
      [.vload 16 .i32 58 (.inp 5) (q 30 + c (64 * h)),
       .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h)) (box8 58 0),
       .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h + 64)) (box8 58 8)])
    (fun h t => (t.ok = true ∧ (t.bufs.get 0).size = S ∧ ∀ i, rg t i = rg s3 i) ∧
      Wrote (half v) (k * 64) (32 * h) s t) 2
    ⟨⟨o3, by rw [f3]; exact z, fun _ => rfl⟩, Wrote.none f3⟩ ?_
  · exact ⟨key.1.1, key.2⟩
  · intro h t hh ⟨⟨t1, t2, t3⟩, t4⟩
    have ea := ea h hh
    have ⟨ax, ay, az⟩ := num h hh
    have e1 := exec_vload (inp := inp) (s := t) (x := 58) (src := .inp 5) (ea t t3).1
      az
    let f := fun l => v (k * 32 + 16 * h + l)
    have e1' : (Stmt.vload 16 .i32 58 (.inp 5) (q 30 + c (64 * h))).exec inp t = t.setVar (.vec 16 .i32, 58) (L16 f) :=
      e1.trans (congrArg (t.setVar _) (L16_congr fun l hl => by
        show rd .i32 (inp 5) _ = v _
        rw [Nat.add_assoc, hread _ (by omega), Nat.add_assoc]))
    rw [exec_block_cons, exec_block_cons, exec_block_cons, e1']
    have S1 : Same t (t.setVar (.vec 16 .i32, 58) (L16 f)) := Same.vec _ _ _
    have x1 : (w 58).eval (t.setVar (.vec 16 .i32, 58) (L16 f)).vars = L16 f := vg_same _ _ _
    generalize t.setVar (.vec 16 .i32, 58) (L16 f) = u at S1 x1 ⊢
    have y1 : (k * 64 + 32 * h + 16) * 4 ≤ (u.bufs.get 0).size := by rw [S1.sz, t2]; exact ax
    have e2 := exec_vstore (inp := inp) (ea u fun i => (S1.rg i).trans (t3 i)).2.1 (box8_ok (Or.inl rfl) x1) y1
    rw [e2]
    have o2 : (putV u 0 (k * 64 + 32 * h) fun l => half f (2 * 0 + l)).ok = true := S1.ok.trans t1
    have x2 : (w 58).eval (putV u 0 (k * 64 + 32 * h) fun l => half f (2 * 0 + l)).vars = L16 f := x1
    have v2 : ∀ x, rg (putV u 0 (k * 64 + 32 * h) fun l => half f (2 * 0 + l)) x = rg s3 x :=
      fun x => (S1.rg x).trans (t3 x)
    have w2 := (size_putV (c := 0) y1 (f := fun l => half f (2 * 0 + l))).trans ((S1.sz 0).trans t2)
    have T2 : Wrote (half v) (k * 64) (32 * h + 16) s (putV u 0 (k * 64 + 32 * h) fun l => half f (2 * 0 + l)) :=
      t4.step (d := 16) (g := fun l => half f (2 * 0 + l)) (fun y => by rw [rd_putV y1, S1.bufs]) fun l _ => by
        rw [half_shift]; exact congrArg (half v) (ar h l).1
    generalize (putV u 0 (k * 64 + 32 * h) fun l => half f (2 * 0 + l)) = u2 at o2 x2 v2 w2 T2 ⊢
    have y2 : (k * 64 + 32 * h + 16 + 16) * 4 ≤ (u2.bufs.get 0).size := by rw [w2]; exact ay
    have e3 := exec_vstore (inp := inp) (ea u2 v2).2.2 (box8_ok (Or.inr rfl) x2) y2
    rw [e3]
    refine ⟨⟨o2, (size_putV y2).trans w2, v2⟩, ?_⟩
    exact T2.step (d := 16) (g := fun l => half f (2 * 8 + l)) (fun y => rd_putV y2 y) fun l _ => by
      rw [half_shift]; exact congrArg (half v) (ar h l).2

/-- Round `k` of the last phase. -/
theorem boxes_round {inp : Nat → ByteArray} {s : St} {n N k : Nat} {fa fb v : Nat → W32} (hN : n = N * 128)
    (hn : n < 2 ^ 20) (hk : k < n * (n / 32)) (Ic : Words inp 5 (N * N * 16384) (FC n N fa fb))
    (hv : ∀ i j, i < n → j < n → v (i * n + j) = dot fa fb n i j n)
    (ok : s.ok = true) (z : (s.bufs.get 0).size = n * (n / 32) * 64 * 4) (r0 : rg s 0 = n) (r8 : rg s 8 = k) :
    (boxesS.exec inp s).ok = true ∧ Wrote (half v) (k * 64) 64 s (boxesS.exec inp s) := by
  obtain ⟨d1, d2⟩ := div_facts hk
  have hkP : k / (n / 32) * (n / 32) + k % (n / 32) = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have n32 : n / 32 = N * 4 := by omega
  have kS : (k * 64 + 64) * 4 ≤ n * (n / 32) * 64 * 4 := by omega
  have b1 : n * (n / 32) ≤ 2 ^ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) (by omega)
  have ed : ∀ u, rg u 0 = n → ∀ d x, d < 2 ^ 64 → n / d = x → EvN u.vars (dv (q 0) (c d)) x := fun u r d x hd h =>
    (udiv_ok (a := q 0) (b := c d) r (.lit d hd)).to h
  have R0 : Regs s [0, 8] [n, k] := by simp only [Regs, List.map, r0, r8]
  have R1 := R0.set (inp := inp) (i := 14) (udiv_ok (a := q 8) r8 (ed s r0 32 _ (by omega) rfl)) (by decide)
  rw [boxesS, exec_append, exec_block_cons, exec_block_cons]
  have o1 : ((Stmt.set .i64 14 (dv (q 8) (dv (q 0) (c 32)))).exec inp s).ok = true := ok
  have f1 : ((Stmt.set .i64 14 (dv (q 8) (dv (q 0) (c 32)))).exec inp s).bufs = s.bufs := rfl
  generalize (Stmt.set .i64 14 (dv (q 8) (dv (q 0) (c 32)))).exec inp s = s1 at R1 o1 f1 ⊢
  have R2 := R1
  simp only [Regs, List.map, List.cons.injEq, and_true] at R2
  have R3 := R1.set (inp := inp) (i := 15) (urem_ok (a := q 8) R2.2.2 (ed s1 R2.2.1 32 _ (by omega) rfl)) (by decide)
  have o2 : ((Stmt.set .i64 15 (md (q 8) (dv (q 0) (c 32)))).exec inp s1).ok = true := o1
  have f2 : ((Stmt.set .i64 15 (md (q 8) (dv (q 0) (c 32)))).exec inp s1).bufs = s.bufs := f1
  generalize (Stmt.set .i64 15 (md (q 8) (dv (q 0) (c 32)))).exec inp s1 = s2 at R3 o2 f2 ⊢
  clear R1 R2 R0 o1 f1 r0 r8 s1
  have R0 := R3
  simp only [Regs, List.map, List.cons.injEq, and_true] at R0
  obtain ⟨r15, r14, r0, r8⟩ := R0
  generalize hi : k / (n / 32) = i at d1 hkP r14 R3
  generalize hp : k % (n / 32) = p at d2 hkP r15 R3
  have b14 : EvN s2.vars (q 14) i := r14
  have b15 : EvN s2.vars (q 15) p := r15
  have g1 : p / 4 < N := by omega
  have g2 : i / 128 < N := by omega
  have gN := idx_lt g1 g2
  have hNN : N * N ≤ 2 ^ 13 * 2 ^ 13 := Nat.mul_le_mul (by omega) (by omega)
  have l4 : ∀ {e : Env} (m : Nat), m < 2 ^ 64 → EvN e (c m) m := fun m h => .lit m h
  have R4 := R3.set (inp := inp) (i := 30)
    (e := (dv (q 15) (c 4) * dv (q 0) (c 128) + dv (q 14) (c 128)) * c 65536 + md (q 14) (c 128) * c 512 + md (q 15) (c 4) * c 128)
    (x := ((p / 4 * N + i / 128) * 16384 + (i % 128 * 128 + p % 4 * 32)) * 4)
    (((((((udiv_ok b15 (l4 4 (by omega))).mul (ed s2 r0 128 N (by omega) (by omega)) (by omega)).add
      (udiv_ok b14 (l4 128 (by omega))) (by omega)).mul (l4 65536 (by omega)) (by omega)).add
        ((urem_ok b14 (l4 128 (by omega))).mul (l4 512 (by omega)) (by omega)) (by omega)).add
        ((urem_ok b15 (l4 4 (by omega))).mul (l4 128 (by omega)) (by omega)) (by omega)).to (by omega)) (by decide)
  rw [exec_block_cons]
  have o3 : ((Stmt.set .i64 30 ((dv (q 15) (c 4) * dv (q 0) (c 128) + dv (q 14) (c 128)) * c 65536 +
    md (q 14) (c 128) * c 512 + md (q 15) (c 4) * c 128)).exec inp s2).ok = true := o2
  have f3 : ((Stmt.set .i64 30 ((dv (q 15) (c 4) * dv (q 0) (c 128) + dv (q 14) (c 128)) * c 65536 +
    md (q 14) (c 128) * c 512 + md (q 15) (c 4) * c 128)).exec inp s2).bufs = s.bufs := f2
  generalize (Stmt.set .i64 30 ((dv (q 15) (c 4) * dv (q 0) (c 128) + dv (q 14) (c 128)) * c 65536 +
    md (q 14) (c 128) * c 512 + md (q 15) (c 4) * c 128)).exec inp s2 = s3 at R4 o3 f3 ⊢
  rw [show (block []).exec inp s3 = s3 from rfl]
  clear b14 b15 r0 r8 r14 r15 R3 o2 f2 ed l4 s2
  simp only [Regs, List.map, List.cons.injEq, and_true] at R4
  obtain ⟨r30, _, _, _, r8⟩ := R4
  have gmod : (p / 4 * N + i / 128) % N = i / 128 ∧ (p / 4 * N + i / 128) / N = p / 4 :=
    ⟨by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt g2],
     by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt g2, Nat.add_zero]⟩
  -- the words of the third phase that belong to this round
  have hread : ∀ l, l < 32 → rd .i32 (inp 5) ((p / 4 * N + i / 128) * 16384 + (i % 128 * 128 + p % 4 * 32) + l) =
      v (k * 32 + l) := by
    intro l hl
    rw [show (p / 4 * N + i / 128) * 16384 + (i % 128 * 128 + p % 4 * 32) + l =
      (p / 4 * N + i / 128) * 16384 + (i % 128 * 128 + (p % 4 * 32 + l)) by omega]
    rw [Ic.word _ (by omega), FC_at n N fa fb (by omega) (by omega), gmod.1, gmod.2,
      show i / 128 * 128 + i % 128 = i by omega, ← hv i _ d1 (by omega)]
    have e : k * 32 = i * n + p * 32 := by
      rw [← hkP, Nat.add_mul, Nat.mul_assoc, show n / 32 * 32 = n by omega]
    exact congrArg v (by omega)
  have sc := Ic.size
  have hlt : (p / 4 * N + i / 128) * 16384 + (i % 128 * 128 + p % 4 * 32) + 32 ≤ N * N * 16384 := by omega
  obtain ⟨o, r30, hread, hlt⟩ : ∃ o, rg s3 30 = o * 4 ∧
      (∀ l, l < 32 → rd .i32 (inp 5) (o + l) = v (k * 32 + l)) ∧ o + 32 ≤ N * N * 16384 := ⟨_, r30, hread, hlt⟩
  clear hi hp d1 d2 hkP gmod g1 g2 gN hv Ic
  exact boxes_write o3 f3 z kS (by omega) r30 r8 (by omega) (by omega) hread

/-! ## The phases -/

theorem ofNat_pos {z : Nat} (h0 : 0 < z) (h : z < 2 ^ 63) :
    0 < (BitVec.ofNat 64 z).toNat ∧ (BitVec.ofNat 64 z).toNat < 2 ^ 63 := by
  rw [ofNat_toNat (by omega)]; exact ⟨h0, h⟩

/-- **The obligation of the stage**, for every number of chunks. -/
theorem matmul_fits (W : Nat) {n : Nat} {a b : Array UInt32} (hn : n < 2 ^ 20) (ha : a.size = n * n) (hb : b.size = n * n) :
    matmulS.Fits W [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)] := by
  obtain ⟨h1, h2, _⟩ := matmulK_correct hn ha hb
  refine ⟨h1, fun ht => ?_⟩
  have e0 : (BitVec.ofNat 64 n).toNat = n := ofNat_toNat (by omega)
  obtain ⟨n0, n128⟩ : 0 < n ∧ n % 128 = 0 := by
    replace ht : truth ((Exp.bin .and_ (.cmp .ult (c (matmulPays W)) (q 0)) (.bin .and_ (.cmp .eq (md (q 0) (c 128)) (c 0))
      (.cmp .ult (q 0) (c (2 ^ 20))))).eval (initVars 0 matmulK.params [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)] []).1) = true := ht
    rw [truth_andE, truth_andE, Bool.and_eq_true, Bool.and_eq_true] at ht
    obtain ⟨t1, t2, _⟩ := ht
    have t1 : truth (BitVec.ofBool (decide ((BitVec.ofNat 64 (matmulPays W)).toNat < (BitVec.ofNat 64 n).toNat))) = true := t1
    have t2 : truth (BitVec.ofBool (BitVec.ofNat 64 n % 128#64 == 0#64)) = true := t2
    rw [truth_ofBool] at t1 t2
    have t2 := congrArg BitVec.toNat (eq_of_beq t2)
    rw [BitVec.toNat_umod, e0] at t2
    exact ⟨by have := of_decide_eq_true t1; omega, t2⟩
  clear ht
  obtain ⟨N, hN⟩ : ∃ N, n = N * 128 := ⟨n / 128, by omega⟩
  have hN0 : 0 < N := by omega
  have nn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have nn0 : 0 < n * n := Nat.mul_pos n0 n0
  have s32 : n / 32 * n * 32 = n * n := by rw [Nat.mul_right_comm]; congr 1; omega
  have s8 : n / 8 * n * 8 = n * n := by rw [Nat.mul_right_comm]; congr 1; omega
  have sN : N * N * 16384 = n * n := by
    rw [hN, Nat.mul_mul_mul_comm]
  have sD : n * (n / 32) * 64 * 4 = n * n * 8 := by
    rw [Nat.mul_assoc n, Nat.mul_assoc n, show n / 32 * 64 * 4 = n * 8 by omega, Nat.mul_assoc]
  have hz : matmulK.outSize [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)] = BitVec.ofNat 64 (n * n * 8) := by
    have r0 : rg (matmulK.start [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)]) 0 = n := e0
    have : EvN (matmulK.start [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)]).vars (q 0 * q 0 * c 8) (n * n * 8) := by
      ev [r0]
    refine BitVec.eq_of_toNat_eq (Eq.trans ?_ (ofNat_toNat (by omega)).symm)
    exact this
  -- panels
  obtain ⟨b1, b2, b3, B, b4, b5, b6⟩ := slices_run (P := packBP) (m := 32) (N := n / 32 * n) (n := n) (F := FB n (bitsOf b))
    (xs := [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)]) rfl rfl
    (by refine (udiv_ok (a := q 0) (b := c 32) ?_ (.lit 32 (by omega))).mul (b := q 0) ?_ (by omega) <;> exact e0)
    (by omega) (by omega) (by decide) (by decide +kernel) e0
    (fun k t hk ok z r0 r5 _ => packB_round (slots_in rfl hb) hn hk ok z r0 r5)
  refine ⟨b1, b2, b3 ▸ (ofNat_pos (by omega) (by omega)).1, b3 ▸ (ofNat_pos (by omega) (by omega)).2, B, b4, ?_⟩
  -- strips
  obtain ⟨a1, a2, a3, A, a4, a5, a6⟩ := slices_run (P := packAP) (m := 8) (N := n / 8 * n) (n := n) (F := FA n (bitsOf a))
    (xs := [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b), .bytes B]) rfl rfl
    (by refine (udiv_ok (a := q 0) (b := c 8) ?_ (.lit 8 (by omega))).mul (b := q 0) ?_ (by omega) <;> exact e0)
    (by omega) (by omega) (by decide) (by decide +kernel) e0
    (fun k t hk ok z r0 r6 _ => packA_round (slots_in rfl ha) hn hk ok z r0 r6)
  refine ⟨a1, a2, a3 ▸ (ofNat_pos (by omega) (by omega)).1, a3 ▸ (ofNat_pos (by omega) (by omega)).2, A, a4, ?_⟩
  -- blocks
  have eN : ∀ {e : Env}, EvN e (q 0) n → EvN e (dv (q 0) (c 128)) N := fun h =>
    (udiv_ok h (.lit 128 (by omega))).to (by omega)
  obtain ⟨c1, c2, c3, C, c4, c5, c6⟩ := slices_run (P := tilesP) (m := 16384) (N := N * N) (n := n)
    (F := FC n N (bitsOf a) (bitsOf b))
    (xs := [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b), .bytes B, .bytes A]) rfl rfl
    (by refine (eN ?_).mul (eN ?_) (by omega) <;> exact e0)
    (by omega) (by omega) (by decide) (by decide +kernel) e0
    (fun k t hk ok z r0 r7 h0 => tiles_round ⟨hN, hn, hk, ⟨b5, b6⟩, ⟨a5, a6⟩⟩ ok z r0 r7 h0)
  refine ⟨c1, c2, c3 ▸ (ofNat_pos (by omega) (by omega)).1, c3 ▸ (ofNat_pos (by omega) (by omega)).2, C, c4, ?_⟩
  -- slots
  obtain ⟨w1, w2⟩ := matmul_spec n a b
  obtain ⟨d1, d2, d3, D, d4, d5, d6⟩ := slices_run (P := boxesP) (m := 64) (N := n * (n / 32)) (n := n)
    (F := half (bitsOf (matmul n a b)))
    (xs := [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b), .bytes B, .bytes A, .bytes C]) rfl rfl
    (by refine EvN.mul (a := q 0) ?_ (udiv_ok (a := q 0) (b := c 32) ?_ (.lit 32 (by omega))) (by omega) <;> exact e0)
    (by omega) (by omega) (by decide) (by decide +kernel) e0
    (fun k t hk ok z r0 r8 _ => boxes_round hN hn hk ⟨c5, c6⟩ w2 ok z r0 r8)
  refine ⟨d1, d2, d3.trans ((congrArg (BitVec.ofNat 64) sD).trans hz.symm), d4.trans ?_⟩
  refine Eq.trans (congrArg Res.buf ?_) h2.symm
  refine eq_packW (by decide) (by rw [w1]; exact d5.trans sD) fun x hx => ?_
  have hx' : x < n * n := by omega
  exact rd_whole ((d6 _ (by omega)).trans (half_even _ x)) ((d6 _ (by omega)).trans (half_odd _ x))

end LeanNative.Loop.E3
