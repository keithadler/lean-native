import LeanNative.Roadmap.Loop.MatmulFew
import LeanNative.Roadmap.Loop.WalshProof

/-!
# `matmulK` computes the matrix product

`matmul` is the source function. The kernel `matmulK`, run on the slots of two arrays of `n * n` words,
gives the slots of `matmul n a b`, for all `n < 2 ^ 20`.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop
open LeanNative.Loop.Walsh (slots size_slots rd_slots)
open _root_.Walsh (val)

/-- The source function. -/
def matmul (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

/-! ## The source, entry by entry -/

theorem val_get! (a : Array UInt32) (i : Nat) : a[i]! = val a i := by
  rw [val, getElem!_def]; cases a[i]? <;> rfl

theorem val_push (a : Array UInt32) (x : UInt32) (i : Nat) :
    val (a.push x) i = if i = a.size then x else val a i := by
  unfold val; rw [Array.getElem?_push]; split <;> rfl

/-- The words of `a` as numbers of 32 bits. -/
def bitsOf (a : Array UInt32) (i : Nat) : W32 := (val a i).toBitVec

theorem fold_dot (n : Nat) (a b : Array UInt32) (i j : Nat) : ∀ m,
    (m.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) (0 : UInt32)).toBitVec =
      dot (bitsOf a) (bitsOf b) n i j m
  | 0 => rfl
  | m + 1 => by
    have e : (bitsOf b ((0 + m) * n + j) * bitsOf a (i * n + (0 + m)) : W32) =
        (val a (i * n + m) * val b (m * n + j)).toBitVec := by
      rw [Nat.zero_add]; exact BitVec.mul_comm (w := 32) _ _
    rw [Nat.fold_succ, val_get!, val_get!, UInt32.toBitVec_add, fold_dot n a b i j m, ← e]
    rfl

theorem fold_push (g : Nat → UInt32) (out : Array UInt32) : ∀ m,
    (m.fold (fun j _ o => o.push (g j)) out).size = out.size + m ∧
    (∀ x, x < out.size → val (m.fold (fun j _ o => o.push (g j)) out) x = val out x) ∧
    ∀ j, j < m → val (m.fold (fun j _ o => o.push (g j)) out) (out.size + j) = g j
  | 0 => ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨h1, h2, h3⟩ := fold_push g out m
    rw [Nat.fold_succ]
    refine ⟨by rw [Array.size_push, h1]; rfl, fun x hx => ?_, fun j hj => ?_⟩
    · rw [val_push, ite_eq_right (by omega)]; exact h2 x hx
    · rw [val_push, h1]
      by_cases e : j = m
      · rw [ite_eq_left (by omega), e]
      · rw [ite_eq_right (by omega)]; exact h3 j (by omega)

theorem fold_rows (g : Nat → Nat → UInt32) (n : Nat) (z : Array UInt32) (hz : z.size = 0) : ∀ m,
    (m.fold (fun i _ out => n.fold (fun j _ o => o.push (g i j)) out) z).size = m * n ∧
    ∀ i j, i < m → j < n → val (m.fold (fun i _ out => n.fold (fun j _ o => o.push (g i j)) out) z) (i * n + j) = g i j
  | 0 => ⟨by rw [Nat.zero_mul]; exact hz, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := fold_rows g n z hz m
    rw [Nat.fold_succ]
    generalize m.fold (fun i _ out => n.fold (fun j _ o => o.push (g i j)) out) z = out at h1 h2 ⊢
    obtain ⟨k1, k2, k3⟩ := fold_push (g m) out n
    refine ⟨by rw [k1, h1, Nat.succ_mul], fun i j hi hj => ?_⟩
    by_cases e : i = m
    · subst e; rw [← h1]; exact k3 j hj
    · have := Nat.mul_le_mul_right n (show i + 1 ≤ m by omega)
      rw [Nat.succ_mul] at this
      exact (k2 _ (by omega)).trans (h2 i j (by omega) hj)

theorem matmul_spec (n : Nat) (a b : Array UInt32) : (matmul n a b).size = n * n ∧
    ∀ i j, i < n → j < n → bitsOf (matmul n a b) (i * n + j) = dot (bitsOf a) (bitsOf b) n i j n := by
  obtain ⟨h1, h2⟩ := fold_rows (fun i j => n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0) n
    (Array.emptyWithCapacity (n * n)) rfl n
  exact ⟨h1, fun i j hi hj => (congrArg UInt32.toBitVec (h2 i j hi hj)).trans (fold_dot n a b i j n)⟩

theorem slots_in {inp : Nat → ByteArray} {j N : Nat} {a : Array UInt32} (h : inp j = slots a) (hs : a.size = N) :
    In inp j N (bitsOf a) :=
  ⟨by rw [h, size_slots, hs], fun r hr => by rw [h]; exact rd_slots a (by omega)⟩

/-! ## The kernel -/

theorem rd_zeros (n i : Nat) : rd .i32 (zeros n) i = 0 := by
  have : ∀ m k, readLE (zeros n) k m = 0 := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m ih => intro k; rw [readLE, ih, getB_zeros]; rfl
  unfold rd; rw [this]; rfl

/-- What the private buffers take. -/
def matmulNeed (n : Nat) : Nat :=
  let np := (n + 47) / 48 * 48
  let mp := (n + 5) / 6 * 6
  if n ≤ few then allocCost (np * n * 4) + allocCost (n * 24) + allocCost (np * 24)
  else allocCost (np * min 256 np * 4) + allocCost (min mp 96 * min 256 np * 4) + allocCost (mp * np * 4)

theorem dims {n : Nat} (hn : n < 2 ^ 20) :
    Dim n ((n + 47) / 48 * 48) ((n + 5) / 6 * 6) (min 256 ((n + 47) / 48 * 48)) (min ((n + 5) / 6 * 6) 96)
      ((n + 47) / 48) ((n + 5) / 6) :=
  ⟨hn, rfl, by omega, by omega, rfl, by omega, by omega, rfl, rfl⟩

theorem exec_alloc {inp : Nat → ByteArray} {s : St} {z : Q} {b : Nat} {t : Stmt} : (Stmt.alloc b z t).exec inp s =
    { t.exec inp (s.push b (z.eval s.vars).toNat) with
      bufs := (t.exec inp (s.push b (z.eval s.vars).toNat)).bufs.put b (s.bufs.get b) } := rfl

theorem push_vars (s : St) (b n : Nat) : (s.push b n).vars = s.vars := rfl

theorem push_used (s : St) (b n : Nat) : (s.push b n).used = s.used + allocCost n := rfl

theorem alloc3 {inp : Nat → ByteArray} {s t r : St} {z1 z2 z3 : Q} {b : Stmt} {n1 n2 n3 : Nat} (h1 : EvN s.vars z1 n1)
    (h2 : EvN s.vars z2 n2) (h3 : EvN s.vars z3 n3) (ha : b.allocs = false)
    (et : t = ((s.push 1 n1).push 2 n2).push 3 n3) (er : r = (Stmt.alloc 1 z1 (.alloc 2 z2 (.alloc 3 z3 b))).exec inp s) :
    r.ok = (b.exec inp t).ok ∧ r.bufs.get 0 = (b.exec inp t).bufs.get 0 ∧
      r.used = s.used + allocCost n1 + allocCost n2 + allocCost n3 := by
  unfold EvN at h1 h2 h3
  subst er
  rw [exec_alloc, exec_alloc, exec_alloc, push_vars, push_vars, push_vars, h1, h2, h3, ← et]
  refine ⟨by rfl, ?_, ?_⟩
  rotate_left
  · show (b.exec inp t).used = _
    rw [exec_used inp b ha, et, push_used, push_used, push_used]
  generalize b.exec inp t = u
  dsimp only
  rw [Bufs.get_put_ne _ _ (show 0 ≠ 1 by decide), Bufs.get_put_ne _ _ (show 0 ≠ 2 by decide),
    Bufs.get_put_ne _ _ (show 0 ≠ 3 by decide)]

theorem push_ne (s : St) {b k : Nat} (n : Nat) (h : k ≠ b) : (s.push b n).bufs.get k = s.bufs.get k :=
  Bufs.get_put_ne _ _ h
theorem rg_push (s : St) (b n i : Nat) : rg (s.push b n) i = rg s i := rfl
theorem push_same (s : St) (b n : Nat) : (s.push b n).bufs.get b = zeros n := Bufs.get_put_same _ _ _
theorem push_ok {s : St} {b n : Nat} (ok : s.ok = true) (h : n < 2 ^ 63) : (s.push b n).ok = true := by
  show (s.ok && decide (n < 2 ^ 63)) = true
  rw [ok, decide_eq_true h]; rfl

theorem push3 {s t : St} {n1 n2 n3 : Nat} (ok : s.ok = true) (h1 : n1 < 2 ^ 63) (h2 : n2 < 2 ^ 63) (h3 : n3 < 2 ^ 63)
    (e : t = ((s.push 1 n1).push 2 n2).push 3 n3) :
    t.ok = true ∧ t.bufs.get 0 = s.bufs.get 0 ∧ (t.bufs.get 1).size = n1 ∧ (t.bufs.get 2).size = n2 ∧
      t.bufs.get 3 = zeros n3 := by
  subst e
  refine ⟨push_ok (push_ok (push_ok ok h1) h2) h3, ?_, ?_, ?_, push_same _ _ _⟩
  · rw [push_ne _ _ (show 0 ≠ 3 by decide), push_ne _ _ (show 0 ≠ 2 by decide), push_ne _ _ (show 0 ≠ 1 by decide)]
  · rw [push_ne _ _ (show 1 ≠ 3 by decide), push_ne _ _ (show 1 ≠ 2 by decide), push_same, size_zeros]
  · rw [push_ne _ _ (show 2 ≠ 3 by decide), push_same, size_zeros]

theorem inner_ok {inp : Nat → ByteArray} {t : St} {n np mp ld C P M : Nat} {a b : Array UInt32} (D : Dim n np mp ld C P M)
    (Ia : In inp 1 (n * n) (bitsOf a)) (Ib : In inp 2 (n * n) (bitsOf b)) (Z : Room np mp ld C t)
    (ot : t.ok = true) (b0 : (t.bufs.get 0).size = n * n * 8) (t3 : t.bufs.get 3 = zeros (mp * np * 4))
    (R : Regs t [22, 11, 10, 0] [ld, mp, np, n]) :
    ((block [mulK, boxK]).exec inp t).ok = true ∧ ((block [mulK, boxK]).exec inp t).bufs.get 0 = slots (matmul n a b) := by
  simp only [Regs, List.map, List.cons.injEq, and_true] at R
  obtain ⟨r22, -, r10, r0⟩ := R
  obtain ⟨g1, g2⟩ := mulK_ok D Ia Ib Z (by simp only [Regs, List.map, r0, r10, r22]) ot
    (fun i j _ _ => by rw [t3]; exact rd_zeros _ _)
  obtain ⟨w1, w2⟩ := matmul_spec n a b
  have b0' : ((mulK.exec inp t).bufs.get 0).size = n * n * 8 := (exec_size _ _ _ _).trans b0
  have R' : Regs (mulK.exec inp t) [0, 10] [n, np] :=
    Regs.exec (s := t) (by simp only [Regs, List.map, r0, r10]) (by decide)
  have Z' := Z.exec inp mulK
  rw [exec_block_cons, exec_block_cons]
  generalize mulK.exec inp t = u at g1 g2 b0' R' Z' ⊢
  obtain ⟨f1, f2⟩ := boxK_ok (inp := inp) (v := bitsOf (matmul n a b)) D Z' b0' R' g1
    (fun i j hi hj => (g2 i j hi hj).trans (w2 i j hi hj).symm)
  have b1 : ((boxK.exec inp u).bufs.get 0).size = n * n * 8 := (exec_size _ _ _ _).trans b0'
  change (boxK.exec inp u).ok = true ∧ (boxK.exec inp u).bufs.get 0 = _
  generalize boxK.exec inp u = v at f1 f2 b1 ⊢
  exact ⟨f1, eq_packW (by decide) (by rw [w1]; exact b1) (fun i hi => f2 i (by omega))⟩

theorem matmulK_start {xs : List Arg} {n : Nat} {A B : ByteArray} (hn : n < 2 ^ 20)
    (h : xs = [.word .i64 (BitVec.ofNat 64 n), .bytes A, .bytes B]) :
    rg (matmulK.start xs) 0 = n ∧ ((matmulK.start xs).bufs.get 0).size = n * n * 8 ∧
      (matmulK.start xs).ok = true ∧ (matmulK.start xs).used = 0 := by
  have nn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  have r0 : rg (matmulK.start xs) 0 = n := by
    rw [h]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by show n < 2 ^ 64; omega))
  have e0 : ((q 0 * q 0 * c 8 : Q).eval (matmulK.start xs).vars).toNat = n * n * 8 := by
    have : EvN (matmulK.start xs).vars (q 0 * q 0 * c 8) (n * n * 8) := by ev [r0]
    exact this
  have b0 : ((matmulK.start xs).bufs.get 0).size = n * n * 8 := by
    refine Eq.trans ?_ e0
    exact (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans (size_zeros _)
  have o0 : (matmulK.start xs).ok = true := by
    have : (matmulK.start xs).ok = (true && decide (((q 0 * q 0 * c 8 : Q).eval (matmulK.start xs).vars).toNat < 2 ^ 63)) := by
      rw [h]; rfl
    rw [this, e0]; exact decide_eq_true (by omega)
  exact ⟨r0, b0, o0, rfl⟩

theorem sets_ok {inp : Nat → ByteArray} {s : St} {n : Nat} (hn : n < 2 ^ 20) (r0 : rg s 0 = n) (B : Stmt) :
    ∃ t, (block [.set .i64 10 (.bin .udiv (q 0 + c 47) (c 48) * c 48),
        .set .i64 11 (.bin .udiv (q 0 + c 5) (c 6) * c 6), .set .i64 22 (minQ (c 256) (q 10)), B]).exec inp s = B.exec inp t ∧
      t.ok = s.ok ∧ t.bufs = s.bufs ∧ t.used = s.used ∧
      Regs t [22, 11, 10, 0] [min 256 ((n + 47) / 48 * 48), (n + 5) / 6 * 6, (n + 47) / 48 * 48, n] := by
  have R0 : Regs s [0] [n] := by simp only [Regs, List.map, r0]
  have R1 := R0.set (inp := inp) (i := 10) (e := .bin .udiv (q 0 + c 47) (c 48) * c 48) (x := (n + 47) / 48 * 48)
    (by ev [r0]) (by decide)
  have r0 : rg _ 0 = n := (List.cons.inj (List.cons.inj R1).2).1
  have R2 := R1.set (inp := inp) (i := 11) (e := .bin .udiv (q 0 + c 5) (c 6) * c 6) (x := (n + 5) / 6 * 6)
    (by ev [r0]) (by decide)
  have r10 : rg _ 10 = _ := (List.cons.inj (List.cons.inj R2).2).1
  have R3 := R2.set (inp := inp) (i := 22) (e := minQ (c 256) (q 10)) (x := min 256 ((n + 47) / 48 * 48))
    (by ev [r10, nat_minQ, vb_minQ]) (by decide)
  exact ⟨_, rfl, rfl, rfl, rfl, R3⟩

theorem fewSets_ok {inp : Nat → ByteArray} {s : St} {n : Nat} (hn : n < 2 ^ 20) (r0 : rg s 0 = n) (B : Stmt) :
    ∃ t, (block [.set .i64 10 (.bin .udiv (q 0 + c 47) (c 48) * c 48), .set .i64 12 (c 0), .set .i64 13 (q 0),
        .set .i64 22 (q 0), .set .i64 34 (q 0 - .bin .urem (q 0) (c 16)), B]).exec inp s = B.exec inp t ∧
      t.ok = s.ok ∧ t.bufs = s.bufs ∧ t.used = s.used ∧
      Regs t [34, 22, 13, 12, 10, 0] [n - n % 16, n, n, 0, (n + 47) / 48 * 48, n] := by
  have R0 : Regs s [0] [n] := by simp only [Regs, List.map, r0]
  have R1 := R0.set (inp := inp) (i := 10) (e := .bin .udiv (q 0 + c 47) (c 48) * c 48) (x := (n + 47) / 48 * 48)
    (by ev [r0]) (by decide)
  have R2 := R1.set (inp := inp) (i := 12) (e := c 0) (x := 0) (.lit 0 (by omega)) (by decide)
  have r0 : rg _ 0 = n := (List.cons.inj (List.cons.inj (List.cons.inj R2).2).2).1
  have R3 := R2.set (inp := inp) (i := 13) (e := q 0) (x := n) (.var r0) (by decide)
  have r0 : rg _ 0 = n := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj R3).2).2).2).1
  have R4 := R3.set (inp := inp) (i := 22) (e := q 0) (x := n) (.var r0) (by decide)
  have r0 : rg _ 0 = n := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj R4).2).2).2).2).1
  have R5 := R4.set (inp := inp) (i := 34) (e := q 0 - .bin .urem (q 0) (c 16)) (x := n - n % 16) (by ev [r0]) (by decide)
  exact ⟨_, rfl, rfl, rfl, rfl, R5⟩

theorem fewK_run {inp : Nat → ByteArray} {s : St} {n : Nat} {a b : Array UInt32} (hf : n ≤ few)
    (Ia : In inp 1 (n * n) (bitsOf a)) (Ib : In inp 2 (n * n) (bitsOf b)) (r0 : rg s 0 = n)
    (b0 : (s.bufs.get 0).size = n * n * 8) (o0 : s.ok = true) (u0 : s.used = 0) :
    let np := (n + 47) / 48 * 48
    (fewK.exec inp s).ok = true ∧ (fewK.exec inp s).used =
        allocCost (np * n * 4) + allocCost (n * 24) + allocCost (np * 24) ∧
      (fewK.exec inp s).bufs.get 0 = slots (matmul n a b) := by
  have hn : n ≤ 1024 := hf
  have D : FewDim n ((n + 47) / 48 * 48) ((n + 47) / 48) := ⟨hf, rfl, by omega, by omega⟩
  obtain ⟨t, e, o1, b1, u1, R⟩ := fewSets_ok (inp := inp) (by omega) r0 (.alloc 1 (q 10 * q 0 * c 4) <|
    .alloc 2 (q 0 * c 24) <| .alloc 3 (q 10 * c 24) <| block [packb, strips])
  rw [show fewK.exec inp s = _ from e]
  clear e
  dsimp only
  have b0 : (t.bufs.get 0).size = n * n * 8 := by rw [b1]; exact b0
  have o0 := o1.trans o0
  have u0 := u1.trans u0
  clear o1 b1 u1 r0
  have R' := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R'
  obtain ⟨-, -, -, -, r10, r0⟩ := R'
  generalize (n + 47) / 48 * 48 = np at D R r10 ⊢
  obtain ⟨-, -, nnp, npn⟩ := id D
  have m1 : np * n ≤ (2 ^ 20 + 48) * 1024 := Nat.mul_le_mul (by omega) hn
  obtain ⟨t', et⟩ : ∃ t', t' = ((t.push 1 (np * n * 4)).push 2 (n * 24)).push 3 (np * 24) := ⟨_, rfl⟩
  have Rt : Regs t' _ _ := R.to fun i _ => by rw [et, rg_push, rg_push, rg_push]
  generalize er : Stmt.exec inp (Stmt.alloc 1 (q 10 * q 0 * c 4) _) t = r
  obtain ⟨k1, k2, k3⟩ := alloc3 (z1 := q 10 * q 0 * c 4) (z2 := q 0 * c 24) (z3 := q 10 * c 24) (b := block [packb, strips])
    (n1 := np * n * 4) (n2 := n * 24) (n3 := np * 24) (by ev [r10, r0]) (by ev [r0]) (by ev [r10]) (by decide) et er.symm
  obtain ⟨j1, j2, j3, j4, j5⟩ := push3 o0 (by omega) (by omega) (by omega) et
  obtain ⟨w1, w2⟩ := matmul_spec n a b
  have b0' : (t'.bufs.get 0).size = n * n * 8 := (congrArg ByteArray.size j2).trans b0
  obtain ⟨g1, g2⟩ := fewInner_ok D Ia Ib ⟨j3, by rw [j4]; omega, by rw [j5, size_zeros]; omega⟩ b0' Rt j1
    (fun i j hi hj => (w2 i j hi hj).symm)
  have b2 : (((block [packb, strips]).exec inp t').bufs.get 0).size = n * n * 8 := (exec_size _ _ _ _).trans b0'
  exact ⟨k1.trans g1, k3.trans (by rw [u0, Nat.zero_add]),
    k2.trans (eq_packW (by decide) (by rw [w1]; exact b2) (fun i hi => g2 i (by omega)))⟩

theorem manyK_run {inp : Nat → ByteArray} {s : St} {n : Nat} {a b : Array UInt32} (hn : n < 2 ^ 20)
    (Ia : In inp 1 (n * n) (bitsOf a)) (Ib : In inp 2 (n * n) (bitsOf b)) (r0 : rg s 0 = n)
    (b0 : (s.bufs.get 0).size = n * n * 8) (o0 : s.ok = true) (u0 : s.used = 0) :
    let np := (n + 47) / 48 * 48
    let mp := (n + 5) / 6 * 6
    (manyK.exec inp s).ok = true ∧ (manyK.exec inp s).used =
        allocCost (np * min 256 np * 4) + allocCost (min mp 96 * min 256 np * 4) + allocCost (mp * np * 4) ∧
      (manyK.exec inp s).bufs.get 0 = slots (matmul n a b) := by
  have D := dims hn
  obtain ⟨t, e, o1, b1, u1, R⟩ := sets_ok (inp := inp) hn r0 (.alloc 1 (q 10 * q 22 * c 4) <|
    .alloc 2 (minQ (q 11) (c 96) * q 22 * c 4) <| .alloc 3 (q 11 * q 10 * c 4) <| block [mulK, boxK])
  rw [show manyK.exec inp s = _ from e]
  clear e
  dsimp only
  have b0 : (t.bufs.get 0).size = n * n * 8 := by rw [b1]; exact b0
  have o0 := o1.trans o0
  have u0 := u1.trans u0
  clear o1 b1 u1 r0
  generalize hld : min 256 ((n + 47) / 48 * 48) = ld at D R ⊢
  have R' := R
  simp only [Regs, List.map, List.cons.injEq, and_true] at R'
  obtain ⟨r22, r11, r10, -⟩ := R'
  generalize (n + 47) / 48 * 48 = np at D hld R r10 ⊢
  generalize (n + 5) / 6 * 6 = mp at D R r11 ⊢
  obtain ⟨-, -, nnp, npn, -, nmp, mpn, -, -⟩ := id D
  have m1 : np * ld ≤ (2 ^ 20 + 48) * 256 := Nat.mul_le_mul (by omega) (by omega)
  have m2 : min mp 96 * ld ≤ 96 * 256 := Nat.mul_le_mul (by omega) (by omega)
  have m3 : mp * np ≤ (2 ^ 20 + 6) * (2 ^ 20 + 48) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨t', et⟩ : ∃ t', t' = ((t.push 1 (np * ld * 4)).push 2 (min mp 96 * ld * 4)).push 3 (mp * np * 4) := ⟨_, rfl⟩
  have Rt : Regs t' [22, 11, 10, 0] [ld, mp, np, n] := R.to fun i _ => by rw [et, rg_push, rg_push, rg_push]
  generalize er : Stmt.exec inp (Stmt.alloc 1 (q 10 * q 22 * c 4) _) t = r
  obtain ⟨k1, k2, k3⟩ := alloc3 (z1 := q 10 * q 22 * c 4)
    (z2 := minQ (q 11) (c 96) * q 22 * c 4) (z3 := q 11 * q 10 * c 4) (b := block [mulK, boxK])
    (n1 := np * ld * 4) (n2 := min mp 96 * ld * 4) (n3 := mp * np * 4)
    (by ev [r10, r22]) (by ev [r11, r22, nat_minQ, vb_minQ]) (by ev [r10, r11]) (by decide) et er.symm
  obtain ⟨j1, j2, j3, j4, j5⟩ := push3 o0 (by omega) (by omega) (by omega) et
  obtain ⟨g1, g2⟩ := inner_ok D Ia Ib ⟨j3, j4, (congrArg ByteArray.size j5).trans (size_zeros _)⟩ j1
    ((congrArg ByteArray.size j2).trans b0) j5 Rt
  exact ⟨k1.trans g1, k3.trans (by rw [u0, Nat.zero_add]), k2.trans g2⟩

theorem matmulK_run {xs : List Arg} {n : Nat} {a b : Array UInt32} (hn : n < 2 ^ 20) (ha : a.size = n * n)
    (hb : b.size = n * n) (h : xs = [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)]) :
    (matmulK.run xs).ok = true ∧ (matmulK.run xs).used = matmulNeed n ∧
      (matmulK.run xs).bufs.get 0 = slots (matmul n a b) := by
  have Ia : In (inputBuf xs) 1 (n * n) (bitsOf a) := slots_in (by rw [h]; rfl) ha
  have Ib : In (inputBuf xs) 2 (n * n) (bitsOf b) := slots_in (by rw [h]; rfl) hb
  obtain ⟨r0, b0, o0, u0⟩ := matmulK_start hn h
  unfold K.run
  generalize matmulK.start xs = s at r0 b0 o0 u0 ⊢
  generalize inputBuf xs = inp at Ia Ib ⊢
  unfold matmulNeed
  rw [show matmulK.body = .ite (.cmp .ule (q 0) (c few)) fewK manyK from rfl,
    exec_ite (c := .cmp .ule (q 0) (c few)) (p := n ≤ few) (EvN.ule (.var r0) (.lit few (by decide)))]
  by_cases hf : n ≤ few
  · simp only [ite_eq_left hf]; exact fewK_run hf Ia Ib r0 b0 o0 u0
  · simp only [ite_eq_right hf]; exact manyK_run hn Ia Ib r0 b0 o0 u0

/-- **The kernel computes the source function**, keeps to its buffers and takes `matmulNeed n` bytes. -/
theorem matmulK_correct {n : Nat} {a b : Array UInt32} (hn : n < 2 ^ 20) (ha : a.size = n * n) (hb : b.size = n * n) :
    let xs := [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)]
    matmulK.inBounds xs = true ∧ matmulK.denote xs = .buf (slots (matmul n a b)) ∧ matmulK.used xs = matmulNeed n := by
  intro xs
  obtain ⟨h1, h2, h3⟩ := matmulK_run hn ha hb (xs := xs) rfl
  exact ⟨h1, congrArg Res.buf h3, h2⟩

end LeanNative.Loop.E3
