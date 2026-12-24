import LeanNative.Roadmap.Loop.WalshProof
import LeanNative.Roadmap.Loop.LowerBoundK
import LeanNative.Roadmap.Loop.LowerBoundMath

/-! # `firstGEK` and `lowerBoundK` compute the naive answers -/

namespace LeanNative.Loop.LowerBound

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open LeanNative.Loop.Walsh (slots size_slots rd_slots slots_inj exec_block_cons exec_cons alloc_exec)
open _root_.LowerBound (firstGE lowerBounds Input Split len cnt base)
open _root_.Walsh (val)

/-! ## Variables as numbers -/

/-- The 64-bit variable `i` holds the number `n`. -/
def V (s : St) (i n : Nat) : Prop := (s.vars.get (.i64, i)).toNat = n

theorem V.ev {s : St} {i n : Nat} (h : V s i n) : EvN s.vars (v64 i) n := h

theorem V.same {s : St} {x n : Nat} {a : BitVec 64} (h : a.toNat = n) :
    V (s.setVar (.i64, x) a) x n := (congrArg BitVec.toNat (setVar_same s (.i64, x) a)).trans h

theorem V.ne {s : St} {x i n : Nat} {a : BitVec 64} (h : V s i n) (hi : i ≠ x) :
    V (s.setVar (.i64, x) a) i n :=
  (congrArg BitVec.toNat (Env.get_set_ne s.vars (v := (.i64, x)) (u := (.i64, i)) a
    (by simp [hi]))).trans h

theorem V.exec {s : St} {i n : Nat} (h : V s i n) {inp : Nat → ByteArray} {c : Stmt}
    (hc : ((.i64, i) : Var) ∉ c.assigned) : V (c.exec inp s) i n :=
  (congrArg _ (exec_vars inp c hc s)).trans h

theorem V.around {s t : St} {i n x : Nat} (h : V s i n) {c : Stmt} (A : Around c x s t)
    (hx : i ≠ x) (hc : ((.i64, i) : Var) ∉ c.assigned) : V t i n :=
  (congrArg _ (A.vars (.i64, i) (by simp [hx]) hc)).trans h

theorem exec_set {inp : Nat → ByteArray} {s : St} {x : Nat} {e : Exp .i64} :
    (set x e).exec inp s = s.setVar (.i64, x) (e.eval s.vars) := rfl

theorem exec_append (inp : Nat → ByteArray) (l r : List Stmt) (s : St) :
    (block (l ++ r)).exec inp s = (block r).exec inp ((block l).exec inp s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rw [List.cons_append, exec_block_cons, ih, exec_block_cons]

/-! ## Rounds -/

theorem levels_ok {inp : Nat → ByteArray} {s : St} {N : Nat} (ok : s.ok = true) (h2 : V s 2 N) :
    ((block levels).exec inp s).ok = true ∧ V ((block levels).exec inp s) 4 (cnt N 64) := by
  let s1 := s.setVar (.i64, 4) (0#64)
  let s2 := s1.setVar (.i64, 5) (s1.vars.get (.i64, 2))
  have e : (block levels).exec inp s =
    (Stmt.for_ 8 (c64 0) (c64 64) (c64 1) levelStep).exec inp s2 := rfl
  have hN : N < 2 ^ 64 := h2 ▸ (s.vars.get (.i64, 2)).isLt
  have key := for_rule (inp := inp) (x := 8) (lo := c64 0) (hi := c64 64) (step := c64 1)
    (body := levelStep) (s := s2) (fun k t => V t 4 (cnt N k) ∧ V t 5 (len N k))
    (.lit 0 (by omega)) (.lit 64 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t a h => ⟨h.1.ne (by omega), h.2.ne (by omega)⟩)
    ⟨(V.same (s := s) rfl).ne (by omega), V.same (h2.ne (by omega))⟩ ?_
  · rw [trip_one] at key; rw [e]; exact ⟨key.1, key.2.1⟩
  · intro k t hk ⟨P4, P5⟩ ht _ _
    have hl := _root_.LowerBound.len_le N k
    have hc := _root_.LowerBound.cnt_le N k
    have e4 : EvN t.vars (v64 4 + .sel (.cmp .ult (c64 1) (v64 5)) (c64 1) (c64 0)) (cnt N (k + 1)) :=
      P4.ev.add (.sel (EvN.ult (.lit 1 (by omega)) P5.ev) (.lit 1 (by omega)) (.lit 0 (by omega)))
        (by split <;> omega)
    let t1 := t.setVar (.i64, 4)
      ((v64 4 + .sel (.cmp .ult (c64 1) (v64 5)) (c64 1) (c64 0) : Exp .i64).eval t.vars)
    have p5 : V t1 5 (len N k) := P5.ne (by omega)
    have e5 : EvN t1.vars (v64 5 - shr (v64 5) 1) (len N (k + 1)) :=
      p5.ev.sub (p5.ev.lshr (k := 1) (by omega)) (by omega)
    exact ⟨ht, (V.same (s := t) e4).ne (by omega), V.same (s := t1) e5⟩

/-- Variables 6 and 5 after `halve`. -/
theorem halve_ok {inp : Nat → ByteArray} {t : St} {N k : Nat} (h5 : V t 5 (len N k)) :
    V ((block halve).exec inp t) 6 (len N k / 2) ∧ V ((block halve).exec inp t) 5 (len N (k + 1)) := by
  let t1 := t.setVar (.i64, 6) ((shr (v64 5) 1).eval t.vars)
  have p6 : V t1 6 (len N k / 2) := V.same (h5.ev.lshr (k := 1) (by omega))
  have p5 : V t1 5 (len N k) := h5.ne (by omega)
  have e5 : EvN t1.vars (v64 5 - v64 6) (len N (k + 1)) := p5.ev.sub p6.ev (by omega)
  exact ⟨p6.ne (by omega), V.same (s := t1) e5⟩

/-- One comparison: the key at `i` is loaded, the base moves by `d` if it is below the query. -/
theorem look {inp : Nat → ByteArray} {t : St} {N Q b i d : Nat} {off d' : Exp .i64}
    (hN : N < 2 ^ 60) (hz : (inp 0).size = N * 8) (h12 : V t 12 Q) (h13 : V t 13 b)
    (hoff : EvN t.vars off i) (hi : i < N) (hd : ∀ a, EvN (t.setVar (.i64, 10) a).vars d' d)
    (hb : b + d ≤ N) :
    let t1 := t.setVar (.i64, 10) (rd .i64 (inp 0) i)
    (Stmt.load .i64 10 (.inp 0) (at8 off)).exec inp t = t1 ∧
      EvN t1.vars (move d') (b + if (rd .i64 (inp 0) i).toNat < Q then d else 0) := by
  intro t1
  refine ⟨exec_load (w := .i64) (i := i) (hoff.shl (k := 3) (by omega) (by omega))
    (show i * 8 + 8 ≤ (inp 0).size by omega), ?_⟩
  have p10 : V t1 10 (rd .i64 (inp 0) i).toNat := V.same rfl
  have p12 : V t1 12 Q := h12.ne (by omega)
  have p13 : V t1 13 b := h13.ne (by omega)
  exact p13.ev.add (.sel (EvN.ult p10.ev p12.ev) (hd _) (.lit 0 (by omega))) (by split <;> omega)

/-! ## A loop that writes one slot per round -/

/-- Round `j` writes slot `o + j` of buffer `B`, and the value has the property `P j`. -/
theorem fill_ok {inp : Nat → ByteArray} {s : St} {hi : Exp .i64} {body : Stmt} {B o n : Nat}
    (P : Nat → BitVec 64 → Prop) (ok : s.ok = true) (hh : EvN s.vars hi n) (hn : n < 2 ^ 63)
    (hs : (o + n) * 8 ≤ (s.bufs.get B).size)
    (step : ∀ j t, j < n → t.ok = true → Around body 9 s t → V t 9 j →
      rd .i64 (t.bufs.get B) (o + j) = rd .i64 (s.bufs.get B) (o + j) →
      ∃ (u : St) (v : BitVec 64), body.exec inp t = u.put .i64 B (o + j) v ∧ u.bufs = t.bufs ∧
        u.ok = true ∧ P j v) :
    let r := (Stmt.for_ 9 (c64 0) hi (c64 1) body).exec inp s
    r.ok = true ∧ (∀ j, j < n → P j (rd .i64 (r.bufs.get B) (o + j))) ∧
      ∀ i, i < o → rd .i64 (r.bufs.get B) i = rd .i64 (s.bufs.get B) i := by
  have key := for_rule (inp := inp) (x := 9) (lo := c64 0) (hi := hi) (step := c64 1)
    (body := body) (s := s) (fun k t => (∀ j, j < k → P j (rd .i64 (t.bufs.get B) (o + j))) ∧
      ∀ i, i < o ∨ o + k ≤ i → rd .i64 (t.bufs.get B) i = rd .i64 (s.bufs.get B) i)
    (.lit 0 (by omega)) hh (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun _ _ _ h => h) ⟨fun j h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_
  · rw [trip_one] at key
    exact ⟨key.1, key.2.1, fun i h => key.2.2 i (.inl h)⟩
  · intro k t hk ⟨h1, h2⟩ ht A h9
    rw [Nat.zero_add, Nat.mul_one] at hk h9
    obtain ⟨u, v, e, hb, hok, hv⟩ := step k t hk ht A h9 (h2 _ (.inr (Nat.le_refl _)))
    have hz : (o + k) * 8 + 8 ≤ (u.bufs.get B).size := by rw [hb, A.size]; omega
    have hr := fun i => put_rd (s := u) (w := .i64) (by decide) v i hz
    rw [hb] at hr
    rw [e]
    refine ⟨hok, fun j hj => ?_, fun i hi => ?_⟩
    · by_cases ej : j = k
      · rw [(hr (o + j)).trans (ite_eq_left (by omega)), ej]; exact hv
      · rw [(hr (o + j)).trans (ite_eq_right (by omega))]; exact h1 j (by omega)
    · exact ((hr i).trans (ite_eq_right (by omega))).trans (h2 i (by omega))

/-! ## A batch -/

/-- What holds in every batch: `N` keys, `M` queries, and the batch starts at query `q`. -/
structure Ctx (N M q : Nat) (s : St) : Prop where
  ok : s.ok = true
  n : V s 2 N
  m : V s 3 M
  l : V s 4 (cnt N 64)
  q : V s 7 q
  size0 : (s.bufs.get 0).size = M * 8
  size1 : (s.bufs.get 1).size = 512

theorem Ctx.exec {N M q : Nat} {s : St} (C : Ctx N M q s) {inp : Nat → ByteArray} {c : Stmt}
    (h : (c.exec inp s).ok = true)
    (hv : ∀ i, i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 → ((.i64, i) : Var) ∉ c.assigned) :
    Ctx N M q (c.exec inp s) :=
  ⟨h, C.n.exec (hv _ (by simp)), C.m.exec (hv _ (by simp)), C.l.exec (hv _ (by simp)),
    C.q.exec (hv _ (by simp)), (exec_size ..).trans C.size0, (exec_size ..).trans C.size1⟩

theorem Ctx.around {N M q : Nat} {s t : St} (C : Ctx N M q s) {c : Stmt} {x : Nat}
    (h : t.ok = true) (A : Around c x s t)
    (hv : ∀ i, i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 → i ≠ x ∧ ((.i64, i) : Var) ∉ c.assigned) :
    Ctx N M q t :=
  have f := fun i hi => hv i hi
  ⟨h, C.n.around A (f _ (by simp)).1 (f _ (by simp)).2, C.m.around A (f _ (by simp)).1 (f _ (by simp)).2,
    C.l.around A (f _ (by simp)).1 (f _ (by simp)).2, C.q.around A (f _ (by simp)).1 (f _ (by simp)).2,
    (A.size 0).trans C.size0, (A.size 1).trans C.size1⟩

section batch

variable {inp : Nat → ByteArray} {N M q g : Nat}

/-- Key slot `i` and query slot `i`, as numbers. -/
abbrev Ks (inp : Nat → ByteArray) (i : Nat) : Nat := (rd .i64 (inp 0) i).toNat
abbrev Qs (inp : Nat → ByteArray) (i : Nat) : Nat := (rd .i64 (inp 1) i).toNat

/-- Query and base of lane `j` are in variables 12 and 13. -/
theorem lane_ok {t : St} {j : Nat} (hM : M < 2 ^ 60) (h1 : (inp 1).size = M * 8) (C : Ctx N M q t)
    (h9 : V t 9 j) (hj : j < 64) (hq : q + j < M) :
    let u := (block lane).exec inp t
    u.bufs = t.bufs ∧ u.ok = true ∧ V u 12 (Qs inp (q + j)) ∧
      V u 13 (rd .i64 (t.bufs.get 1) j).toNat := by
  let t1 := t.setVar (.i64, 12) (rd .i64 (inp 1) (q + j))
  let t2 := t1.setVar (.i64, 13) (rd .i64 (t.bufs.get 1) j)
  have p9 : V t1 9 j := h9.ne (by omega)
  have e : (block lane).exec inp t = t2 :=
    exec_cons (exec_load (w := .i64) (src := .inp 1) (i := q + j)
      ((C.q.ev.add h9.ev (by omega)).shl (k := 3) (by omega) (by omega))
      (show (q + j) * 8 + 8 ≤ (inp 1).size by omega)) <|
    exec_cons (exec_load (s := t1) (w := .i64) (src := .priv 1) (i := j)
      (p9.ev.shl (k := 3) (by omega) (by omega))
      (show j * 8 + 8 ≤ (t.bufs.get 1).size by rw [C.size1]; omega)) rfl
  intro u
  have eu : u = t2 := e
  rw [eu]
  exact ⟨rfl, C.ok, (V.same (s := t) rfl).ne (by omega), V.same (s := t1) rfl⟩

/-- One round for the whole batch. -/
theorem round_ok {t : St} {k : Nat} (hN : N < 2 ^ 60) (hM : M < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (h1 : (inp 1).size = M * 8) (C : Ctx N M q t)
    {r : Nat → Nat} (S : ∀ j, j < g → Split (Ks inp) N (Qs inp (q + j)) (r j))
    (h11 : V t 11 g) (hg : g ≤ 64) (hq : q + g ≤ M) (hk : k < cnt N 64) (h5 : V t 5 (len N k))
    (hb : ∀ j, j < g → (rd .i64 (t.bufs.get 1) j).toNat = base (Ks inp) N (Qs inp (q + j)) k) :
    (round.exec inp t).ok = true ∧ V (round.exec inp t) 5 (len N (k + 1)) ∧
      ∀ j, j < g → (rd .i64 ((round.exec inp t).bufs.get 1) j).toNat =
        base (Ks inp) N (Qs inp (q + j)) (k + 1) := by
  have hl := (_root_.LowerBound.cnt_spec N 64).2.2 k hk
  let t1 := (block halve).exec inp t
  have e : round.exec inp t = (lanes laneStep).exec inp t1 := exec_append inp halve [lanes laneStep] t
  obtain ⟨p6, p5⟩ := halve_ok (inp := inp) h5
  have C1 : Ctx N M q t1 := C.exec C.ok (by simp [Stmt.assigned, block, halve, set])
  have p11 : V t1 11 g := h11.exec (by simp [Stmt.assigned, block, halve, set])
  have key := fill_ok (inp := inp) (s := t1) (hi := v64 11) (body := laneStep) (B := 1) (o := 0)
    (n := g) (fun j v => v.toNat = base (Ks inp) N (Qs inp (q + j)) (k + 1)) C1.ok p11.ev (by omega)
    (by rw [C1.size1]; omega) ?_
  · rw [e]
    simp only [Nat.zero_add] at key
    exact ⟨key.1, p5.exec (by simp [Stmt.assigned, block, lanes, laneStep, lane, probe]), key.2.1⟩
  · intro j a hj ha A h9 hr
    have Ca : Ctx N M q a := C1.around ha A
      (by simp [Stmt.assigned, block, laneStep, lane, probe])
    have a6 : V a 6 (len N k / 2) := p6.around A (by omega)
      (by simp [Stmt.assigned, block, laneStep, lane, probe])
    obtain ⟨b1, b2, b3, b4⟩ := lane_ok (inp := inp) hM h1 Ca h9 (by omega) (by omega)
    have hbj : (rd .i64 (a.bufs.get 1) j).toNat = base (Ks inp) N (Qs inp (q + j)) k := by
      rw [Nat.zero_add] at hr; rw [hr]; exact hb j hj
    rw [hbj] at b4
    have c6 : V ((block lane).exec inp a) 6 (len N k / 2) :=
      a6.exec (by simp [Stmt.assigned, block, lane])
    have c9 : V ((block lane).exec inp a) 9 j := h9.exec (by simp [Stmt.assigned, block, lane])
    have hz : (((block lane).exec inp a).bufs.get 1).size = 512 := by rw [b1]; exact Ca.size1
    have ex := exec_append inp lane [probe, .store .i64 1 (at8 (v64 9)) (move (v64 6))] a
    generalize (block lane).exec inp a = u at b1 b2 b3 b4 c6 c9 hz ex
    obtain ⟨i1, i2, i3⟩ := _root_.LowerBound.base_spec (S j hj) k (by omega)
    obtain ⟨l1, l2⟩ := look (inp := inp) (t := u) (i := base (Ks inp) N (Qs inp (q + j)) k + len N k / 2 - 1)
      (d := len N k / 2) (d' := v64 6) (off := v64 13 + v64 6 - c64 1) hN h0 b3 b4
      ((b4.ev.add c6.ev (by omega)).sub (.lit 1 (by omega)) (by omega)) (by omega)
      (fun x => (c6.ne (by omega)).ev) (by omega)
    refine ⟨_, _, ex.trans (exec_cons l1 (exec_cons (exec_store (w := .i64) (i := 0 + j)
      ((((c9.ne (by omega)).ev.to (Nat.zero_add j).symm).shl (k := 3) (by omega) (by omega)))
      (show (0 + j) * 8 + 8 ≤ (u.bufs.get 1).size by omega)) rfl)), b1, b2, l2⟩

/-- The low 32 bits of `e`, boxed. -/
theorem box_eval {env : Env} {e : Exp .i64} {r : Nat} (h : EvN env e r) :
    (.bin .shl (.conv false .i64 (.conv false .i32 e)) (c64 1) + c64 1 : Exp .i64).eval env =
      box32 (BitVec.ofNat 32 r) := by
  have e1 : (e.eval env).setWidth 32 = BitVec.ofNat 32 r := by
    unfold EvN at h; rw [← h]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  show ((((e.eval env).setWidth 32).setWidth 64) <<< (1#64).toNat) + 1#64 = _
  rw [e1]; exact box32_eq _

/-- The last comparison and the output of the whole batch. -/
theorem finish_ok {t : St} (hN0 : 0 < N) (hN : N < 2 ^ 60) (hM : M < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (h1 : (inp 1).size = M * 8) (C : Ctx N M q t)
    {r : Nat → Nat} (S : ∀ j, j < g → Split (Ks inp) N (Qs inp (q + j)) (r j))
    (h11 : V t 11 g) (hg : g ≤ 64) (hq : q + g ≤ M)
    (hb : ∀ j, j < g → (rd .i64 (t.bufs.get 1) j).toNat =
      base (Ks inp) N (Qs inp (q + j)) (cnt N 64)) :
    let u := (lanes finish).exec inp t
    u.ok = true ∧ (∀ j, j < g → rd .i64 (u.bufs.get 0) (q + j) = box32 (BitVec.ofNat 32 (r j))) ∧
      ∀ i, i < q → rd .i64 (u.bufs.get 0) i = rd .i64 (t.bufs.get 0) i := by
  refine fill_ok (inp := inp) (s := t) (hi := v64 11) (body := finish) (B := 0) (o := q)
    (n := g) (fun j v => v = box32 (BitVec.ofNat 32 (r j))) C.ok h11.ev (by omega)
    (by rw [C.size0]; omega) ?_
  intro j a hj ha A h9 _
  have Ca : Ctx N M q a := C.around ha A (by simp [Stmt.assigned, block, finish, lane])
  obtain ⟨b1, b2, b3, b4⟩ := lane_ok (inp := inp) hM h1 Ca h9 (by omega) (by omega)
  have hbj : (rd .i64 (a.bufs.get 1) j).toNat =
      base (Ks inp) N (Qs inp (q + j)) (cnt N 64) := by
    rw [A.bufs 1 (by simp [Stmt.writes, block, finish, lane])]; exact hb j hj
  rw [hbj] at b4
  have c7 : V ((block lane).exec inp a) 7 q := Ca.q.exec (by simp [Stmt.assigned, block, lane])
  have c9 : V ((block lane).exec inp a) 9 j := h9.exec (by simp [Stmt.assigned, block, lane])
  have hz : (((block lane).exec inp a).bufs.get 0).size = M * 8 := by rw [b1]; exact Ca.size0
  have ex := exec_append inp lane [.load .i64 10 (.inp 0) (at8 (v64 13)),
    .store .i64 0 (at8 (v64 7 + v64 9))
      (.bin .shl (.conv false .i64 (.conv false .i32 (move (c64 1)))) (c64 1) + c64 1)] a
  generalize (block lane).exec inp a = u at b1 b2 b3 b4 c7 c9 hz ex
  obtain ⟨i1, i2⟩ := _root_.LowerBound.base_final (S j hj) hN0 (by omega)
  obtain ⟨l1, l2⟩ := look (inp := inp) (t := u) (d := 1) (d' := c64 1) (off := v64 13) hN h0 b3 b4
    b4.ev i1 (fun x => .lit 1 (by omega)) (by omega)
  rw [i2] at l2
  exact ⟨_, _, ex.trans (exec_cons l1 (exec_cons (exec_store (w := .i64) (i := q + j)
    ((((c7.ne (by omega)).ev.add (c9.ne (by omega)).ev (by omega)).shl (k := 3) (by omega) (by omega)))
    (show (q + j) * 8 + 8 ≤ (u.bufs.get 0).size by omega)) rfl)), b1, b2, box_eval l2⟩

/-- A batch answers its queries and keeps the answers before it. -/
theorem batch_ok {s : St} (hN0 : 0 < N) (hN : N < 2 ^ 60) (hM : M < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (h1 : (inp 1).size = M * 8) (C : Ctx N M q s) (hq : q < M)
    {r : Nat → Nat} (S : ∀ i, i < M → Split (Ks inp) N (Qs inp i) (r i))
    (D : ∀ i, i < q → rd .i64 (s.bufs.get 0) i = box32 (BitVec.ofNat 32 (r i))) :
    (batch.exec inp s).ok = true ∧ ∀ i, i < q + 64 → i < M →
      rd .i64 ((batch.exec inp s).bufs.get 0) i = box32 (BitVec.ofNat 32 (r i)) := by
  -- the number of lanes and the start length
  obtain ⟨g, hg, hg1, hg2⟩ : ∃ g, g = (if 64 < M - q then 64 else M - q) ∧ g ≤ 64 ∧ q + g ≤ M :=
    ⟨_, rfl, by split <;> omega, by split <;> omega⟩
  have hg3 : ∀ i, i < q + 64 → i < M → i < q + g := by intro i; rw [hg]; split <;> omega
  let c1 := set 11 (.sel (.cmp .ult (c64 64) (v64 3 - v64 7)) (c64 64) (v64 3 - v64 7))
  let s1 := c1.exec inp s
  let s2 := (set 5 (v64 2)).exec inp s1
  have eg : EvN s.vars (.sel (.cmp .ult (c64 64) (v64 3 - v64 7)) (c64 64) (v64 3 - v64 7)) g :=
    hg ▸ .sel (EvN.ult (.lit 64 (by omega)) (C.m.ev.sub C.q.ev (by omega))) (.lit 64 (by omega))
      (C.m.ev.sub C.q.ev (by omega))
  have p11 : V s1 11 g := V.same (s := s) eg
  have C1 : Ctx N M q s1 := C.exec C.ok (by simp [Stmt.assigned, c1, set])
  have C2 : Ctx N M q s2 := C1.exec C.ok (by simp [Stmt.assigned, set])
  have q11 : V s2 11 g := p11.ne (by omega)
  have q5 : V s2 5 (len N 0) := V.same (s := s1) C1.n
  -- all bases are 0
  let c3 := lanes (.store .i64 1 (at8 (v64 9)) (c64 0))
  let s3 := c3.exec inp s2
  have H3 := fill_ok (inp := inp) (s := s2) (hi := v64 11)
    (body := .store .i64 1 (at8 (v64 9)) (c64 0)) (B := 1) (o := 0) (n := g)
    (fun j v => v.toNat = 0) C2.ok q11.ev (by omega) (by rw [C2.size1]; omega)
    (fun j a hj ha A h9 _ => ⟨a, 0#64, exec_store (w := .i64) (i := 0 + j)
      ((h9.ev.to (Nat.zero_add j).symm).shl (k := 3) (by omega) (by omega))
      (show (0 + j) * 8 + 8 ≤ (a.bufs.get 1).size by rw [A.size, C2.size1]; omega), rfl, ha, rfl⟩)
  simp only [Nat.zero_add] at H3
  have C3 : Ctx N M q s3 := C2.exec (c := c3) H3.1 (by simp [Stmt.assigned, c3, lanes])
  have r11 : V s3 11 g := q11.exec (c := c3) (by simp [Stmt.assigned, c3, lanes])
  have r5 : V s3 5 (len N 0) := q5.exec (c := c3) (by simp [Stmt.assigned, c3, lanes])
  -- the rounds
  let c4 := Stmt.for_ 8 (c64 0) (v64 4) (c64 1) round
  let s4 := c4.exec inp s3
  have SS : ∀ j, j < g → Split (Ks inp) N (Qs inp (q + j)) (r (q + j)) := fun j hj => S _ (by omega)
  have hL := _root_.LowerBound.cnt_le N 64
  have H4 : s4.ok = true ∧ V s4 5 (len N (cnt N 64)) ∧ ∀ j, j < g →
      (rd .i64 (s4.bufs.get 1) j).toNat = base (Ks inp) N (Qs inp (q + j)) (cnt N 64) := by
    have key := for_rule (inp := inp) (x := 8) (lo := c64 0) (hi := v64 4) (step := c64 1)
      (body := round) (s := s3) (fun k t => V t 5 (len N k) ∧ ∀ j, j < g →
        (rd .i64 (t.bufs.get 1) j).toNat = base (Ks inp) N (Qs inp (q + j)) k)
      (.lit 0 (by omega)) C3.l.ev (.lit 1 (by omega)) (by omega) (by omega) C3.ok
      (fun k t a h => ⟨h.1.ne (by omega), h.2⟩) ⟨r5, H3.2.1⟩ ?_
    · rw [trip_one] at key; exact key
    · intro k t hk ⟨P5, Pb⟩ ht A _
      rw [Nat.zero_add, Nat.mul_one] at hk
      have Ct : Ctx N M q t := C3.around ht A
        (by simp [Stmt.assigned, block, round, halve, lanes, laneStep, lane, probe, set])
      have t11 : V t 11 g := r11.around A (by omega)
        (by simp [Stmt.assigned, block, round, halve, lanes, laneStep, lane, probe, set])
      exact round_ok hN hM h0 h1 Ct SS t11 hg1 hg2 hk P5 Pb
  have C4 : Ctx N M q s4 := C3.exec (c := c4) H4.1
    (by simp [Stmt.assigned, block, c4, round, halve, lanes, laneStep, lane, probe, set])
  have t11 : V s4 11 g := r11.exec (c := c4)
    (by simp [Stmt.assigned, block, c4, round, halve, lanes, laneStep, lane, probe, set])
  -- the answers
  obtain ⟨f1, f2, f3⟩ := finish_ok (inp := inp) hN0 hN hM h0 h1 C4 SS t11 hg1 hg2 H4.2.2
  have eb : batch.exec inp s = (lanes finish).exec inp s4 := rfl
  have b0 : s4.bufs.get 0 = s.bufs.get 0 :=
    (exec_bufs inp c4 (by simp [Stmt.writes, block, c4, round, halve, lanes, laneStep, lane, probe, set]) s3).trans
      (exec_bufs inp c3 (by simp [Stmt.writes, c3, lanes]) s2)
  rw [eb]
  refine ⟨f1, fun i hi hiM => ?_⟩
  by_cases h : i < q
  · rw [f3 i h, b0]; exact D i h
  · have := f2 (i - q) (by have := hg3 i hi hiM; omega)
    rwa [show q + (i - q) = i by omega] at this

end batch

/-! ## All queries -/

theorem trip_ge {n d : Nat} (hd : 0 < d) : n ≤ trip 0 n d * d := by
  unfold trip
  rw [ite_eq_right (by omega)]
  have := Nat.div_add_mod' (n - 0 + d - 1) d
  have := Nat.mod_lt (n - 0 + d - 1) hd
  omega

def answers : Stmt := .ite (.cmp .eq (v64 2) (c64 0))
  (.for_ 9 (c64 0) (v64 3) (c64 1) (.store .i64 0 (at8 (v64 9)) (c64 1)))
  (.for_ 7 (c64 0) (v64 3) (c64 64) batch)

theorem answers_ok {inp : Nat → ByteArray} {s : St} {N M : Nat} (hN : N < 2 ^ 60) (hM : M < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (h1 : (inp 1).size = M * 8) (ok : s.ok = true) (v2 : V s 2 N)
    (v3 : V s 3 M) (v4 : V s 4 (cnt N 64)) (b0 : (s.bufs.get 0).size = M * 8)
    (b1 : (s.bufs.get 1).size = 512)
    {r : Nat → Nat} (S : ∀ i, i < M → Split (Ks inp) N (Qs inp i) (r i)) :
    (answers.exec inp s).ok = true ∧ ∀ i, i < M →
      rd .i64 ((answers.exec inp s).bufs.get 0) i = box32 (BitVec.ofNat 32 (r i)) := by
  have e : answers.exec inp s = if N = 0 then _ else _ :=
    exec_ite (EvN.eq v2.ev (.lit 0 (by omega)))
  rw [e]
  by_cases hz : N = 0
  · rw [ite_eq_left hz]
    have key := fill_ok (inp := inp) (s := s) (hi := v64 3)
      (body := .store .i64 0 (at8 (v64 9)) (c64 1)) (B := 0) (o := 0) (n := M)
      (fun j v => v = 1#64) ok v3.ev (by omega) (by rw [b0]; omega)
      (fun j a hj ha A h9 _ => ⟨a, 1#64, exec_store (w := .i64) (i := 0 + j)
        ((h9.ev.to (Nat.zero_add j).symm).shl (k := 3) (by omega) (by omega))
        (show (0 + j) * 8 + 8 ≤ (a.bufs.get 0).size by rw [A.size, b0]; omega), rfl, ha, rfl⟩)
    simp only [Nat.zero_add] at key
    refine ⟨key.1, fun i hi => (key.2.1 i hi).trans ?_⟩
    have := (S i hi).le
    rw [show r i = 0 by omega]; rfl
  · rw [ite_eq_right hz]
    have key := for_rule (inp := inp) (x := 7) (lo := c64 0) (hi := v64 3) (step := c64 64)
      (body := batch) (s := s) (fun k t => ∀ i, i < k * 64 → i < M →
        rd .i64 (t.bufs.get 0) i = box32 (BitVec.ofNat 32 (r i)))
      (.lit 0 (by omega)) v3.ev (.lit 64 (by omega)) (by omega) (by omega) ok
      (fun _ _ _ h => h) (fun i h => by omega) ?_
    · exact ⟨key.1, fun i hi => key.2 i (Nat.lt_of_lt_of_le hi (trip_ge (by omega))) hi⟩
    · intro k t hk P ht A h7
      rw [Nat.zero_add] at hk h7
      have hv : ∀ i, i = 2 ∨ i = 3 ∨ i = 4 → i ≠ 7 ∧ ((.i64, i) : Var) ∉ batch.assigned := by
        simp [Stmt.assigned, block, batch, finish, round, halve, lanes, laneStep, lane, probe, set]
      have C : Ctx N M (k * 64) t :=
        ⟨ht, v2.around A (hv _ (by simp)).1 (hv _ (by simp)).2,
          v3.around A (hv _ (by simp)).1 (hv _ (by simp)).2,
          v4.around A (hv _ (by simp)).1 (hv _ (by simp)).2, h7,
          (A.size 0).trans b0, (A.size 1).trans b1⟩
      obtain ⟨r1, r2⟩ := batch_ok (inp := inp) (by omega) hN hM h0 h1 C hk S
        (fun i hi => P i hi (by omega))
      exact ⟨r1, fun i hi => r2 i (by omega)⟩

/-- The answers inside the scope of buffer 1. -/
theorem scoped_ok {inp : Nat → ByteArray} {s : St} {N M : Nat} (hN : N < 2 ^ 60) (hM : M < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (h1 : (inp 1).size = M * 8) (ok : s.ok = true) (v2 : V s 2 N)
    (v3 : V s 3 M) (v4 : V s 4 (cnt N 64)) (b0 : (s.bufs.get 0).size = M * 8)
    {r : Nat → Nat} (S : ∀ i, i < M → Split (Ks inp) N (Qs inp i) (r i)) :
    let u := (Stmt.alloc 1 (c64 512) answers).exec inp s
    u.ok = true ∧ (u.bufs.get 0).size = M * 8 ∧ u.used = s.used + 544 ∧
      ∀ i, i < M → rd .i64 (u.bufs.get 0) i = box32 (BitVec.ofNat 32 (r i)) := by
  obtain ⟨a1, a2, a3⟩ := alloc_exec (inp := inp) (s := s) (z := c64 512) (b := answers) (n := 512)
    (BitVec.toNat_ofNat _ _) (by decide)
  have pok : (s.push 1 512).ok = true := by
    show (s.ok && decide (512 < 2 ^ 63)) = true
    rw [ok, Bool.true_and, decide_eq_true_eq]; omega
  have pb : ((s.push 1 512).bufs.get 0).size = M * 8 :=
    (congrArg ByteArray.size (Bufs.get_put_ne s.bufs (zeros 512) (by decide))).trans b0
  have pc : ((s.push 1 512).bufs.get 1).size = 512 :=
    (congrArg ByteArray.size (Bufs.get_put_same s.bufs 1 (zeros 512))).trans (size_zeros _)
  have pv2 : V (s.push 1 512) 2 N := v2
  have pv3 : V (s.push 1 512) 3 M := v3
  have pv4 : V (s.push 1 512) 4 (cnt N 64) := v4
  dsimp only at a1 a2 a3 ⊢
  rw [a1, a2, a3]
  generalize s.push 1 512 = s' at *
  obtain ⟨r1, r2⟩ := answers_ok (inp := inp) hN hM h0 h1 pok pv2 pv3 pv4 pb pc S
  exact ⟨r1, (exec_size inp answers s' 0).trans pb, rfl, r2⟩

/-- Setup, number of rounds, answers. -/
theorem body_ok {inp : Nat → ByteArray} {s : St} {N M : Nat} (hN : N < 2 ^ 60) (hM : M < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (h1 : (inp 1).size = M * 8) (ok : s.ok = true) (v0 : V s 0 (N * 8))
    (v1 : V s 1 (M * 8)) (b0 : (s.bufs.get 0).size = M * 8)
    {r : Nat → Nat} (S : ∀ i, i < M → Split (Ks inp) N (Qs inp i) (r i)) :
    let u := lowerBoundK.body.exec inp s
    u.ok = true ∧ (u.bufs.get 0).size = M * 8 ∧ u.used = s.used + 544 ∧
      ∀ i, i < M → rd .i64 (u.bufs.get 0) i = box32 (BitVec.ofNat 32 (r i)) := by
  let l : List Stmt := [set 2 (shr (v64 0) 3), set 3 (shr (v64 1) 3)]
  let s1 := s.setVar (.i64, 2) ((shr (v64 0) 3).eval s.vars)
  let s2 := s1.setVar (.i64, 3) ((shr (v64 1) 3).eval s1.vars)
  have p2 : V s1 2 N := V.same ((v0.ev.lshr (k := 3) (by omega)).trans (by omega))
  have p1 : V s1 1 (M * 8) := v1.ne (by omega)
  have q3 : V s2 3 M := V.same ((p1.ev.lshr (k := 3) (by omega)).trans (by omega))
  have q2 : V s2 2 N := p2.ne (by omega)
  let s3 := (block levels).exec inp s2
  obtain ⟨o3, w4⟩ := levels_ok (inp := inp) (s := s2) ok q2
  have w2 : V s3 2 N := q2.exec (by simp [Stmt.assigned, block, levels, levelStep, set])
  have w3 : V s3 3 M := q3.exec (by simp [Stmt.assigned, block, levels, levelStep, set])
  have wb : s3.bufs.get 0 = s.bufs.get 0 :=
    exec_bufs inp (block levels) (by simp [Stmt.writes, block, levels, levelStep, set]) s2
  have wu : s3.used = s.used := exec_used inp (block levels) (by decide) s2
  have e : lowerBoundK.body.exec inp s = (Stmt.alloc 1 (c64 512) answers).exec inp s3 := by
    refine (exec_append inp (l ++ levels) [.alloc 1 (c64 512) answers] s).trans ?_
    rw [exec_append inp l levels s]; rfl
  have w0 : (s3.bufs.get 0).size = M * 8 := (congrArg ByteArray.size wb).trans b0
  have key := scoped_ok (inp := inp) (s := s3) hN hM h0 h1 o3 w2 w3 w4 w0 S
  rw [wu, ← e] at key
  exact key

/-! ## The payloads -/

theorem box32_toNat (v : BitVec 32) : (box32 v).toNat = 2 * v.toNat + 1 := by
  have := v.isLt
  rw [box32, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- Slots compare like the elements, so the naive answer splits the key slots at the query slot. -/
theorem slots_split {keys : Array UInt32}
    (hs : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]) (q : UInt32)
    {inp : Nat → ByteArray} (hin : inp 0 = slots keys) :
    Split (Ks inp) keys.size (box32 q.toBitVec).toNat (firstGE keys q 0) := by
  refine _root_.LowerBound.firstGE_split hs q fun i hi => ?_
  have e : Ks inp i = (box32 keys[i].toBitVec).toNat := by
    have hv : val keys i = keys[i] := by rw [val, Array.getElem?_eq_getElem hi]; rfl
    rw [Ks, hin, rd_slots keys hi, hv]; rfl
  rw [e, box32_toNat, box32_toNat, UInt32.lt_iff_toNat_lt]
  show 2 * keys[i].toNat + 1 < 2 * q.toNat + 1 ↔ _
  omega

/-! ## The program for all queries -/

theorem run_eq (xs : List Arg) : lowerBoundK.run xs =
    lowerBoundK.body.exec (inputBuf xs) (lowerBoundK.start xs) := rfl

theorem denote_eq (xs : List Arg) :
    lowerBoundK.denote xs = .buf ((lowerBoundK.run xs).bufs.get 0) := rfl

theorem start_ok (a b : ByteArray) (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63) :
    ∃ s, lowerBoundK.start [.bytes a, .bytes b] = s ∧ s.ok = true ∧ V s 0 a.size ∧ V s 1 b.size ∧
      (s.bufs.get 0).size = b.size ∧ s.used = b.size + 32 := by
  have v0 : (BitVec.ofNat 64 a.size).toNat = a.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 64 b.size).toNat = b.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, rfl, ?_, v0, v1, ?_, ?_⟩
  · show (true && decide ((BitVec.ofNat 64 b.size).toNat < 2 ^ 63)) = true
    rw [v1, Bool.true_and, decide_eq_true_eq]; exact hb
  · exact (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans ((size_zeros _).trans v1)
  · show 0 + ((BitVec.ofNat 64 b.size).toNat + 32) = _
    rw [v1]; omega

theorem lowerBound_run (x : Input) (hN : x.keys.size < 2 ^ 60) (hM : x.queries.size < 2 ^ 60) :
    let u := lowerBoundK.run [.bytes (slots x.keys), .bytes (slots x.queries)]
    u.ok = true ∧ u.bufs.get 0 = slots (lowerBounds x) ∧ u.used = 8 * x.queries.size + 576 := by
  obtain ⟨s, hs, ok, v0, v1, b0, hu⟩ := start_ok (slots x.keys) (slots x.queries)
    (by rw [size_slots]; omega) (by rw [size_slots]; omega)
  rw [run_eq, hs]
  have h0 : inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)] 0 = slots x.keys := rfl
  have h1 : inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)] 1 = slots x.queries := rfl
  generalize inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)] = inp at *
  rw [size_slots] at v0 v1 b0 hu
  obtain ⟨r1, r2, r3, r4⟩ := body_ok (inp := inp) hN hM (by rw [h0, size_slots])
    (by rw [h1, size_slots]) ok v0 v1 b0 (r := fun i => firstGE x.keys (val x.queries i) 0)
    (fun i hi => by
      have e : Qs inp i = (box32 (val x.queries i).toBitVec).toNat := by
        rw [Qs, h1, rd_slots _ hi]; rfl
      rw [e]; exact slots_split x.sorted _ h0)
  refine ⟨r1, ?_, by rw [r3, hu]; omega⟩
  rw [slots, _root_.LowerBound.lowerBounds_size]
  refine eq_packW (w := .i64) (by decide) r2 fun i hi => ?_
  rw [r4 i hi, _root_.LowerBound.lowerBounds_val x hi]; rfl

/-- **Task 3, all queries.** For all sorted keys and all queries whose payloads fit a pointer,
`lowerBoundK` returns the payload of the answer of the unchanged naive program. -/
theorem lowerBound_denote (x : Input) (hN : x.keys.size < 2 ^ 60) (hM : x.queries.size < 2 ^ 60) :
    lowerBoundK.inBounds [.bytes (slots x.keys), .bytes (slots x.queries)] = true ∧
      lowerBoundK.denote [.bytes (slots x.keys), .bytes (slots x.queries)] =
        .buf (slots (lowerBounds x)) :=
  have h := lowerBound_run x hN hM
  ⟨h.1, (denote_eq _).trans (congrArg Res.buf h.2.1)⟩

/-! ## One query -/

theorem one_ok {inp : Nat → ByteArray} {s : St} {N r : Nat} {q : BitVec 32} (hN : N < 2 ^ 60)
    (h0 : (inp 0).size = N * 8) (ok : s.ok = true) (v0 : V s 0 (N * 8))
    (vq : s.vars.get (.int .i32, 1) = q) (S : Split (Ks inp) N (box32 q).toNat r) :
    let u := firstGEK.body.exec inp s
    u.ok = true ∧ V u 13 r := by
  let qe : Exp .i64 := .bin .shl (.conv false .i64 (.var (w := .i32) 1)) (c64 1) + c64 1
  let l : List Stmt := [set 2 (shr (v64 0) 3), set 12 qe]
  let step := block (halve ++ [probe, set 13 (move (v64 6))])
  let last : Stmt := .ite (.cmp .eq (v64 2) (c64 0)) .skip
    (block [.load .i64 10 (.inp 0) (at8 (v64 13)), set 13 (move (c64 1))])
  let s1 := s.setVar (.i64, 2) ((shr (v64 0) 3).eval s.vars)
  let s2 := s1.setVar (.i64, 12) (qe.eval s1.vars)
  have p2 : V s1 2 N := V.same ((v0.ev.lshr (k := 3) (by omega)).trans (by omega))
  have hq : qe.eval s1.vars = box32 q := by
    have : s1.vars.get (.int .i32, 1) = q := (setVar_ne s _ (by simp)).trans vq
    show ((s1.vars.get (.int .i32, 1)).setWidth 64 <<< (1#64).toNat) + 1#64 = _
    rw [this]; exact box32_eq q
  have q12 : V s2 12 (box32 q).toNat := V.same (congrArg BitVec.toNat hq)
  have q2 : V s2 2 N := p2.ne (by omega)
  let s3 := (block levels).exec inp s2
  obtain ⟨o3, w4⟩ := levels_ok (inp := inp) (s := s2) ok q2
  have w2 : V s3 2 N := q2.exec (by simp [Stmt.assigned, block, levels, levelStep, set])
  have w12 : V s3 12 (box32 q).toNat :=
    q12.exec (by simp [Stmt.assigned, block, levels, levelStep, set])
  let s4 := s3.setVar (.i64, 5) (s3.vars.get (.i64, 2))
  let s5 := s4.setVar (.i64, 13) (0#64)
  have y5 : V s5 5 (len N 0) := (V.same (s := s3) w2).ne (by omega)
  have y13 : V s5 13 (base (Ks inp) N (box32 q).toNat 0) := V.same (s := s4) rfl
  have y2 : V s5 2 N := (w2.ne (by omega)).ne (by omega)
  have y4 : V s5 4 (cnt N 64) := (w4.ne (by omega)).ne (by omega)
  have y12 : V s5 12 (box32 q).toNat := (w12.ne (by omega)).ne (by omega)
  let c6 := Stmt.for_ 8 (c64 0) (v64 4) (c64 1) step
  let s6 := c6.exec inp s5
  have hL := _root_.LowerBound.cnt_le N 64
  have H6 : s6.ok = true ∧ V s6 5 (len N (cnt N 64)) ∧
      V s6 13 (base (Ks inp) N (box32 q).toNat (cnt N 64)) := by
    have key := for_rule (inp := inp) (x := 8) (lo := c64 0) (hi := v64 4) (step := c64 1)
      (body := step) (s := s5) (fun k t => V t 5 (len N k) ∧
        V t 13 (base (Ks inp) N (box32 q).toNat k))
      (.lit 0 (by omega)) y4.ev (.lit 1 (by omega)) (by omega) (by omega) o3
      (fun k t a h => ⟨h.1.ne (by omega), h.2.ne (by omega)⟩) ⟨y5, y13⟩ ?_
    · rw [trip_one] at key; exact key
    · intro k t hk ⟨P5, P13⟩ ht A _
      rw [Nat.zero_add, Nat.mul_one] at hk
      have t12 : V t 12 (box32 q).toNat := y12.around A (by omega)
        (by simp [Stmt.assigned, step, block, halve, probe, set])
      have hl := (_root_.LowerBound.cnt_spec N 64).2.2 k hk
      obtain ⟨g6, g5⟩ := halve_ok (inp := inp) P5
      have g12 : V ((block halve).exec inp t) 12 (box32 q).toNat :=
        t12.exec (by simp [Stmt.assigned, block, halve, set])
      have g13 : V ((block halve).exec inp t) 13 (base (Ks inp) N (box32 q).toNat k) :=
        P13.exec (by simp [Stmt.assigned, block, halve, set])
      have gok : ((block halve).exec inp t).ok = true := ht
      have ex : step.exec inp t = _ := exec_append inp halve [probe, set 13 (move (v64 6))] t
      generalize (block halve).exec inp t = u at g6 g5 g12 g13 gok ex
      obtain ⟨i1, i2, i3⟩ := _root_.LowerBound.base_spec S k (by omega)
      obtain ⟨l1, l2⟩ := look (inp := inp) (t := u)
        (i := base (Ks inp) N (box32 q).toNat k + len N k / 2 - 1)
        (d := len N k / 2) (d' := v64 6) (off := v64 13 + v64 6 - c64 1) hN h0 g12 g13
        ((g13.ev.add g6.ev (by omega)).sub (.lit 1 (by omega)) (by omega)) (by omega)
        (fun x => (g6.ne (by omega)).ev) (by omega)
      rw [ex.trans (exec_cons l1 rfl)]
      exact ⟨gok, (g5.ne (by omega)).ne (by omega), V.same l2⟩
  have z2 : V s6 2 N := y2.exec (c := c6) (by simp [Stmt.assigned, c6, step, block, halve, probe, set])
  have z12 : V s6 12 (box32 q).toNat :=
    y12.exec (c := c6) (by simp [Stmt.assigned, c6, step, block, halve, probe, set])
  have e : firstGEK.body.exec inp s = last.exec inp s6 := by
    refine (exec_append inp (l ++ levels) [set 5 (v64 2), set 13 (c64 0), c6, last] s).trans ?_
    rw [exec_append inp l levels s]; rfl
  have e' : last.exec inp s6 = if N = 0 then _ else _ :=
    exec_ite (EvN.eq z2.ev (.lit 0 (by omega)))
  intro u
  have eu : u = last.exec inp s6 := e
  rw [eu, e']
  by_cases hz : N = 0
  · rw [ite_eq_left hz]
    have hc := _root_.LowerBound.base_spec S _ (Nat.le_refl _)
    have := S.le
    exact ⟨H6.1, (show V s6 13 _ from H6.2.2).trans (by omega)⟩
  · rw [ite_eq_right hz]
    obtain ⟨i1, i2⟩ := _root_.LowerBound.base_final S (by omega) (by omega)
    obtain ⟨l1, l2⟩ := look (inp := inp) (t := s6) (d := 1) (d' := c64 1) (off := v64 13) hN h0 z12
      H6.2.2 H6.2.2.ev i1 (fun x => .lit 1 (by omega)) (by omega)
    rw [i2] at l2
    rw [exec_cons l1 rfl]
    exact ⟨H6.1, V.same l2⟩

theorem one_run_eq (xs : List Arg) :
    firstGEK.run xs = firstGEK.body.exec (inputBuf xs) (firstGEK.start xs) := rfl

theorem one_denote_eq (xs : List Arg) :
    firstGEK.denote xs = .word .i64 ((firstGEK.run xs).vars.get (.i64, 13)) := rfl

theorem one_used_eq (xs : List Arg) : firstGEK.used xs = (firstGEK.start xs).used :=
  exec_used (inputBuf xs) firstGEK.body (by decide) (firstGEK.start xs)

theorem one_start (a : ByteArray) (q : BitVec 32) (ha : a.size < 2 ^ 63) :
    ∃ s, firstGEK.start [.bytes a, .word .i32 q] = s ∧ s.ok = true ∧ V s 0 a.size ∧
      s.vars.get (.int .i32, 1) = q ∧ s.used = 0 := by
  have v0 : (BitVec.ofNat 64 a.size).toNat = a.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨_, rfl, rfl, v0, rfl, rfl⟩

/-- **Task 3, one query.** For sorted keys whose payload fits a pointer and every `q`, `firstGEK`
returns the index that the unchanged `firstGE` finds. -/
theorem firstGE_denote (keys : Array UInt32)
    (hs : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]) (q : UInt32)
    (hN : keys.size < 2 ^ 60) :
    firstGEK.inBounds [.bytes (slots keys), .word .i32 q.toBitVec] = true ∧
      firstGEK.denote [.bytes (slots keys), .word .i32 q.toBitVec] =
        .word .i64 (BitVec.ofNat 64 (firstGE keys q 0)) := by
  obtain ⟨s, es, ok, v0, vq, _⟩ := one_start (slots keys) q.toBitVec (by rw [size_slots]; omega)
  have h0 : inputBuf [.bytes (slots keys), .word .i32 q.toBitVec] 0 = slots keys := rfl
  have hb : ∀ xs, firstGEK.inBounds xs = (firstGEK.run xs).ok := fun _ => rfl
  rw [hb, one_denote_eq, one_run_eq, es]
  generalize inputBuf [.bytes (slots keys), .word .i32 q.toBitVec] = inp at *
  rw [size_slots] at v0
  obtain ⟨r1, r2⟩ := one_ok (inp := inp) hN (by rw [h0, size_slots]) ok v0 vq (slots_split hs q h0)
  have hr := (_root_.LowerBound.firstGE_go keys q 0 (Nat.zero_le _)).2.1
  have v : (BitVec.ofNat 64 (firstGE keys q 0)).toNat = firstGE keys q 0 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨r1, congrArg (Res.word .i64) (BitVec.eq_of_toNat_eq (r2.trans v.symm))⟩

/-! ## The machine versions -/

theorem firstGEK_check : firstGEK.check = true := by decide
theorem lowerBoundK_check : lowerBoundK.check = true := by decide

/-- **One query on the machine.** In every module that contains `lower firstGEK`, from every
well-formed state where the payload of `keys` lies at `p`, the call returns the naive index for all
large fuels. The live blocks are the same as before and keep their bytes. -/
theorem firstGE_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M firstGEK) (st : ExecState)
    (hm : WF st.mem) (keys : Array UInt32)
    (hs : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]) (q : UInt32) (p : BitVec 64)
    (hb : Borrowed st.mem p (slots keys)) (hr : A.Room 0 st.mem) :
    ∃ F m', (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = st.mem.allocs) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc (.int .i64) "k1_first_ge"
          [.ptr p, .bits .i64 (BitVec.ofNat 64 (slots keys).size), .bits .i32 q.toBitVec] A.oracle =
        .inr (bindReg { st with mem := m' } dst
          (.bits .i64 (BitVec.ofNat 64 (firstGE keys q 0)))) := by
  have hz := hb.small
  rw [size_slots] at hz
  have h := firstGE_denote keys hs q (by omega)
  have hu : firstGEK.used [.bytes (slots keys), .word .i32 q.toBitVec] = 0 := by
    obtain ⟨s, es, _, _, _, u⟩ := one_start (slots keys) q.toBitVec hb.small
    rw [one_used_eq, es, u]
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A firstGEK M firstGEK_check hM st hm
    (.bytes (slots keys) p hb (.word .i32 q.toBitVec .nil)) h.1 (hu ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, rfl, k1⟩ := h1
  exact ⟨F, m', ⟨k0, k1⟩, run⟩

/-- **All queries on the machine.** In every module that contains `lower lowerBoundK`, from every
well-formed state where the payloads of the keys and the queries lie at `p` and `q`, for every
allocator with room: the call returns, for all large fuels, a pointer to a new block that holds the
payload of the naive answer. No block that was live before has changed, and the scratch buffer is
freed. -/
theorem lowerBound_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M lowerBoundK)
    (st : ExecState) (hm : WF st.mem) (x : Input) (p q : BitVec 64)
    (hp : Borrowed st.mem p (slots x.keys)) (hq : Borrowed st.mem q (slots x.queries))
    (hr : A.Room (8 * x.queries.size + 576) st.mem) :
    ∃ F k m',
      (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = k :: st.mem.allocs ∧ Sane k ∧
        (∀ k' ∈ st.mem.allocs, Apart k k') ∧ A.Heap k ∧
        (slots (lowerBounds x)).size ≤ k.size ∧ Holds m' k.base (slots (lowerBounds x))) ∧
      ∀ f, F ≤ f → ∀ dst,
        runCallWith M f st (some dst) .ccc ptrTy "k1_lower_bound"
            [.ptr p, .bits .i64 (BitVec.ofNat 64 (slots x.keys).size),
              .ptr q, .bits .i64 (BitVec.ofNat 64 (slots x.queries).size)] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr (BitVec.ofNat 64 k.base))) := by
  have z0 := hp.small
  have z1 := hq.small
  rw [size_slots] at z0 z1
  have h := lowerBound_denote x (by omega) (by omega)
  have hu : lowerBoundK.used [.bytes (slots x.keys), .bytes (slots x.queries)] =
      8 * x.queries.size + 576 := (lowerBound_run x (by omega) (by omega)).2.2
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A lowerBoundK M lowerBoundK_check hM st hm
    (.bytes (slots x.keys) p hp (.bytes (slots x.queries) q hq .nil)) h.1 (hu ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, k, rfl, k1, k2, k3, k4, k5⟩ := h1
  exact ⟨F, k, m', ⟨k0, k1, k2, k3, k4, k5⟩, run⟩

/-! ## The premises hold on a concrete input -/

def small : Input where
  keys := #[2, 5, 5, 4294967295]
  queries := #[5, 0, 4294967295, 6, 3]
  sorted := fun i h => by
    have h' : i + 1 < 4 := h
    match i, h' with
    | 0, _ => exact (by decide : (2 : UInt32) ≤ 5)
    | 1, _ => exact (by decide : (5 : UInt32) ≤ 5)
    | 2, _ => exact (by decide : (5 : UInt32) ≤ 4294967295)

/-- Read-only blocks at 4096 and 8192 with the two payloads. -/
def smallMem : ByteMem :=
  { cells := (List.range 32).map (fun i => (4096 + i, .init (getB (slots small.keys) i).toBitVec)) ++
      (List.range 40).map (fun i => (8192 + i, .init (getB (slots small.queries) i).toBitVec))
    allocs := [⟨4096, 32, 8, false⟩, ⟨8192, 40, 8, false⟩]
    nextAlloc := 8232 }

theorem smallMem_wf : WF smallMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by decide, by decide, by decide⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide, by decide, by decide⟩,
    List.pairwise_cons.2 ⟨fun k h => by obtain rfl := List.mem_singleton.mp h; unfold Apart; decide,
      List.pairwise_singleton _ _⟩⟩

theorem small_keys : Borrowed smallMem 4096 (slots small.keys) :=
  ⟨by decide +kernel, fun _ => ⟨_, List.mem_cons_self, by decide, by decide +kernel⟩,
    show ∀ i, i < 32 → smallMem.readByte (4096 + i) = .init (getB (slots small.keys) i).toBitVec by
      decide +kernel⟩

theorem small_queries : Borrowed smallMem 8192 (slots small.queries) :=
  ⟨by decide +kernel, fun _ => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by decide,
      by decide +kernel⟩,
    show ∀ i, i < 40 → smallMem.readByte (8192 + i) = .init (getB (slots small.queries) i).toBitVec by
      decide +kernel⟩

theorem smallMem_room : bump.Room 616 smallMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h; decide, by decide⟩

/-- Every premise of `lowerBound_machine` is discharged; the answer is `#[1, 0, 3, 3, 1]`. -/
theorem lowerBound_machine_small : ∃ (F : Nat) (k : AllocBlock) (m' : ByteMem),
    Holds m' k.base (slots #[1, 0, 3, 3, 1]) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule lowerBoundK) f { mem := smallMem } (some dst) .ccc ptrTy
          "k1_lower_bound" [.ptr 4096, .bits .i64 32, .ptr 8192, .bits .i64 40] bump.oracle =
        .inr (bindReg { mem := m' } dst (.ptr (BitVec.ofNat 64 k.base))) := by
  have hv : lowerBounds small = #[1, 0, 3, 3, 1] := by decide +kernel
  obtain ⟨F, k, m', h, run⟩ := lowerBound_machine bump (lowerModule lowerBoundK)
    (lowerModule_hosts lowerBoundK_check) { mem := smallMem } smallMem_wf small 4096 8192
    small_keys small_queries smallMem_room
  exact ⟨F, k, m', hv ▸ h.2.2.2.2.2.2, run⟩

#print axioms firstGE_denote
#print axioms firstGE_machine
#print axioms lowerBound_denote
#print axioms lowerBound_machine
#print axioms lowerBound_machine_small

end LeanNative.Loop.LowerBound
