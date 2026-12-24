import LeanNative.Roadmap.Loop.Par
import LeanNative.Roadmap.Loop.Into
import LeanNative.Roadmap.Loop.LowerProof

/-!
# The static check is sound: one round in two states

`flow_sim`: a round that `Stmt.flow` accepts, run in two states that agree on the readable variables
and on the slice of the round, ends in two states that agree again. It changes no protected
variable, and no byte of buffer 0 outside the slice.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

/-! ## Expressions -/

theorem Exp.within_eval {D : List Var} {a b : Env} (h : ∀ v ∈ D, a.get v = b.get v) :
    ∀ {w : IntWidth} (e : Exp w), e.within D = true → e.eval a = e.eval b := by
  intro w e
  induction e with
  | lit v => intro _; rfl
  | var i => intro hi; exact h _ (List.contains_iff_mem.mp hi)
  | bin op x y ihx ihy | cmp op x y ihx ihy =>
    intro hi
    simp only [Exp.within, Bool.and_eq_true] at hi
    unfold Exp.eval; rw [ihx hi.1, ihy hi.2]
  | sel c x y ihc ihx ihy =>
    intro hi
    simp only [Exp.within, Bool.and_eq_true] at hi
    simp only [Exp.eval, ihc hi.1.1, ihx hi.1.2, ihy hi.2]
  | conv s w x ih | popcount x ih =>
    intro hi
    unfold Exp.eval; rw [ih hi]

theorem Exp.within_mono {D D' : List Var} (h : ∀ v ∈ D, v ∈ D') : ∀ {w : IntWidth} (e : Exp w),
    e.within D = true → e.within D' = true := by
  intro w e
  induction e with
  | lit v => intro _; rfl
  | var i => intro hi; exact List.contains_iff_mem.mpr (h _ (List.contains_iff_mem.mp hi))
  | bin op x y ihx ihy | cmp op x y ihx ihy =>
    intro hi
    simp only [Exp.within, Bool.and_eq_true] at hi ⊢
    exact ⟨ihx hi.1, ihy hi.2⟩
  | sel c x y ihc ihx ihy =>
    intro hi
    simp only [Exp.within, Bool.and_eq_true] at hi ⊢
    exact ⟨⟨ihc hi.1.1, ihx hi.1.2⟩, ihy hi.2⟩
  | conv s w x ih | popcount x ih => intro hi; exact ih hi

theorem VExp.within_eval {D : List Var} {a b : Env} (h : ∀ v ∈ D, a.get v = b.get v) :
    ∀ {n : Nat} {w : IntWidth} (e : VExp n w), e.within D = true → e.eval a = e.eval b := by
  intro n w e
  induction e with
  | splat e => intro hi; simp only [VExp.eval, e.within_eval h hi]
  | var i => intro hi; exact h _ (List.contains_iff_mem.mp hi)
  | bin op x y ihx ihy | shuffle m x y ihx ihy =>
    intro hi
    simp only [VExp.within, Bool.and_eq_true] at hi
    simp only [VExp.eval, ihx hi.1, ihy hi.2]
  | clmul _ x y ihx ihy | compress x y ihx ihy =>
    intro hi
    simp only [VExp.within, Bool.and_eq_true] at hi
    simp only [VExp.eval, ihx hi.1, ihy hi.2]
    rfl
  | sel op x y t e ihx ihy iht ihe =>
    intro hi
    simp only [VExp.within, Bool.and_eq_true] at hi
    simp only [VExp.eval, ihx hi.1.1.1, ihy hi.1.1.2, iht hi.1.2, ihe hi.2]

theorem ub_top {n : Nat} (v : BitVec n) : v.toNat ≤ 2 ^ n - 1 := by have := v.isLt; omega

theorem Exp.ub_ok {U : List (Nat × Nat)} {env : Env}
    (h : ∀ y k, U.lookup y = some k → (env.get (.i64, y)).toNat ≤ k) :
    ∀ {w : IntWidth} (e : Exp w), (e.eval env).toNat ≤ e.ub U := by
  intro w e
  induction e with
  | lit v => unfold Exp.ub; exact Nat.le_refl _
  | @var w i =>
    have ht := ub_top (env.get (.int w, i))
    cases w <;> unfold Exp.ub <;> try exact ht
    refine Nat.le_min.mpr ⟨?_, ht⟩
    cases e : U.lookup i with
    | none => exact ht
    | some k => exact h i k e
  | @bin w op x y ihx ihy =>
    have ht := ub_top ((Exp.bin op x y).eval env)
    have hx := x.eval env |>.isLt
    unfold Exp.ub
    split
    · rename_i e; cases e
    · rename_i e; cases e
    · rename_i a b e; cases e
      simp only []
      split
      · refine Nat.le_trans ?_ (Nat.add_le_add ihx ihy)
        simp only [Exp.eval, BinOp.eval, BitVec.toNat_add]; exact Nat.mod_le _ _
      · exact ht
    · rename_i a b e; cases e
      simp only []
      split
      · refine Nat.le_trans ?_ (Nat.mul_le_mul ihx ihy)
        simp only [Exp.eval, BinOp.eval, BitVec.toNat_mul]; exact Nat.mod_le _ _
      · exact ht
    · rename_i a k e; cases e
      simp only []
      split
      · refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ ihx)
        simp only [Exp.eval, BinOp.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        exact Nat.mod_le _ _
      · exact ht
    · rename_i a b e; cases e
      simp only [Exp.eval, BinOp.eval, BitVec.toNat_and]
      exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left ihx, Nat.le_trans Nat.and_le_right ihy⟩
    · rename_i a m e; cases e
      simp only [Exp.eval, BinOp.eval, BitVec.toNat_umod]
      split
      · rename_i h0; rw [h0, Nat.mod_zero]; exact ihx
      · have := Nat.mod_lt (a.eval env).toNat (Nat.pos_of_ne_zero ‹_›)
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) ihx, by omega⟩
    · rename_i a b e; cases e
      simp only [Exp.eval, BinOp.eval, BitVec.toNat_udiv]
      exact Nat.le_trans (Nat.div_le_self _ _) ihx
    · rename_i a b e; cases e
      simp only [Exp.eval, BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self _ _) ihx
    · rename_i e; cases e
    · rename_i e; cases e
    · exact ht
  | cmp op x y ihx ihy => unfold Exp.ub; exact ub_top _
  | sel c x y ihc ihx ihy =>
    unfold Exp.ub
    simp only [Exp.eval]
    split
    · exact Nat.le_trans ihx (Nat.le_max_left _ _)
    · exact Nat.le_trans ihy (Nat.le_max_right _ _)
  | conv s w' x ih =>
    cases s <;> unfold Exp.ub
    · refine Nat.le_min.mpr ⟨?_, ub_top _⟩
      simp only [Exp.eval, Bool.false_eq_true, ite_false, BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) ih
    · exact ub_top _
  | popcount x ih => unfold Exp.ub; exact ub_top _

theorem slot_ok {x s : Nat} {env : Env} {w : IntWidth} (e : Exp w) {r : Exp w}
    (h : slot x s e = some r) :
    (e.eval env).toNat = ((env.get (.i64, x)).toNat * s + (r.eval env).toNat) % 2 ^ w.bits := by
  fun_induction slot x s e with
  | case1 w i hc =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    cases h
    show _ = (_ * 1 + 0) % _
    rw [Nat.mul_one, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  | case3 w i v hc =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    cases h
    show _ = (_ + 0) % _
    simp only [Exp.eval, BinOp.eval, Nat.add_zero, BitVec.toNat_mul]
  | case5 w i v hc =>
    obtain ⟨rfl, rfl, h1, rfl⟩ := hc
    cases h
    show _ = (_ + 0) % _
    simp only [Exp.eval, BinOp.eval, Nat.add_zero, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show v.toNat < IntWidth.i64.bits from h1)]
  | case7 w a b e he iha =>
    cases h
    simp only [Exp.eval, BinOp.eval, BitVec.toNat_add, iha he]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  | case8 w a b hn iha ihb =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    simp only [Exp.eval, BinOp.eval, BitVec.toNat_add, ihb he]
    rw [Nat.add_mod_mod, Nat.add_mod_mod]
    congr 1; omega
  | _ => cases h

theorem inSlot_ok {x s : Nat} {U : List (Nat × Nat)} {off : Exp .i64} {n : Nat}
    (h : inSlot x s U off n = true) {env : Env} {i : Nat}
    (hU : ∀ y k, U.lookup y = some k → (env.get (.i64, y)).toNat ≤ k)
    (hx : env.get (.i64, x) = BitVec.ofNat 64 i) (hi : i < 2 ^ 64) (hs : i * s + s < 2 ^ 63) :
    ∃ e, (off.eval env).toNat = i * s + e ∧ e + n ≤ s := by
  unfold inSlot at h
  split at h
  · rename_i r hr
    have h := of_decide_eq_true h
    have h1 := slot_ok (env := env) off hr
    have h2 := r.ub_ok hU
    have h3 : (env.get (.i64, x)).toNat = i := by
      rw [hx]; exact Nat.mod_eq_of_lt hi
    rw [h3] at h1
    refine ⟨(r.eval env).toNat, ?_, by omega⟩
    rw [h1]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  · cases h

/-! ## Bytes -/

/-- `n` bytes of `A` from `p` on are those of `B` from `q` on. -/
def Agree (A B : ByteArray) (p q n : Nat) : Prop := ∀ e, e < n → getB A (p + e) = getB B (q + e)

theorem Agree.readLE {A B : ByteArray} {p q s : Nat} (h : Agree A B p q s) : ∀ {n e : Nat},
    e + n ≤ s → readLE A (p + e) n = readLE B (q + e) n := by
  intro n
  induction n with
  | zero => intro e _; rfl
  | succ n ih =>
    intro e he
    simp only [Loop.readLE, h e (by omega), Nat.add_assoc, ih (e := e + 1) (by omega)]

theorem Agree.setB {A B : ByteArray} {p q s e : Nat} (h : Agree A B p q s) (v : UInt8)
    (he : e < s) (hA : p + s ≤ A.size) (hB : q + s ≤ B.size) :
    Agree (setB A (p + e) v) (setB B (q + e) v) p q s := by
  intro j hj
  rw [getB_setB _ _ _ _ (by omega), getB_setB _ _ _ _ (by omega), h j hj]
  by_cases hc : j = e
  · subst hc; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Agree.writeLE {A B : ByteArray} {p q s : Nat} (h : Agree A B p q s)
    (hA : p + s ≤ A.size) (hB : q + s ≤ B.size) : ∀ {n e : Nat} (v : Nat), e + n ≤ s →
    Agree (writeLE A (p + e) n v) (writeLE B (q + e) n v) p q s := by
  intro n
  induction n generalizing A B with
  | zero => intro e v _; exact h
  | succ n ih =>
    intro e v he
    simp only [Loop.writeLE, Nat.add_assoc]
    exact ih (h.setB _ (by omega) hA hB) (by rw [size_setB]; exact hA)
      (by rw [size_setB]; exact hB) _ (by omega)

theorem Agree.writeWords {A B : ByteArray} {p q s : Nat} (h : Agree A B p q s)
    (hA : p + s ≤ A.size) (hB : q + s ≤ B.size) {n : Nat} : ∀ {vs : List Nat} {e : Nat},
    e + vs.length * n ≤ s →
    Agree (writeWords A (p + e) n vs) (writeWords B (q + e) n vs) p q s := by
  intro vs
  induction vs generalizing A B with
  | nil => intro e _; exact h
  | cons v vs ih =>
    intro e he
    rw [List.length_cons, Nat.succ_mul] at he
    simp only [Loop.writeWords, Nat.add_assoc]
    exact ih (h.writeLE hA hB v (by omega)) (by rw [size_writeLE]; exact hA)
      (by rw [size_writeLE]; exact hB) (by omega)

theorem par_getB_writeLE_out {A : ByteArray} {n : Nat} : ∀ {o v j : Nat}, o + n ≤ A.size →
    (j < o ∨ o + n ≤ j) → getB (writeLE A o n v) j = getB A j := by
  induction n generalizing A with
  | zero => intro o v j _ _; rfl
  | succ n ih =>
    intro o v j hA hj
    rw [writeLE, ih (by rw [size_setB]; omega) (by omega), getB_setB _ _ _ _ (by omega),
      ite_eq_right (by omega)]

theorem getB_writeWords_out {A : ByteArray} {n : Nat} : ∀ {vs : List Nat} {o j : Nat},
    o + vs.length * n ≤ A.size → (j < o ∨ o + vs.length * n ≤ j) →
    getB (writeWords A o n vs) j = getB A j := by
  intro vs
  induction vs generalizing A with
  | nil => intro o j _ _; rfl
  | cons v vs ih =>
    intro o j hA hj
    rw [List.length_cons, Nat.succ_mul] at hA hj
    rw [writeWords, ih (by rw [size_writeLE]; omega) (by omega),
      par_getB_writeLE_out (by omega) (by omega)]

/-! ## Two states -/

/-- The round `i` with index variable `x` and `s` bytes a slice. The second state has a buffer that
begins at byte `d`, and `f` changes the offsets for it; `f` may use variable `q`, which holds `L`. -/
structure Ctx where
  (x s i d q : Nat)
  L : BitVec 64
  f : Exp .i64 → Exp .i64

structure Ctx.OK (c : Ctx) : Prop where
  hi : c.i < 2 ^ 64
  small : c.i * c.s + c.s < 2 ^ 63
  le : c.d ≤ c.i * c.s
  hf : ∀ (env : Env) (off : Exp .i64), env.get (.i64, c.q) = c.L →
    ((c.f off).eval env).toNat = ((off.eval env).toNat + (2 ^ 64 - c.d)) % 2 ^ 64

/-- `o` is a failure from before the round. -/
structure Sim (c : Ctx) (o : Bool) (g : Known) (a b : St) : Prop where
  ix : a.vars.get (.i64, c.x) = BitVec.ofNat 64 c.i
  lo : b.vars.get (.i64, c.q) = c.L
  vars : ∀ v ∈ g.D, a.vars.get v = b.vars.get v
  ub : ∀ y k, g.U.lookup y = some k → (a.vars.get (.i64, y)).toNat ≤ k
  bufs : ∀ n ∈ g.B, n ≠ 0 ∧ a.bufs.get n = b.bufs.get n
  sa : c.i * c.s + c.s ≤ (a.bufs.get 0).size
  sb : c.i * c.s - c.d + c.s ≤ (b.bufs.get 0).size
  win : Agree (a.bufs.get 0) (b.bufs.get 0) (c.i * c.s) (c.i * c.s - c.d) c.s
  ok : b.ok = (o && a.ok)

structure KOk (c : Ctx) (g : Known) : Prop where
  x : (.i64, c.x) ∈ g.F
  q : (.i64, c.q) ∈ g.F
  u : ∀ y k, g.U.lookup y = some k → (.i64, y) ∈ g.F

/-- What a round leaves alone. -/
structure Stay (F : List Var) (p s : Nat) (a a' : St) : Prop where
  vars : ∀ v ∈ F, a'.vars.get v = a.vars.get v
  out : ∀ j, j < p ∨ p + s ≤ j → getB (a'.bufs.get 0) j = getB (a.bufs.get 0) j

theorem Stay.refl (F : List Var) (p s : Nat) (a : St) : Stay F p s a a := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Stay.trans {F : List Var} {p s : Nat} {a b c : St} (h : Stay F p s a b)
    (h' : Stay F p s b c) : Stay F p s a c :=
  ⟨fun v hv => (h'.vars v hv).trans (h.vars v hv), fun j hj => (h'.out j hj).trans (h.out j hj)⟩

theorem Stay.need (F : List Var) (p s : Nat) (a : St) (q : Bool) : Stay F p s a (a.need q) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Stay.setVar {F : List Var} {p s : Nat} (a : St) {v : Var} (u : v.1.Val) (h : v ∉ F) :
    Stay F p s a (a.setVar v u) :=
  ⟨fun _ hw => Env.get_set_ne _ _ fun e => h (e ▸ hw), fun _ _ => rfl⟩

theorem ne_of_mem {F : List Var} {u v : Var} (h : u ∈ F) (hv : v ∉ F) : u ≠ v :=
  fun e => hv (e ▸ h)

variable {c : Ctx} {o : Bool} {g : Known} {a b : St}

theorem Sim.setVar (h : Sim c o g a b) (hk : KOk c g) {v : Var} (hv : v ∉ g.F) (u : v.1.Val) :
    Sim c o { g with D := v :: g.D } (a.setVar v u) (b.setVar v u) where
  ix := (Env.get_set_ne _ _ (ne_of_mem hk.x hv)).trans h.ix
  lo := (Env.get_set_ne _ _ (ne_of_mem hk.q hv)).trans h.lo
  vars w hw := by
    by_cases e : w = v
    · subst e; simp only [St.setVar, Env.get_set_same]
    · simp only [St.setVar, Env.get_set_ne _ _ e]
      exact h.vars w ((List.mem_cons.mp hw).resolve_left e)
  ub y k hy := by
    simp only [St.setVar]
    rw [Env.get_set_ne _ _ (ne_of_mem (hk.u y k hy) hv)]; exact h.ub y k hy
  bufs := h.bufs
  sa := h.sa
  sb := h.sb
  win := h.win
  ok := h.ok

theorem Sim.need (h : Sim c o g a b) (p : Bool) : Sim c o g (a.need p) (b.need p) :=
  { h with ok := by simp only [St.need, h.ok, Bool.and_assoc] }

theorem Sim.less (h : Sim c o g a b) {D : List Var} (hD : ∀ v ∈ D, v ∈ g.D) :
    Sim c o { g with D := D } a b := { h with vars := fun v hv => h.vars v (hD v hv) }

theorem KOk.withD (h : KOk c g) (D : List Var) : KOk c { g with D := D } := ⟨h.x, h.q, h.u⟩

/-- The offset of an access, seen from both states. -/
theorem Sim.off (h : Sim c o g a b) (hc : c.OK) {off : Exp .i64} (ho : off.within g.D = true)
    {n : Nat} (hs : inSlot c.x c.s g.U off n = true) :
    ∃ e, (off.eval a.vars).toNat = c.i * c.s + e ∧
      ((c.f off).eval b.vars).toNat = c.i * c.s - c.d + e ∧ e + n ≤ c.s := by
  obtain ⟨e, h1, h2⟩ := inSlot_ok hs h.ub h.ix hc.hi hc.small
  refine ⟨e, h1, ?_, h2⟩
  have := hc.le
  have := hc.small
  rw [hc.hf _ _ h.lo, ← off.within_eval h.vars ho, h1,
    show c.i * c.s + e + (2 ^ 64 - c.d) = (c.i * c.s - c.d + e) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem Known.set_some {v : Var} {D : List Var} (h : g.set v = some D) :
    v ∉ g.F ∧ D = v :: g.D := by
  unfold Known.set at h
  split at h
  · cases h
  · rename_i hn
    exact ⟨fun hm => hn (List.contains_iff_mem.mpr hm), (Option.some.inj h).symm⟩

/-- Everything `flow_sim` says about the states after a statement. -/
structure After (c : Ctx) (o : Bool) (g : Known) (D : List Var) (a b a' b' : St) : Prop where
  sim : Sim c o { g with D := D } a' b'
  sa : Stay g.F (c.i * c.s) c.s a a'
  sb : Stay g.F (c.i * c.s - c.d) c.s b b'

/-- A write of the words `vs` at `o`, `k` bytes each; `p` is one more condition. -/
def St.wr (s : St) (n k : Nat) (vs : List Nat) (p : Bool) (o : Nat) : St :=
  if (decide (o + vs.length * k ≤ (s.bufs.get n).size) && p) = true then
    { s with bufs := s.bufs.modify n fun a => writeWords a o k vs }
  else s.need false

theorem get_wr {s : St} {n k o : Nat} {vs : List Nat} (hk : 0 < vs.length * k)
    (h : o + vs.length * k ≤ (s.bufs.get n).size) (m : Nat) :
    Bufs.get (s.bufs.modify n fun a => writeWords a o k vs) m =
      if m = n then writeWords (s.bufs.get n) o k vs else s.bufs.get m := by
  rw [get_modify _ _ _ _ (lt_of_get_size (by omega))]

theorem Sim.wr (h : Sim c o g a b) (hc : c.OK) {n k : Nat} {vs : List Nat} {p : Bool}
    {off : Exp .i64} (ho : off.within g.D = true)
    (hb : g.buf c.x c.s n off (vs.length * k) = true) (hp : p = true → 0 < vs.length * k) :
    After c o g g.D a b (a.wr n k vs p (off.eval a.vars).toNat)
      (b.wr n k vs p ((if n = 0 then c.f off else off).eval b.vars).toNat) := by
  have no : After c o g g.D a b (a.need false) (b.need false) :=
    ⟨h.need false, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  cases p with
  | false => simpa only [St.wr, Bool.and_false, Bool.false_eq_true, ite_false] using no
  | true =>
  have hk := hp rfl
  by_cases hn : n = 0
  · subst hn
    simp only [Known.buf, ite_true] at hb ⊢
    obtain ⟨e, h1, h2, h3⟩ := h.off hc ho hb
    have ha := h.sa
    have hb := h.sb
    simp only [St.wr, h1, h2, Bool.and_true]
    rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
    refine ⟨{ h with bufs := ?_, sa := ?_, sb := ?_, win := ?_ }, ⟨fun _ _ => rfl, ?_⟩,
      ⟨fun _ _ => rfl, ?_⟩⟩
    · intro m hm
      have := h.bufs m hm
      refine ⟨this.1, ?_⟩
      simp only [get_wr hk (show c.i * c.s + e + vs.length * k ≤ (a.bufs.get 0).size by omega),
        get_wr hk (show c.i * c.s - c.d + e + vs.length * k ≤ (b.bufs.get 0).size by omega),
        this.1, ite_false, this.2]
    · simp only [get_wr hk (show c.i * c.s + e + vs.length * k ≤ (a.bufs.get 0).size by omega),
        ite_true, size_writeWords]; exact ha
    · simp only [get_wr hk (show c.i * c.s - c.d + e + vs.length * k ≤ (b.bufs.get 0).size by omega),
        ite_true, size_writeWords]; exact hb
    · simp only [get_wr hk (show c.i * c.s + e + vs.length * k ≤ (a.bufs.get 0).size by omega),
        get_wr hk (show c.i * c.s - c.d + e + vs.length * k ≤ (b.bufs.get 0).size by omega), ite_true]
      exact h.win.writeWords ha hb h3
    · intro j hj
      simp only [get_wr hk (show c.i * c.s + e + vs.length * k ≤ (a.bufs.get 0).size by omega), ite_true]
      exact getB_writeWords_out (by omega) (by omega)
    · intro j hj
      simp only [get_wr hk (show c.i * c.s - c.d + e + vs.length * k ≤ (b.bufs.get 0).size by omega),
        ite_true]
      exact getB_writeWords_out (by omega) (by omega)
  · simp only [Known.buf, hn, ite_false] at hb ⊢
    have hb := h.bufs n (List.contains_iff_mem.mp hb)
    rw [← off.within_eval h.vars ho]
    unfold St.wr
    rw [← hb.2]
    split
    · rename_i hr
      have hr : (off.eval a.vars).toNat + vs.length * k ≤ (a.bufs.get n).size := by simpa using hr
      have hr' := hr
      rw [hb.2] at hr'
      have h0 : (0 : Nat) ≠ n := Ne.symm hn
      refine ⟨{ h with bufs := ?_, sa := ?_, sb := ?_, win := ?_ }, ⟨fun _ _ => rfl, ?_⟩,
        ⟨fun _ _ => rfl, ?_⟩⟩
      · intro m hm
        have := h.bufs m hm
        refine ⟨this.1, ?_⟩
        simp only [get_wr hk hr, get_wr hk hr', hb.2, this.2]
      · simp only [get_wr hk hr, h0, ite_false]; exact h.sa
      · simp only [get_wr hk hr', h0, ite_false]; exact h.sb
      · simp only [get_wr hk hr, get_wr hk hr', h0, ite_false]; exact h.win
      · intro j _; simp only [get_wr hk hr, h0, ite_false]
      · intro j _; simp only [get_wr hk hr', h0, ite_false]
    · exact no

/-- A read of `n` bytes: both states give the same condition and the same bytes. -/
theorem Sim.rd (h : Sim c o g a b) (hc : c.OK) {n : Nat} {src : Src} {off : Exp .i64}
    (inp : Nat → ByteArray) (ho : off.within g.D = true)
    (hb : g.src c.x c.s src off n = true) :
    (decide (((if src = .priv 0 then c.f off else off).eval b.vars).toNat + n ≤ (src.get inp b).size) =
      decide ((off.eval a.vars).toNat + n ≤ (src.get inp a).size)) ∧
    ∀ e k, e + k ≤ n →
      readLE (src.get inp b) (((if src = .priv 0 then c.f off else off).eval b.vars).toNat + e) k =
      readLE (src.get inp a) ((off.eval a.vars).toNat + e) k := by
  have hv := off.within_eval h.vars ho
  cases src with
  | inp j => simp only [reduceCtorEq, ite_false, Src.get, hv]; exact ⟨trivial, fun _ _ _ => trivial⟩
  | priv m =>
    by_cases hn : m = 0
    · subst hn
      simp only [Known.src, Known.buf, ite_true] at hb
      obtain ⟨e, h1, h2, h3⟩ := h.off hc ho hb
      have ha := h.sa
      have hb := h.sb
      simp only [ite_true, Src.get, h1, h2]
      refine ⟨by rw [decide_eq_true (by omega), decide_eq_true (by omega)], fun e' k hk => ?_⟩
      rw [Nat.add_assoc, Nat.add_assoc]
      exact (h.win.readLE (by omega)).symm
    · simp only [Known.src, Known.buf, hn, ite_false] at hb
      have hb := h.bufs m (List.contains_iff_mem.mp hb)
      have : Src.priv m ≠ .priv 0 := fun e => hn (Src.priv.inj e)
      simp only [this, ite_false, Src.get, hv, hb.2]
      exact ⟨trivial, fun _ _ _ => trivial⟩

theorem After.setVar (h : Sim c o g a b) (hk : KOk c g) {v : Var} {D : List Var}
    (hv : g.set v = some D) (p : Bool) (u : v.1.Val) :
    After c o g D a b ((a.need p).setVar v u) ((b.need p).setVar v u) := by
  obtain ⟨hv', rfl⟩ := Known.set_some hv
  clear hv; rename v ∉ g.F => hv
  exact ⟨(h.need p).setVar hk hv u, 
    (Stay.need _ _ _ a p).trans (.setVar (a.need p) u hv),
    (Stay.need _ _ _ b p).trans (.setVar (b.need p) u hv)⟩

theorem par_need_true (s : St) : s.need true = s := by simp [St.need]

/-! ## Statements -/

/-- `D` is `D₀` and variables that are not protected. -/
def Adds (F D₀ D : List Var) : Prop := (∀ v ∈ D₀, v ∈ D) ∧ ∀ v ∈ D, v ∈ D₀ ∨ v ∉ F

theorem Adds.refl (F D : List Var) : Adds F D D := ⟨fun _ h => h, fun _ h => .inl h⟩

theorem Adds.trans {F D D' D'' : List Var} (h : Adds F D D') (h' : Adds F D' D'') : Adds F D D'' :=
  ⟨fun v hv => h'.1 v (h.1 v hv), fun v hv => (h'.2 v hv).elim (h.2 v) .inr⟩

theorem Known.set_adds {g : Known} {v : Var} {D : List Var} (h : g.set v = some D) :
    Adds g.F g.D D := by
  obtain ⟨hv, rfl⟩ := Known.set_some h
  refine ⟨fun w hw => List.mem_cons_of_mem _ hw, fun w hw => ?_⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr hv
  · exact .inl hw

/-- `flow` only adds variables, and none that is protected. -/
theorem flow_adds {x s : Nat} (t : Stmt) : ∀ {g : Known} {D : List Var}, t.flow x s g = some D →
    Adds g.F g.D D := by
  induction t with
  | skip => intro g D h; cases h; exact .refl _ _
  | seq a b iha ihb =>
    intro g D h
    simp only [Stmt.flow, Option.bind_eq_some_iff] at h
    obtain ⟨D1, h1, h2⟩ := h
    exact (iha h1).trans (ihb h2)
  | set | load | vset | vload | lane =>
    intro g D h
    simp only [Stmt.flow] at h
    split at h
    · exact Known.set_adds h
    · cases h
  | prefetch src off loc =>
    intro g D h
    cases src with
    | priv => cases h
    | inp j =>
      simp only [Stmt.flow] at h
      split at h
      · cases h; exact .refl _ _
      · cases h
  | store | vstore =>
    intro g D h
    simp only [Stmt.flow] at h
    split at h
    · cases h; exact .refl _ _
    · cases h
  | ite c a b iha ihb =>
    intro g D h
    simp only [Stmt.flow] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨D1, h1, D2, h2, rfl⟩ := h
      refine ⟨fun v hv => List.mem_filter.mpr ⟨(iha h1).1 v hv,
        List.contains_iff_mem.mpr ((ihb h2).1 v hv)⟩,
        fun v hv => (iha h1).2 v (List.mem_filter.mp hv).1⟩
    · cases h
  | for_ | while_ =>
    intro g D h
    simp only [Stmt.flow] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨D1, _, rfl⟩ := h
      exact .refl _ _
    · cases h
  | alloc b size body ih =>
    intro g D h
    simp only [Stmt.flow] at h
    split at h
    · exact ih (g := { g with B := b :: g.B }) h
    · cases h

theorem After.trans {D D' : List Var} {a' b' a'' b'' : St} (h : After c o g D' a b a' b')
    (h' : After c o { g with D := D' } D a' b' a'' b'') : After c o g D a b a'' b'' :=
  ⟨h'.sim, h.sa.trans h'.sa, h.sb.trans h'.sb⟩

theorem After.less {D D' : List Var} {a' b' : St} (h : After c o g D' a b a' b')
    (hD : ∀ v ∈ D, v ∈ D') : After c o g D a b a' b' := ⟨h.sim.less hD, h.sa, h.sb⟩

theorem KOk.count (hk : KOk c g) (y k : Nat) : KOk c (g.count y k) where
  x := List.mem_cons_of_mem _ hk.x
  q := List.mem_cons_of_mem _ hk.q
  u z j h := by
    simp only [Known.count, List.lookup_cons] at h
    split at h
    · rename_i e; rw [beq_iff_eq] at e; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk.u z j h)

theorem Stay.mono {F F' : List Var} {p s : Nat} {a a' : St} (h : Stay F' p s a a')
    (hF : ∀ v ∈ F, v ∈ F') : Stay F p s a a' := ⟨fun v hv => h.vars v (hF v hv), h.out⟩

theorem loop_sim (hk : KOk c g) {y k h d : Nat} (hy : (.i64, y) ∉ g.F) (hd : d ≠ 0)
    (hh : ∀ i, i < h → i ≤ k) {fa fb : St → St}
    (HB : ∀ {a b : St}, Sim c o (g.count y k) a b →
      ∃ D, (∀ v ∈ (g.count y k).D, v ∈ D) ∧ After c o (g.count y k) D a b (fa a) (fb b)) :
    ∀ (m i : Nat) {a b : St}, m = trip i h d → Sim c o g a b → After c o g g.D a b
      (loop (fun i t => fa (t.setVar (.i64, y) (BitVec.ofNat 64 i))) d m i a)
      (loop (fun i t => fb (t.setVar (.i64, y) (BitVec.ofNat 64 i))) d m i b) := by
  intro m
  induction m with
  | zero => intro i a b _ hs; exact ⟨hs, .refl _ _ _ _, .refl _ _ _ _⟩
  | succ m ih =>
    intro i a b hm hs
    have hi : i < h := by
      refine Nat.lt_of_not_le fun hc => ?_
      rw [trip_ge hc] at hm; cases hm
    rw [trip_lt hd hi] at hm
    have s1 := hs.setVar hk hy (BitVec.ofNat 64 i)
    have s2 : Sim c o (g.count y k) (a.setVar (.i64, y) (BitVec.ofNat 64 i))
        (b.setVar (.i64, y) (BitVec.ofNat 64 i)) := { s1 with
      ub := fun z j hz => by
        simp only [Known.count, List.lookup_cons] at hz
        split at hz
        · rename_i e; rw [beq_iff_eq] at e; subst e; cases hz
          refine Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat
            (Env.get_set_same a.vars (.i64, z) (BitVec.ofNat 64 i)))) ?_
          exact Nat.le_trans (Nat.mod_le _ _) (hh i hi)
        · exact s1.ub z j hz }
    obtain ⟨D, hD, A⟩ := HB s2
    have s3 : Sim c o g (fa (a.setVar (.i64, y) (BitVec.ofNat 64 i)))
        (fb (b.setVar (.i64, y) (BitVec.ofNat 64 i))) := { A.sim with
      vars := fun v hv => A.sim.vars v (hD v (List.mem_cons_of_mem _ hv))
      ub := fun z j hz => A.sim.ub z j (by
        simp only [Known.count, List.lookup_cons]
        split
        · rename_i e; rw [beq_iff_eq] at e; subst e; exact absurd (hk.u _ _ hz) hy
        · exact hz) }
    have B := ih (i + d) (Nat.succ.inj hm) s3
    refine ⟨B.sim, ?_, ?_⟩
    · exact ((Stay.setVar a _ hy).trans (A.sa.mono fun v hv => List.mem_cons_of_mem _ hv)).trans B.sa
    · exact ((Stay.setVar b _ hy).trans (A.sb.mono fun v hv => List.mem_cons_of_mem _ hv)).trans B.sb

theorem while_sim {ca cb : St → Bool} {fa fb : St → St}
    (HC : ∀ {a b : St}, Sim c o g a b → ca a = cb b)
    (HB : ∀ {a b : St}, Sim c o g a b →
      ∃ D, (∀ v ∈ g.D, v ∈ D) ∧ After c o g D a b (fa a) (fb b)) :
    ∀ (m : Nat) {a b : St}, Sim c o g a b →
      After c o g g.D a b (whileLoop ca fa m a) (whileLoop cb fb m b) := by
  intro m
  induction m with
  | zero =>
    intro a b hs
    simp only [whileLoop, HC hs]
    exact ⟨hs.need _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ m ih =>
    intro a b hs
    simp only [whileLoop, HC hs]
    split
    · obtain ⟨D, hD, A⟩ := HB hs
      exact (A.less hD).trans (ih (A.less hD).sim)
    · exact ⟨hs, .refl _ _ _ _, .refl _ _ _ _⟩

/-- **The static check is sound**: an accepted round does the same in any two states that agree on
the variables it may read and on its slice, and it changes nothing else of buffer 0. -/
theorem flow_sim (hc : c.OK) (inp : Nat → ByteArray) : ∀ (t : Stmt) {g : Known} {D : List Var}
    {a b : St}, t.flow c.x c.s g = some D → KOk c g → Sim c o g a b →
    After c o g D a b (t.exec inp a) ((t.shift c.f).exec inp b) := by
  intro t
  induction t with
  | skip => intro g D a b h _ hs; cases h; exact ⟨hs, .refl _ _ _ _, .refl _ _ _ _⟩
  | seq t u iht ihu =>
    intro g D a b h hk hs
    simp only [Stmt.flow, Option.bind_eq_some_iff] at h
    obtain ⟨D1, h1, h2⟩ := h
    have A := iht h1 hk hs
    exact A.trans (ihu h2 (hk.withD D1) A.sim)
  | set w y e =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      have := After.setVar hs hk h true (e.eval a.vars)
      rw [par_need_true, par_need_true] at this
      simp only [Stmt.shift, Stmt.exec, ← e.within_eval hs.vars he]
      exact this
    · cases h
  | vset n w y e =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      have := After.setVar hs hk h true (e.eval a.vars)
      rw [par_need_true, par_need_true] at this
      simp only [Stmt.shift, Stmt.exec, ← e.within_eval hs.vars he]
      exact this
    · cases h
  | lane n w y e i =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      have := After.setVar hs hk h true ((e.eval a.vars).toArray.getD i 0)
      rw [par_need_true, par_need_true] at this
      simp only [Stmt.shift, Stmt.exec, ← e.within_eval hs.vars he]
      exact this
    · cases h
  | load w y src off =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      rw [Bool.and_eq_true] at he
      obtain ⟨h1, h2⟩ := hs.rd hc inp he.1 he.2
      have h2 := h2 0 _ (Nat.le_of_eq (Nat.zero_add _))
      simp only [Nat.add_zero] at h2
      simp only [Stmt.shift, Stmt.exec, h1, h2]
      exact After.setVar hs hk h _ _
    · cases h
  | vload n w y src off =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      rw [Bool.and_eq_true] at he
      obtain ⟨h1, h2⟩ := hs.rd hc inp he.1 he.2
      have h2 : ∀ i : Fin n, _ := fun i => h2 (i.1 * w.byteSize) w.byteSize (by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.2)
      simp only [Stmt.shift, Stmt.exec, h1, h2]
      exact After.setVar hs hk h _ _
    · cases h
  | prefetch src off loc =>
    intro g D a b h hk hs
    cases src with
    | priv => cases h
    | inp j =>
      simp only [Stmt.flow] at h
      split at h
      · rename_i he
        cases h
        simp only [Stmt.shift, Stmt.exec, Src.get, ← off.within_eval hs.vars he]
        exact ⟨hs.need _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
      · cases h
  | store w n off e =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      cases h
      simp only [Bool.and_eq_true] at he
      have A := hs.wr (k := w.byteSize) (vs := [(e.eval a.vars).toNat]) (p := true) hc he.1.1
        (by simpa using he.2) (fun _ => by simpa using byteSize_pos w)
      simpa [St.wr, writeWords, Stmt.shift, Stmt.exec, ← e.within_eval hs.vars he.1.2] using A
    · cases h
  | vstore n w m off e =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      cases h
      simp only [Bool.and_eq_true] at he
      have A := hs.wr (k := w.byteSize) (vs := (e.eval a.vars).toList.map BitVec.toNat)
        (p := laneOk n w) hc he.1.1 (by simpa using he.2)
        (fun hl => by
          simpa using Nat.mul_pos (Nat.pos_of_ne_zero (laneOk_ok hl).2.1) (byteSize_pos w))
      simpa [St.wr, Stmt.shift, Stmt.exec, ← e.within_eval hs.vars he.1.2] using A
    · cases h
  | ite e t u iht ihu =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨D1, h1, D2, h2, rfl⟩ := h
      simp only [Stmt.shift, Stmt.exec, ← e.within_eval hs.vars he]
      split
      · exact (iht h1 hk hs).less fun v hv => (List.mem_filter.mp hv).1
      · exact (ihu h2 hk hs).less fun v hv => List.contains_iff_mem.mp (List.mem_filter.mp hv).2
    · cases h
  | while_ n e t iht =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true] at he
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨D1, h1, rfl⟩ := h
      simp only [Stmt.shift, Stmt.exec, ← n.within_eval hs.vars he.1]
      exact while_sim (fun hs => by rw [e.within_eval hs.vars he.2])
        (fun hs => ⟨D1, (flow_adds t h1).1, iht h1 hk hs⟩) _ hs
    · cases h
  | for_ y lo hi step t iht =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at he
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, hy⟩ := he
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨D1, hb, rfl⟩ := h
      have hkk : ∀ i, i < (hi.eval a.vars).toNat → i ≤ top hi := by
        intro i hi'
        have := (hi.eval a.vars).isLt
        unfold top
        split
        · exact Nat.le_sub_one_of_lt hi'
        · exact Nat.le_of_lt (Nat.lt_trans hi' this)
      simp only [Stmt.shift, Stmt.exec, ← lo.within_eval hs.vars h1, ← hi.within_eval hs.vars h2,
        ← step.within_eval hs.vars h3]
      have key : ∀ p d l m, (d = 0 → m = 0) → (d ≠ 0 → m = trip l (hi.eval a.vars).toNat d) →
          After c o g g.D a b
            (loop (fun i r => t.exec inp (r.setVar (.i64, y) (BitVec.ofNat 64 i))) d m l (a.need p))
            (loop (fun i r => (t.shift c.f).exec inp (r.setVar (.i64, y) (BitVec.ofNat 64 i))) d m l
              (b.need p)) := by
        intro p d l m h0 hm
        have A : After c o g g.D a b (a.need p) (b.need p) :=
          ⟨hs.need p, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
        by_cases hd : d = 0
        · rw [h0 hd]; exact A
        · exact A.trans (loop_sim hk hy hd hkk
            (fun hs => ⟨D1, (flow_adds t hb).1, iht hb (hk.count y _) hs⟩) m l (hm hd) A.sim)
      have K := key (decide ((step.eval a.vars).toNat ≠ 0 ∧
        (hi.eval a.vars).toNat + (step.eval a.vars).toNat ≤ 2 ^ 64)) (step.eval a.vars).toNat
        (lo.eval a.vars).toNat _ (fun e => by rw [e]; rfl) (fun _ => rfl)
      have R := K.sim.setVar hk hy (a.vars.get (.i64, y))
      refine ⟨{ K.sim with
        ix := R.ix
        lo := (setVar_ne _ _ (ne_of_mem hk.q hy)).trans K.sim.lo
        vars := fun v hv => ?_
        ub := R.ub }, K.sa.trans (.setVar _ _ hy), K.sb.trans (.setVar _ _ hy)⟩
      by_cases e : v = (.i64, y)
      · subst e; rw [setVar_same, setVar_same]; exact hs.vars _ hv
      · rw [setVar_ne _ _ e, setVar_ne _ _ e]; exact K.sim.vars v hv
    · cases h
  | alloc m size t iht =>
    intro g D a b h hk hs
    simp only [Stmt.flow] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he
      have hm0 : (0 : Nat) ≠ m := Ne.symm he.2
      simp only [Stmt.shift, Stmt.exec, ← size.within_eval hs.vars he.1]
      have s1 : Sim c o { g with B := m :: g.B } (a.push m (size.eval a.vars).toNat)
          (b.push m (size.eval a.vars).toNat) := { hs with
        bufs := fun n hn => by
          simp only [St.push]
          by_cases e : n = m
          · subst e; rw [Bufs.get_put_same, Bufs.get_put_same]; exact ⟨he.2, rfl⟩
          · rw [Bufs.get_put_ne _ _ e, Bufs.get_put_ne _ _ e]
            exact hs.bufs n ((List.mem_cons.mp hn).resolve_left e)
        sa := by simp only [St.push]; rw [Bufs.get_put_ne _ _ hm0]; exact hs.sa
        sb := by simp only [St.push]; rw [Bufs.get_put_ne _ _ hm0]; exact hs.sb
        win := by
          simp only [St.push]; rw [Bufs.get_put_ne _ _ hm0, Bufs.get_put_ne _ _ hm0]; exact hs.win
        ok := by simp only [St.push, hs.ok, Bool.and_assoc] }
      have A := iht h ⟨hk.x, hk.q, hk.u⟩ s1
      refine ⟨{ A.sim with bufs := ?_, sa := ?_, sb := ?_, win := ?_ }, ⟨A.sa.vars, ?_⟩,
        ⟨A.sb.vars, ?_⟩⟩
      · intro n hn
        by_cases e : n = m
        · subst e; rw [Bufs.get_put_same, Bufs.get_put_same]; exact hs.bufs n hn
        · rw [Bufs.get_put_ne _ _ e, Bufs.get_put_ne _ _ e]
          exact A.sim.bufs n (List.mem_cons_of_mem _ hn)
      · rw [Bufs.get_put_ne _ _ hm0]; exact A.sim.sa
      · rw [Bufs.get_put_ne _ _ hm0]; exact A.sim.sb
      · rw [Bufs.get_put_ne _ _ hm0, Bufs.get_put_ne _ _ hm0]; exact A.sim.win
      · intro j hj
        rw [Bufs.get_put_ne _ _ hm0, A.sa.out j hj]; simp only [St.push]; rw [Bufs.get_put_ne _ _ hm0]
      · intro j hj
        rw [Bufs.get_put_ne _ _ hm0, A.sb.out j hj]; simp only [St.push]; rw [Bufs.get_put_ne _ _ hm0]
    · cases h

end LeanNative.Loop
