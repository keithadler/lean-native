import LeanNative.Roadmap.Loop.WalshPar
import LeanNative.Roadmap.Loop.MatmulParFits
import LeanNative.Roadmap.Loop.WalshParMath

/-!
# The groups of a slice: every lane is transformed

Everything happens in words `b, …, b + 65535` of buffer 0, 4096 vectors. `ln b s l p` is lane `l` of vector `p`.
-/

namespace LeanNative.Loop.WalshP
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open _root_.Walsh (row)
open LeanNative.Loop.Walsh (G2 G4 G2_congr G4_congr Lev T T_zero split_pow)

/-- The slice: its first word is `b = K * β`, its size in bytes is `t = β * 4`, `x` is the variable that has `K`. -/
structure Sl (x t K β Z : Nat) : Prop where
  t : t = β * 4
  z : (K * β + 65536) * 4 ≤ Z
  h : Z < 2 ^ 62
  x : x = 3 ∨ x = 4

/-- What holds of the state all the time. -/
structure Cx (x K Z : Nat) (s : St) : Prop where
  ok : s.ok = true
  k : rg s x = K
  z : (s.bufs.get 0).size = Z

def ln (b : Nat) (s : St) (l p : Nat) : UInt32 := ⟨rd .i32 (s.bufs.get 0) (b + 16 * p + l)⟩

/-- Words outside the 4096 vectors are the same. -/
def Out (b : Nat) (s t : St) : Prop := ∀ y, (y < b ∨ b + 65536 ≤ y) → rd .i32 (t.bufs.get 0) y = rd .i32 (s.bufs.get 0) y

theorem Out.rfl {b : Nat} {s : St} : Out b s s := fun _ _ => by rfl
theorem Out.trans {b : Nat} {s t u : St} (h : Out b s t) (h' : Out b t u) : Out b s u :=
  fun y hy => (h' y hy).trans (h y hy)

/-- The value of an index expression, for all states with these 64-bit variables. -/
def Ix (s : St) (e : Q) (p : Nat) : Prop := ∀ u : St, (∀ i, rg u i = rg s i) → EvN u.vars e p

theorem and_ok {env : Env} {e : Q} {x : Nat} (h : EvN env e x) : EvN env (e &&& c 4095) (x % 4096) := by
  have : ∀ y : BitVec 64, y.toNat = x → (y &&& BitVec.ofNat 64 4095).toNat = x % 4096 := fun y h => by
    rw [BitVec.toNat_and, h, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod x 12
  exact this _ h

section
variable {x t K β Z : Nat}

theorem Sl.at (S : Sl x t K β Z) {env : Env} {i : Q} {p : Nat} (hk : EvN env (q x) K) (hi : EvN env i p)
    (hp : p < 4096) : EvN env (at_ x t i) ((K * β + 16 * p) * 4) := by
  obtain ⟨rfl, hz, hz', _⟩ := S
  have h1 : K * (β * 4) = K * β * 4 := (Nat.mul_assoc ..).symm
  have hb : β < 2 ^ 62 ∨ K = 0 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exact Or.inr h
    · have := Nat.le_mul_of_pos_left β h; omega
  have a : EvN env (q x * c (β * 4)) (K * β * 4) := by
    rcases hb with hb | rfl
    · exact (hk.mul (.lit _ (by omega)) (by omega)).to h1
    · unfold EvN at hk ⊢
      show (((q x).eval env : BitVec 64) * _).toNat = _
      rw [BitVec.toNat_mul, hk]; simp
  have b := (and_ok hi).to (Nat.mod_eq_of_lt hp)
  exact (a.add (b.mul (.lit 64 (by omega)) (by omega)) (by omega)).to (by omega)

theorem Sl.lt (S : Sl x t K β Z) {p : Nat} (hp : p < 4096) : (K * β + 16 * p + 16) * 4 ≤ Z :=
  Nat.le_trans (Nat.mul_le_mul_right 4 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by omega) _)) S.z

/-- A load. -/
theorem ldv_ok (S : Sl x t K β Z) {inp : Nat → ByteArray} {s : St} (C : Cx x K Z s) {i : Q} {p v : Nat}
    (hi : EvN s.vars i p) (hp : p < 4096) :
    (ldv x t v i).exec inp s = s.setVar (.vec 16 .i32, v) (L16 fun l => (ln (K * β) s l p).toBitVec) :=
  exec_vload (src := .priv 0) (S.at C.k hi hp) (by show _ ≤ (s.bufs.get 0).size; rw [C.z]; exact S.lt hp)

/-- A store, on the lanes. -/
theorem ln_putV {b p l q : Nat} {s : St} {f : Nat → W32} (hz : (b + 16 * p + 16) * 4 ≤ (s.bufs.get 0).size) (hl : l < 16) :
    ln b (putV s 0 (b + 16 * p) f) l q = if q = p then ⟨f l⟩ else ln b s l q := by
  refine (congrArg UInt32.ofBitVec (rd_putV hz _)).trans ?_
  by_cases e : q = p
  · subst e
    rw [ite_eq_left (by omega), ite_eq_left (by rfl)]; exact congrArg (fun x => UInt32.ofBitVec (f x)) (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right e]; rfl

theorem out_putV {b p : Nat} {s : St} {f : Nat → W32} (hz : (b + 16 * p + 16) * 4 ≤ (s.bufs.get 0).size) (hp : p < 4096) :
    Out b s (putV s 0 (b + 16 * p) f) := fun y hy => by
  rw [rd_putV hz, ite_eq_right (by omega)]

theorem stv_ok (S : Sl x t K β Z) {inp : Nat → ByteArray} {s : St} (C : Cx x K Z s) {i : Q} {p : Nat} {e : W16} {f : Nat → W32}
    (hi : EvN s.vars i p) (hp : p < 4096) (he : e.eval s.vars = L16 f) :
    (stv x t i e).exec inp s = putV s 0 (K * β + 16 * p) f :=
  exec_vstore (S.at C.k hi hp) he (by rw [C.z]; exact S.lt hp)

theorem Cx.put {s : St} (S : Sl x t K β Z) (C : Cx x K Z s) {p : Nat} (hp : p < 4096) (f : Nat → W32) :
    Cx x K Z (putV s 0 (K * β + 16 * p) f) :=
  ⟨C.ok, C.k, (size_putV (by rw [C.z]; exact S.lt hp)).trans C.z⟩

/-- Stores to four places, one after the other. -/
theorem put4 (S : Sl x t K β Z) {inp : Nat → ByteArray} {s : St} (C : Cx x K Z s) {a b d g : Q} {p0 p1 p2 p3 : Nat}
    {e0 e1 e2 e3 : W16} {f0 f1 f2 f3 : Nat → W32}
    (ha : Ix s a p0) (hb : Ix s b p1) (hd : Ix s d p2) (hg : Ix s g p3)
    (h0 : p0 < 4096) (h1 : p1 < 4096) (h2 : p2 < 4096) (h3 : p3 < 4096)
    (x0 : e0.eval s.vars = L16 f0) (x1 : e1.eval s.vars = L16 f1) (x2 : e2.eval s.vars = L16 f2) (x3 : e3.eval s.vars = L16 f3) :
    let r := (block [stv x t a e0, stv x t b e1, stv x t d e2, stv x t g e3]).exec inp s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → ∀ p, ln (K * β) r l p =
      if p = p3 then ⟨f3 l⟩ else if p = p2 then ⟨f2 l⟩ else if p = p1 then ⟨f1 l⟩ else if p = p0 then ⟨f0 l⟩ else ln (K * β) s l p := by
  intro r
  have C1 := C.put S h0 f0
  have C2 := C1.put S h1 f1
  have C3 := C2.put S h2 f2
  have z : ∀ {u : St}, Cx x K Z u → ∀ {p}, p < 4096 → (K * β + 16 * p + 16) * 4 ≤ (u.bufs.get 0).size :=
    fun C _ hp => by rw [C.z]; exact S.lt hp
  have e : r = putV (putV (putV (putV s 0 (K * β + 16 * p0) f0) 0 (K * β + 16 * p1) f1) 0 (K * β + 16 * p2) f2) 0 (K * β + 16 * p3) f3 := by
    show (block [stv x t a e0, stv x t b e1, stv x t d e2, stv x t g e3]).exec inp s = _
    rw [exec_block_cons, stv_ok S C (ha s fun _ => rfl) h0 x0, exec_block_cons, stv_ok S C1 (hb (putV s 0 _ f0) fun _ => rfl) h1 x1,
      exec_block_cons, stv_ok S C2 (hd (putV (putV s 0 _ f0) 0 _ f1) fun _ => rfl) h2 x2, exec_block_cons,
      stv_ok S C3 (hg (putV (putV (putV s 0 _ f0) 0 _ f1) 0 _ f2) fun _ => rfl) h3 x3]
    rfl
  rw [e]
  refine ⟨C.ok, ((out_putV (z C h0) h0).trans (out_putV (z C1 h1) h1)).trans ((out_putV (z C2 h2) h2).trans (out_putV (z C3 h3) h3)),
    fun l hl p => ?_⟩
  rw [ln_putV (z C3 h3) hl, ln_putV (z C2 h2) hl, ln_putV (z C1 h1) hl, ln_putV (z C h0) hl]

theorem Cx.vec {s : St} (C : Cx x K Z s) (v : Nat) (a : Vector W32 16) : Cx x K Z (s.setVar (.vec 16 .i32, v) a) :=
  ⟨C.ok, ((Same.vec s v a).rg x).trans C.k, C.z⟩

theorem vget (s : St) {v v' : Nat} (a : Vector W32 16) (h : v' ≠ v) :
    (s.setVar (.vec 16 .i32, v) a).vars.get (.vec 16 .i32, v') = s.vars.get (.vec 16 .i32, v') := vg_ne s a h

theorem add_ev {env : Env} {a b : Nat} {f g : Nat → W32} (x : (w a).eval env = L16 f) (y : (w b).eval env = L16 g) :
    (addv a b).eval env = L16 fun l => f l + g l := eval_vbin x y
theorem sub_ev {env : Env} {a b : Nat} {f g : Nat → W32} (x : (w a).eval env = L16 f) (y : (w b).eval env = L16 g) :
    (subv a b).eval env = L16 fun l => f l - g l := eval_vbin x y
theorem vset_ev {inp : Nat → ByteArray} {s : St} {v : Nat} {e : W16} {a : Vector W32 16} (h : e.eval s.vars = a) :
    (Stmt.vset 16 .i32 v e).exec inp s = s.setVar (.vec 16 .i32, v) a := by
  subst h; rfl

theorem but4_ok (S : Sl x t K β Z) {inp : Nat → ByteArray} {s : St} (C : Cx x K Z s) {a b d g : Q} {p0 p1 p2 p3 : Nat}
    (ha : Ix s a p0) (hb : Ix s b p1) (hd : Ix s d p2) (hg : Ix s g p3)
    (h0 : p0 < 4096) (h1 : p1 < 4096) (h2 : p2 < 4096) (h3 : p3 < 4096) :
    let r := (block (but4 x t a b d g)).exec inp s
    let A := ln (K * β) s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → ∀ p, ln (K * β) r l p =
      if p = p3 then (A l p0 - A l p1) - (A l p2 - A l p3) else if p = p2 then (A l p0 + A l p1) - (A l p2 + A l p3) else
      if p = p1 then (A l p0 - A l p1) + (A l p2 - A l p3) else if p = p0 then (A l p0 + A l p1) + (A l p2 + A l p3) else A l p := by
  intro r A
  let V := fun p => L16 fun l => (A l p).toBitVec
  let s1 := s.setVar (.vec 16 .i32, 0) (V p0)
  let s2 := s1.setVar (.vec 16 .i32, 1) (V p1)
  let s3 := s2.setVar (.vec 16 .i32, 2) (V p2)
  let s4 := s3.setVar (.vec 16 .i32, 3) (V p3)
  let a4 := L16 fun l => (A l p0).toBitVec + (A l p1).toBitVec
  let a5 := L16 fun l => (A l p0).toBitVec - (A l p1).toBitVec
  let a6 := L16 fun l => (A l p2).toBitVec + (A l p3).toBitVec
  let a7 := L16 fun l => (A l p2).toBitVec - (A l p3).toBitVec
  let s5 := s4.setVar (.vec 16 .i32, 4) a4
  let s6 := s5.setVar (.vec 16 .i32, 5) a5
  let s7 := s6.setVar (.vec 16 .i32, 6) a6
  let s8 := s7.setVar (.vec 16 .i32, 7) a7
  have k1 : Same s s1 := Same.vec _ _ _
  have k2 : Same s s2 := k1.trans (Same.vec _ _ _)
  have k3 : Same s s3 := k2.trans (Same.vec _ _ _)
  have k8 : Same s s8 := ((((k3.trans (Same.vec _ _ _)).trans (Same.vec _ _ _)).trans (Same.vec _ _ _)).trans (Same.vec _ _ _)).trans (Same.vec _ _ _)
  have C1 : Cx x K Z s1 := C.vec _ _
  have C2 : Cx x K Z s2 := C1.vec _ _
  have C3 : Cx x K Z s3 := C2.vec _ _
  have C8 : Cx x K Z s8 := ((((C3.vec _ _).vec _ _).vec _ _).vec _ _).vec _ _
  have n : ∀ {v v' : Nat}, v' ≠ v → ∀ (u : St) (y : Vector W32 16), (w v').eval (u.setVar (.vec 16 .i32, v) y).vars = (w v').eval u.vars :=
    fun h u y => vget u y h
  have x4 : ∀ v p, (v = 0 ∧ p = p0 ∨ v = 1 ∧ p = p1 ∨ v = 2 ∧ p = p2 ∨ v = 3 ∧ p = p3) → (w v).eval s4.vars = V p := by
    rintro v p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (n (by decide) _ _).trans ((n (by decide) _ _).trans ((n (by decide) _ _).trans (setVar_same _ _ _)))
    · exact (n (by decide) _ _).trans ((n (by decide) _ _).trans (setVar_same _ _ _))
    · exact (n (by decide) _ _).trans (setVar_same _ _ _)
    · exact setVar_same _ _ _
  have y4 : (addv 0 1).eval s4.vars = a4 := add_ev (x4 0 p0 (by simp)) (x4 1 p1 (by simp))
  have y5 : (subv 0 1).eval s5.vars = a5 := sub_ev ((n (by decide) _ _).trans (x4 0 p0 (by simp))) ((n (by decide) _ _).trans (x4 1 p1 (by simp)))
  have y6 : (addv 2 3).eval s6.vars = a6 := add_ev ((n (by decide) _ _).trans ((n (by decide) _ _).trans (x4 2 p2 (by simp))))
    ((n (by decide) _ _).trans ((n (by decide) _ _).trans (x4 3 p3 (by simp))))
  have y7 : (subv 2 3).eval s7.vars = a7 := sub_ev ((n (by decide) _ _).trans ((n (by decide) _ _).trans ((n (by decide) _ _).trans (x4 2 p2 (by simp)))))
    ((n (by decide) _ _).trans ((n (by decide) _ _).trans ((n (by decide) _ _).trans (x4 3 p3 (by simp)))))
  have z4 : (w 4).eval s8.vars = a4 := (n (by decide) _ _).trans ((n (by decide) _ _).trans ((n (by decide) _ _).trans (setVar_same _ _ _)))
  have z5 : (w 5).eval s8.vars = a5 := (n (by decide) _ _).trans ((n (by decide) _ _).trans (setVar_same _ _ _))
  have z6 : (w 6).eval s8.vars = a6 := (n (by decide) _ _).trans (setVar_same _ _ _)
  have z7 : (w 7).eval s8.vars = a7 := setVar_same _ _ _
  have e : r = (block [stv x t a (addv 4 6), stv x t b (addv 5 7), stv x t d (subv 4 6), stv x t g (subv 5 7)]).exec inp s8 := by
    show (block (but4 x t a b d g)).exec inp s = _
    rw [but4, exec_block_cons, ldv_ok S C (ha s fun _ => rfl) h0, exec_block_cons, show (ldv x t 1 b).exec inp (s.setVar _ _) = s2 from ldv_ok S C1 (hb s1 k1.rg) h1,
      exec_block_cons, show (ldv x t 2 d).exec inp s2 = s3 from ldv_ok S C2 (hd s2 k2.rg) h2,
      exec_block_cons, show (ldv x t 3 g).exec inp s3 = s4 from ldv_ok S C3 (hg s3 k3.rg) h3,
      exec_block_cons, show (Stmt.vset 16 .i32 4 (addv 0 1)).exec inp s4 = s5 from vset_ev y4,
      exec_block_cons, show (Stmt.vset 16 .i32 5 (subv 0 1)).exec inp s5 = s6 from vset_ev y5,
      exec_block_cons, show (Stmt.vset 16 .i32 6 (addv 2 3)).exec inp s6 = s7 from vset_ev y6,
      exec_block_cons, show (Stmt.vset 16 .i32 7 (subv 2 3)).exec inp s7 = s8 from vset_ev y7]
  have ix : ∀ {e : Q} {p : Nat}, Ix s e p → Ix s8 e p := fun h u hu => h u fun i => (hu i).trans (k8.rg i)
  rw [e]
  obtain ⟨r1, r2, r3⟩ := put4 S (inp := inp) C8 (ix ha) (ix hb) (ix hd) (ix hg) h0 h1 h2 h3
    (add_ev z4 z6) (add_ev z5 z7) (sub_ev z4 z6) (sub_ev z5 z7)
  exact ⟨r1, r2, r3⟩

theorem but2_ok (S : Sl x t K β Z) {inp : Nat → ByteArray} {s : St} (C : Cx x K Z s) {a b : Q} {p0 p1 : Nat}
    (ha : Ix s a p0) (hb : Ix s b p1) (h0 : p0 < 4096) (h1 : p1 < 4096) :
    let r := (block (but2 x t a b)).exec inp s
    let A := ln (K * β) s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → ∀ p, ln (K * β) r l p =
      if p = p1 then A l p0 - A l p1 else if p = p0 then A l p0 + A l p1 else A l p := by
  intro r A
  let V := fun p => L16 fun l => (A l p).toBitVec
  let s1 := s.setVar (.vec 16 .i32, 0) (V p0)
  let s2 := s1.setVar (.vec 16 .i32, 1) (V p1)
  have k1 : Same s s1 := Same.vec _ _ _
  have k2 : Same s s2 := k1.trans (Same.vec _ _ _)
  have C1 : Cx x K Z s1 := C.vec _ _
  have C2 : Cx x K Z s2 := C1.vec _ _
  have x0 : (w 0).eval s2.vars = V p0 := (vget s1 _ (by decide)).trans (setVar_same _ _ _)
  have x1 : (w 1).eval s2.vars = V p1 := setVar_same _ _ _
  let f0 : Nat → W32 := fun l => (A l p0).toBitVec + (A l p1).toBitVec
  let f1 : Nat → W32 := fun l => (A l p0).toBitVec - (A l p1).toBitVec
  have C3 := C2.put S h0 f0
  have z : ∀ {u : St}, Cx x K Z u → ∀ {p}, p < 4096 → (K * β + 16 * p + 16) * 4 ≤ (u.bufs.get 0).size :=
    fun C _ hp => by rw [C.z]; exact S.lt hp
  have e : r = putV (putV s2 0 (K * β + 16 * p0) f0) 0 (K * β + 16 * p1) f1 := by
    show (block (but2 x t a b)).exec inp s = _
    rw [but2, exec_block_cons, ldv_ok S C (ha s fun _ => rfl) h0, exec_block_cons, show (ldv x t 1 b).exec inp (s.setVar _ _) = s2 from ldv_ok S C1 (hb s1 k1.rg) h1,
      exec_block_cons, stv_ok S C2 (f := f0) (ha s2 k2.rg) h0 (add_ev x0 x1),
      exec_block_cons, stv_ok S C3 (f := f1) (hb (putV s2 0 _ f0) k2.rg) h1 (sub_ev x0 x1)]
    rfl
  rw [e]
  refine ⟨C.ok, (out_putV (s := s2) (z C2 h0) h0).trans (out_putV (z C3 h1) h1), fun l hl p => ?_⟩
  rw [ln_putV (z C3 h1) hl, ln_putV (z C2 h0) hl]
  rfl

/-! ## Passes -/

theorem Sl.nx (S : Sl x t K β Z) {L : List Var} (h3 : (Ty.i64, 3) ∉ L) (h4 : (Ty.i64, 4) ∉ L) : (Ty.i64, x) ∉ L := by
  rcases S.x with rfl | rfl <;> assumption

theorem rg_exec {inp : Nat → ByteArray} {c : Stmt} {s : St} {n : Nat} (h : (Ty.i64, n) ∉ c.assigned) :
    rg (c.exec inp s) n = rg s n := congrArg BitVec.toNat (exec_vars inp c h s)

theorem rg_around {c : Stmt} {s u : St} {y n : Nat} (A : Around c y s u) (h : n ≠ y) (h' : (Ty.i64, n) ∉ c.assigned) :
    rg u n = rg s n := congrArg BitVec.toNat (A.vars _ (fun e => h (Prod.mk.inj e).2) h')

theorem Cx.exec {inp : Nat → ByteArray} {c : Stmt} {s : St} (C : Cx x K Z s) (h : (c.exec inp s).ok = true)
    (h' : (Ty.i64, x) ∉ c.assigned) : Cx x K Z (c.exec inp s) :=
  ⟨h, (rg_exec h').trans C.k, (exec_size ..).trans C.z⟩

theorem Cx.around {c : Stmt} {s u : St} {y : Nat} (C : Cx x K Z s) (A : Around c y s u) (h : u.ok = true) (hy : x ≠ y)
    (h' : (Ty.i64, x) ∉ c.assigned) : Cx x K Z u :=
  ⟨h, (rg_around A hy h').trans C.k, (A.size 0).trans C.z⟩

/-- As `Walsh.pass_ok`, for the 16 lanes at once. -/
theorem pass_ok {inp : Nat → ByteArray} {bd : Stmt} {stepE : Q} {s : St} {Q R h : Nat}
    (G : (Nat → UInt32) → Nat → Nat → Nat → UInt32) (S : Sl x t K β Z) (C : Cx x K Z s) (hR : 0 < R)
    (hh : rg s 11 = h) (h0 : 0 < h) (hQ : 4096 = Q * (R * h)) (hst : EvN s.vars stepE (R * h))
    (ax : (Ty.i64, x) ∉ bd.assigned) (a11 : (Ty.i64, 11) ∉ bd.assigned) (a12 : (Ty.i64, 12) ∉ bd.assigned)
    (hG : ∀ A B q i, (∀ c, c < R → A (pos R h q i c) = B (pos R h q i c)) → G A q i = G B q i)
    (hb : ∀ u q j, Cx x K Z u → rg u 11 = h → rg u 12 = q * (R * h) → rg u 13 = j → q < Q → j < h →
      (bd.exec inp u).ok = true ∧ Out (K * β) u (bd.exec inp u) ∧ ∀ l, l < 16 →
      (∀ c, c < R → ln (K * β) (bd.exec inp u) l (pos R h q j c) = G (ln (K * β) u l) q j c) ∧
      ∀ r, (∀ c, c < R → r ≠ pos R h q j c) → ln (K * β) (bd.exec inp u) l r = ln (K * β) u l r) :
    let r := (Stmt.for_ 12 (c 0) (c 4096) stepE (.for_ 13 (c 0) (q 11) (c 1) bd)).exec inp s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < R →
      ln (K * β) r l (pos R h q i c) = G (ln (K * β) s l) q i c := by
  have x12 : x ≠ 12 := by rcases S.x with rfl | rfl <;> decide
  have x13 : x ≠ 13 := by rcases S.x with rfl | rfl <;> decide
  have hd : 0 < R * h := Nat.mul_pos hR h0
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega
  have hle : R * h ≤ 4096 := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hQ0
  have hhR : h ≤ R * h := Nat.le_mul_of_pos_left _ hR
  have key := for_rule (inp := inp) (x := 12) (lo := c 0) (hi := c 4096) (step := stepE)
    (body := .for_ 13 (c 0) (q 11) (c 1) bd) (s := s)
    (fun q t => Out (K * β) s t ∧ ∀ l, l < 16 → Tile R h Q q 0 (ln (K * β) s l) (G (ln (K * β) s l)) (ln (K * β) t l))
    (.lit 0 (by omega)) ((EvN.lit 4096 (by omega)).to hQ) hst hd
    (by omega) C.ok (fun _ _ _ h => h) ⟨Out.rfl, fun l _ => Tile.start fun _ => rfl⟩ ?_
  · refine ⟨key.1, key.2.1, fun l hl q i c hq hi hc => ?_⟩
    have := key.2.2 l hl
    rw [trip_mul hd] at this
    exact this.done hq hi hc
  · intro q t hq ⟨O, T⟩ ht A h12
    have hq : q < Q := by
      rw [Nat.zero_add] at hq; exact Nat.lt_of_mul_lt_mul_right hq
    rw [Nat.zero_add] at h12
    have Ct : Cx x K Z t := C.around A ht x12 (by simp [Stmt.assigned, ax, x13])
    have h11 : rg t 11 = h := (rg_around A (by decide) (by simp [Stmt.assigned, a11])).trans hh
    have key := for_rule (inp := inp) (x := 13) (lo := c 0) (hi := E3.q 11) (step := c 1)
      (body := bd) (s := t)
      (fun j u => Out (K * β) s u ∧ ∀ l, l < 16 → Tile R h Q q j (ln (K * β) s l) (G (ln (K * β) s l)) (ln (K * β) u l))
      (.lit 0 (by omega)) (.var h11)
      (.lit 1 (by omega)) (by omega) (by omega) ht (fun _ _ _ h => h) ⟨O, T⟩ ?_
    · refine ⟨key.1, key.2.1, fun l hl => ?_⟩
      have := key.2.2 l hl
      rw [trip_one] at this
      exact this.next
    · intro j u hj ⟨O, T⟩ hu B h13
      rw [Nat.zero_add, Nat.mul_one] at hj h13
      obtain ⟨r1, r2, r3⟩ := hb u q j (Ct.around B hu x13 ax) ((rg_around B (by decide) a11).trans h11)
        ((rg_around B (by decide) a12).trans h12) h13 hq hj
      refine ⟨r1, O.trans r2, fun l hl => (T l hl).step hj (fun c hc => ?_) (r3 l hl).2⟩
      rw [(r3 l hl).1 c hc, hG (ln (K * β) u l) (ln (K * β) s l) q j fun c hc => (T l hl).todo hq hj hc]

theorem Ix.regs {u : St} {h a j : Nat} (h11 : rg u 11 = h) (h12 : rg u 12 = a) (h13 : rg u 13 = j) (v : St)
    (hv : ∀ i, rg v i = rg u i) : EvN v.vars (q 11) h ∧ EvN v.vars (q 12) a ∧ EvN v.vars (q 13) j :=
  ⟨(hv 11).trans h11, (hv 12).trans h12, (hv 13).trans h13⟩

theorem pass2_ok {inp : Nat → ByteArray} {s : St} {Q h : Nat} (S : Sl x t K β Z) (C : Cx x K Z s)
    (hh : rg s 11 = h) (h0 : 0 < h) (hQ : 4096 = Q * (2 * h)) :
    let r := (pass2 x t).exec inp s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < 2 →
      ln (K * β) r l (pos 2 h q i c) = G2 (ln (K * β) s l) h q i c := by
  have hle : 2 * h ≤ 4096 := by
    rw [hQ]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega)
  refine pass_ok (fun A => G2 A h) S C (by omega) hh h0 hQ
    (((EvN.var hh).mul (.lit 2 (by omega)) (by omega)).to (by omega))
    (S.nx (by simp [but2, block, Stmt.assigned, ldv, stv]) (by simp [but2, block, Stmt.assigned, ldv, stv]))
    (by simp [but2, block, Stmt.assigned, ldv, stv]) (by simp [but2, block, Stmt.assigned, ldv, stv]) G2_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have b := fun c hc => hQ ▸ pos_lt (R := 2) (c := c) hq hj hc
  have b0 := b 0 (by omega)
  have b1 := b 1 (by omega)
  obtain ⟨r1, r2, r3⟩ := but2_ok (inp := inp) S Cu (p0 := pos 2 h q j 0) (p1 := pos 2 h q j 1)
    (a := E3.q 12 + E3.q 13) (b := E3.q 12 + E3.q 11 + E3.q 13)
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos at b0 ⊢
      exact (e12.add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos at b1 ⊢
      exact ((e12.add e11 (by omega)).add e13 (by omega)).to (by omega))
    b0 b1
  refine ⟨r1, r2, fun l hl => ⟨fun c hc => ?_, fun r hr => ?_⟩⟩
  · rw [r3 l hl]
    match c, hc with
    | 0, _ => rw [ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 1, _ => rw [ite_eq_left rfl]; rfl
  · rw [r3 l hl, ite_eq_right (hr 1 (by omega)), ite_eq_right (hr 0 (by omega))]

theorem pass4_ok {inp : Nat → ByteArray} {s : St} {Q h : Nat} (S : Sl x t K β Z) (C : Cx x K Z s)
    (hh : rg s 11 = h) (h0 : 0 < h) (hQ : 4096 = Q * (4 * h)) :
    let r := (pass4 x t).exec inp s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < 4 →
      ln (K * β) r l (pos 4 h q i c) = G4 (ln (K * β) s l) h q i c := by
  have hle : 4 * h ≤ 4096 := by
    rw [hQ]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega)
  refine pass_ok (fun A => G4 A h) S C (by omega) hh h0 hQ
    (((EvN.var hh).mul (.lit 4 (by omega)) (by omega)).to (by omega))
    (S.nx (by simp [but4, block, Stmt.assigned, ldv, stv]) (by simp [but4, block, Stmt.assigned, ldv, stv]))
    (by simp [but4, block, Stmt.assigned, ldv, stv]) (by simp [but4, block, Stmt.assigned, ldv, stv]) G4_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have b := fun c hc => hQ ▸ pos_lt (R := 4) (c := c) hq hj hc
  have b3 := b 3 (by omega)
  unfold pos at b3
  obtain ⟨r1, r2, r3⟩ := but4_ok (inp := inp) S Cu (p0 := pos 4 h q j 0) (p1 := pos 4 h q j 1)
    (p2 := pos 4 h q j 2) (p3 := pos 4 h q j 3)
    (a := E3.q 12 + E3.q 13) (b := E3.q 12 + E3.q 11 + E3.q 13) (d := E3.q 12 + E3.q 11 * c 2 + E3.q 13)
    (g := E3.q 12 + E3.q 11 * c 3 + E3.q 13)
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact (e12.add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact ((e12.add e11 (by omega)).add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact ((e12.add (e11.mul (.lit 2 (by omega)) (by omega)) (by omega)).add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact ((e12.add (e11.mul (.lit 3 (by omega)) (by omega)) (by omega)).add e13 (by omega)).to (by omega))
    (b 0 (by omega)) (b 1 (by omega)) (b 2 (by omega)) (b 3 (by omega))
  refine ⟨r1, r2, fun l hl => ⟨fun c hc => ?_, fun r hr => ?_⟩⟩
  · rw [r3 l hl]
    match c, hc with
    | 0, _ =>
      rw [ite_eq_right (by unfold pos; omega), ite_eq_right (by unfold pos; omega),
        ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 1, _ =>
      rw [ite_eq_right (by unfold pos; omega), ite_eq_right (by unfold pos; omega),
        ite_eq_left rfl]; rfl
    | 2, _ => rw [ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 3, _ => rw [ite_eq_left rfl]; rfl
  · rw [r3 l hl, ite_eq_right (hr 3 (by omega)), ite_eq_right (hr 2 (by omega)),
      ite_eq_right (hr 1 (by omega)), ite_eq_right (hr 0 (by omega))]

/-! ## All passes -/

theorem pass4_as {v : Var} (h : v ∉ (pass4 0 0).assigned) : v ∉ (pass4 x t).assigned := h
theorem pass2_as {v : Var} (h : v ∉ (pass2 0 0).assigned) : v ∉ (pass2 x t).assigned := h
theorem groups_as {v : Var} (h : v ∉ (block (groups 0 0)).assigned) : v ∉ (block (groups x t)).assigned := h

/-- The groups of `2 ^ k` vectors are done. -/
def At (b k : Nat) (s u : St) : Prop :=
  rg u 11 = 2 ^ k ∧ Out b s u ∧ ∀ l, l < 16 → Lev (ln b s l) 4096 k (ln b u l)

def round4 (x t : Nat) : Stmt :=
  .ite (.cmp .ule (q 11 * c 4) (q 14)) (.seq (pass4 x t) (.set .i64 11 (q 11 * c 4))) .skip

theorem groups_ok {inp : Nat → ByteArray} {s : St} {ρ : Nat} (S : Sl x t K β Z) (C : Cx x K Z s) (hρ : ρ ≤ 12)
    (h14 : rg s 14 = 2 ^ ρ) :
    let r := (block (groups x t)).exec inp s
    r.ok = true ∧ Out (K * β) s r ∧ ∀ l, l < 16 → Lev (ln (K * β) s l) 4096 ρ (ln (K * β) r l) := by
  have x10 : x ≠ 10 := by rcases S.x with rfl | rfl <;> decide
  have pw : ∀ {k}, k ≤ 12 → 2 ^ k ≤ 4096 := fun h => Nat.pow_le_pow_right (n := 2) (by omega) h
  let s1 := (Stmt.set .i64 11 (c 1)).exec inp s
  obtain ⟨u1, u2⟩ := set_ok (inp := inp) (s := s) (i := 11) (e := c 1) (.lit 1 (by omega))
  have C1 : Cx x K Z s1 := C.exec (c := .set .i64 11 (c 1)) C.ok (S.nx (by decide) (by decide))
  have g1 : rg s1 14 = 2 ^ ρ := (u2 14 (by decide)).trans h14
  have H1 : At (K * β) 0 s s1 := by
    refine ⟨u1, Out.rfl, fun l _ q i _ hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [Nat.pow_zero, Nat.mul_one]
    exact (T_zero _ q).symm
  let c3 := Stmt.for_ 10 (c 0) (c 8) (c 1) (round4 x t)
  let s3 := c3.exec inp s1
  have H3 : s3.ok = true ∧ ∃ k, k ≤ ρ ∧ ρ < k + 2 ∧ At (K * β) k s s3 := by
    have key := for_rule (inp := inp) (x := 10) (lo := c 0) (hi := c 8) (step := c 1)
      (body := round4 x t) (s := s1)
      (fun n t => ∃ k, k ≤ ρ ∧ (ρ < k + 2 ∨ 2 * n ≤ k) ∧ At (K * β) k s t)
      (.lit 0 (by omega)) (.lit 8 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) C1.ok
      (fun n t a ⟨k, h1, h2, h3, h4⟩ =>
        ⟨k, h1, h2, (congrArg _ (setVar_ne t a (by simp))).trans h3, h4⟩)
      ⟨0, by omega, Or.inr (by omega), H1⟩ ?_
    · rw [trip_one] at key
      obtain ⟨k1, k, h1, h2, h3⟩ := key
      exact ⟨k1, k, h1, by omega, h3⟩
    · intro n u _ ⟨k, h1, h2, h3, h4, h5⟩ hu A _
      have Cu : Cx x K Z u := C1.around A hu x10
        (S.nx (show _ ∉ (round4 0 0).assigned by decide) (show _ ∉ (round4 0 0).assigned by decide))
      have g : rg u 14 = 2 ^ ρ := (rg_around A (by decide) (show _ ∉ (round4 0 0).assigned by decide)).trans g1
      have hk := pw (Nat.le_trans h1 hρ)
      have m4 : ∀ {v : St}, rg v 11 = 2 ^ k → EvN v.vars (q 11 * c 4) (2 ^ (k + 2)) := fun h =>
        ((EvN.var h).mul (.lit 4 (by omega)) (by omega)).to (by rw [Nat.pow_add])
      rw [round4, show ∀ a b, (Stmt.ite (.cmp .ule (q 11 * c 4) (q 14)) a b).exec inp u = _ from fun a b =>
        exec_ite (p := k + 2 ≤ ρ) (((m4 h3).ule (b := q 14) g).trans
        (decide_eq_decide.mpr (Nat.pow_le_pow_iff_right (by omega))))]
      by_cases h : k + 2 ≤ ρ
      · rw [ite_eq_left h]
        have hQ : 4096 = 2 ^ (12 - k - 2) * (4 * 2 ^ k) := split_pow (m := 12) (r := 2) (by omega)
        obtain ⟨r1, r2, r3⟩ := pass4_ok (inp := inp) S Cu h3 (Nat.two_pow_pos k) hQ
        have h11 : rg ((pass4 x t).exec inp u) 11 = 2 ^ k := (rg_exec (pass4_as (by decide))).trans h3
        exact ⟨r1, k + 2, h, by omega, (set_ok (inp := inp) (m4 h11)).1, h4.trans r2,
          fun l hl => (h5 l hl).four hQ (by omega) (r3 l hl)⟩
      · rw [ite_eq_right h]; exact ⟨hu, k, h1, by omega, h3, h4, h5⟩
  have C3 : Cx x K Z s3 := C1.exec (c := c3) H3.1
    (S.nx (show _ ∉ (Stmt.for_ 10 (c 0) (c 8) (c 1) (round4 0 0)).assigned by decide)
      (show _ ∉ (Stmt.for_ 10 (c 0) (c 8) (c 1) (round4 0 0)).assigned by decide))
  have g3 : rg s3 14 = 2 ^ ρ :=
    (rg_exec (c := c3) (show _ ∉ (Stmt.for_ 10 (c 0) (c 8) (c 1) (round4 0 0)).assigned by decide)).trans g1
  show ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 x t) .skip).exec inp s3).ok = true ∧
    Out (K * β) s ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 x t) .skip).exec inp s3) ∧ ∀ l, l < 16 →
      Lev (ln (K * β) s l) 4096 ρ (ln (K * β) ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 x t) .skip).exec inp s3) l)
  obtain ⟨h3ok, k, h1, h2, h3, h4, h5⟩ := H3
  rw [show ∀ a b, (Stmt.ite (.cmp .ult (q 11) (q 14)) a b).exec inp s3 = _ from fun a b =>
    exec_ite (p := k + 1 ≤ ρ) ((EvN.ult (a := q 11) (b := q 14) h3 g3).trans
    (decide_eq_decide.mpr (Nat.pow_lt_pow_iff_right (by omega))))]
  by_cases h : k + 1 ≤ ρ
  · rw [ite_eq_left h]
    have hQ : 4096 = 2 ^ (12 - k - 1) * (2 * 2 ^ k) := split_pow (m := 12) (r := 1) (by omega)
    obtain ⟨r1, r2, r3⟩ := pass2_ok (inp := inp) S C3 h3 (Nat.two_pow_pos k) hQ
    obtain rfl : ρ = k + 1 := by omega
    exact ⟨r1, h4.trans r2, fun l hl => (h5 l hl).two hQ (by omega) (r3 l hl)⟩
  · rw [ite_eq_right h]
    obtain rfl : k = ρ := by omega
    exact ⟨h3ok, h4, h5⟩

/-! ## Gathering -/

theorem gather_ok {inp : Nat → ByteArray} {s : St} {r Q : Nat} {body : List Stmt} (S : Sl x t K β Z) (C : Cx x K Z s)
    (g : Nat → Nat → Nat → W32) (h14 : rg s 14 = r) (h15 : rg s 15 = Q) (hr : r * Q = 4096)
    (na : ∀ n, (Ty.i64, n) ∉ (block body).assigned)
    (hb : ∀ u i j, (∀ n, n ≠ 18 → n ≠ 19 → rg u n = rg s n) → rg u 18 = j → rg u 19 = i → i < Q → j < r → Cx x K Z u →
      ∃ v, (block body).exec inp u = putV v 0 (K * β + 16 * (r * i + j)) (g i j) ∧ v.ok = true ∧ v.bufs = u.bufs) :
    let w := (gather body).exec inp s
    w.ok = true ∧ Out (K * β) s w ∧ ∀ l, l < 16 → ∀ i j, i < Q → j < r → ln (K * β) w l (r * i + j) = ⟨g i j l⟩ := by
  have x18 : x ≠ 18 := by rcases S.x with rfl | rfl <;> decide
  have x19 : x ≠ 19 := by rcases S.x with rfl | rfl <;> decide
  have pl : ∀ {i j}, i < Q → j < r → r * i + j < 4096 := fun {i j} hi hj => by
    have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ, hr] at this; omega
  have hr0 : r ≤ 4096 := by rw [← hr]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun e => by rw [e] at hr; omega)
  have hQ0 : Q ≤ 4096 := by rw [← hr]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => by rw [e] at hr; omega)
  have key := for_rule (inp := inp) (x := 18) (lo := c 0) (hi := q 14) (step := c 1)
    (body := .for_ 19 (c 0) (q 15) (c 1) (block body)) (s := s)
    (fun J t => Out (K * β) s t ∧ ∀ l, l < 16 → ∀ i j, i < Q → j < r → j < J → ln (K * β) t l (r * i + j) = ⟨g i j l⟩)
    (.lit 0 (by omega)) (.var h14) (.lit 1 (by omega)) (by omega)
    (by omega) C.ok (fun _ _ _ h => h) ⟨Out.rfl, fun _ _ _ _ _ _ h => absurd h (by omega)⟩ ?_
  · rw [trip_one] at key
    exact ⟨key.1, key.2.1, fun l hl i j hi hj => key.2.2 l hl i j hi hj hj⟩
  · intro J t hJ ⟨O, T⟩ ht A h18
    rw [Nat.zero_add, Nat.mul_one] at hJ h18
    have Ct : Cx x K Z t := C.around A ht x18 (by simp [Stmt.assigned, na, x19])
    have key := for_rule (inp := inp) (x := 19) (lo := c 0) (hi := q 15) (step := c 1) (body := block body) (s := t)
      (fun I t => Out (K * β) s t ∧ ∀ l, l < 16 → ∀ i j, i < Q → j < r → (j < J ∨ j = J ∧ i < I) →
        ln (K * β) t l (r * i + j) = ⟨g i j l⟩)
      (.lit 0 (by omega)) (.var ((rg_around A (by decide) (by simp [Stmt.assigned, na])).trans h15)) (.lit 1 (by omega)) (by omega)
      (by omega) ht (fun _ _ _ h => h) ⟨O, fun l hl i j hi hj h => T l hl i j hi hj (by omega)⟩ ?_
    · rw [trip_one] at key
      exact ⟨key.1, key.2.1, fun l hl i j hi hj h => key.2.2 l hl i j hi hj (by omega)⟩
    · intro I u hI ⟨O, T⟩ hu B h19
      rw [Nat.zero_add, Nat.mul_one] at hI h19
      have Cu := Ct.around B hu x19 (na _)
      obtain ⟨v, e, v1, v2⟩ := hb u I J
        (fun n h h' => (rg_around B h' (na _)).trans (rg_around A h (by simp [Stmt.assigned, na, h'])))
        ((rg_around B (by decide) (na _)).trans h18) h19 hI hJ Cu
      have hz : (K * β + 16 * (r * I + J) + 16) * 4 ≤ (v.bufs.get 0).size := by
        rw [v2, Cu.z]; exact S.lt (pl hI hJ)
      have hv : ∀ l p, ln (K * β) v l p = ln (K * β) u l p := fun l p => by unfold ln; rw [v2]
      rw [e]
      refine ⟨v1, fun y hy => ?_, fun l hl i j hi hj h => ?_⟩
      · rw [out_putV hz (pl hI hJ) y hy, v2]; exact O y hy
      · rw [ln_putV hz hl, hv]
        by_cases h' : r * i + j = r * I + J
        · obtain ⟨rfl, rfl⟩ := two_idx (ld := r) (p := i) (p' := I) hj hJ (by rw [Nat.mul_comm i, Nat.mul_comm I]; exact h')
          rw [ite_eq_left rfl]
        · rw [ite_eq_right h']
          refine T l hl i j hi hj ?_
          rcases h with h | ⟨rfl, h⟩
          · exact Or.inl h
          · refine Or.inr ⟨rfl, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
            · exact h
            · exact absurd rfl h'

/-- Gather and transform: vector `2 ^ ρ * i + j` is number `j` of the transform of group `i`. -/
theorem phase_ok {inp : Nat → ByteArray} {s : St} {ρ Q : Nat} {body : List Stmt} (S : Sl x t K β Z) (C : Cx x K Z s)
    (hρ : ρ ≤ 12) (g : Nat → Nat → Nat → W32) (h14 : rg s 14 = 2 ^ ρ) (h15 : rg s 15 = Q) (hr : 2 ^ ρ * Q = 4096)
    (na : ∀ n, (Ty.i64, n) ∉ (block body).assigned)
    (hb : ∀ u i j, (∀ n, n ≠ 18 → n ≠ 19 → rg u n = rg s n) → rg u 18 = j → rg u 19 = i → i < Q → j < 2 ^ ρ → Cx x K Z u →
      ∃ v, (block body).exec inp u = putV v 0 (K * β + 16 * (2 ^ ρ * i + j)) (g i j) ∧ v.ok = true ∧ v.bufs = u.bufs) :
    let w := (block (gather body :: groups x t)).exec inp s
    Cx x K Z w ∧ Out (K * β) s w ∧ ∀ l, l < 16 → ∀ i j, i < Q → j < 2 ^ ρ →
      ln (K * β) w l (2 ^ ρ * i + j) = row (2 ^ ρ) j fun j' => ⟨g i j' l⟩ := by
  obtain ⟨a1, a2, a3⟩ := gather_ok (inp := inp) S C g h14 h15 hr na hb
  have as : ∀ n, n ≠ 18 → n ≠ 19 → (Ty.i64, n) ∉ (gather body).assigned := fun n h h' => by
    simp [gather, Stmt.assigned, na, h, h']
  have C1 := C.exec (c := gather body) a1 (S.nx (as 3 (by decide) (by decide)) (as 4 (by decide) (by decide)))
  obtain ⟨b1, b2, b3⟩ := groups_ok (inp := inp) S C1 hρ ((rg_exec (as 14 (by decide) (by decide))).trans h14)
  rw [exec_block_cons]
  refine ⟨C1.exec (c := block (groups x t)) b1 (S.nx (groups_as (by decide)) (groups_as (by decide))), a2.trans b2,
    fun l hl i j hi hj => ?_⟩
  have h := b3 l hl i j (by have := word_le (sz := 2 ^ ρ) hi; rwa [Nat.mul_comm Q, hr] at this) hj
  rw [Nat.mul_comm (2 ^ ρ) i, h]
  refine row_congr fun j' hj' => ?_
  rw [Nat.mul_comm i]; exact a3 l hl i j' hi hj'

end
end LeanNative.Loop.WalshP
