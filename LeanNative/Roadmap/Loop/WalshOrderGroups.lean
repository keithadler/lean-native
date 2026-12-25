import LeanNative.Roadmap.Loop.WalshOrderK
import LeanNative.Roadmap.Loop.WalshLanes

/-!
# The groups of an area: every lane of every column is transformed

An area is `N` vectors of buffer `b`, from vector `O` on. `ln b O s l p` is lane `l` of vector `p` of the area. The
proofs follow `WalshParGroups`, where the area is a slice of 4096 vectors.
-/

namespace LeanNative.Loop.WalshO
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open LeanNative.Loop.Walsh (G2 G4 G2_congr G4_congr Lev T T_zero split_pow)
open LeanNative.Loop.WalshP (addv subv laneStep Ix Ix.regs vget add_ev sub_ev vset_ev rg_exec rg_around)

/-- The area is in a buffer of `Z` bytes. -/
structure Ar (O N Z : Nat) : Prop where
  z : (O + N) * 64 ≤ Z
  h : Z < 2 ^ 62

/-- What holds of the state all the time. -/
structure Cx (b O Z : Nat) (s : St) : Prop where
  ok : s.ok = true
  o : rg s 21 = O
  z : (s.bufs.get b).size = Z

def ln (b O : Nat) (s : St) (l p : Nat) : UInt32 := ⟨rd .i32 (s.bufs.get b) (16 * (O + p) + l)⟩

/-- Words outside the area are the same. -/
def Out (b O N : Nat) (s t : St) : Prop :=
  ∀ y, (y < 16 * O ∨ 16 * (O + N) ≤ y) → rd .i32 (t.bufs.get b) y = rd .i32 (s.bufs.get b) y

theorem Out.rfl {b O N : Nat} {s : St} : Out b O N s s := fun _ _ => by rfl
theorem Out.trans {b O N : Nat} {s t u : St} (h : Out b O N s t) (h' : Out b O N t u) : Out b O N s u :=
  fun y hy => (h' y hy).trans (h y hy)

section
variable {b O N Z : Nat}

theorem Ar.at (S : Ar O N Z) {env : Env} {i : Q} {p : Nat} (ho : EvN env (q 21) O) (hi : EvN env i p)
    (hp : p < N) : EvN env (at_ i) (16 * (O + p) * 4) := by
  obtain ⟨hz, hz'⟩ := S
  exact ((ho.add hi (by omega)).mul (.lit 64 (by omega)) (by omega)).to (by omega)

theorem Ar.lt (S : Ar O N Z) {p : Nat} (hp : p < N) : (16 * (O + p) + 16) * 4 ≤ Z := by
  have := S.z; omega

/-- A load. -/
theorem ldv_ok (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {i : Q} {p v : Nat}
    (hi : EvN s.vars i p) (hp : p < N) :
    (ldv b v i).exec inp s = s.setVar (.vec 16 .i32, v) (L16 fun l => (ln b O s l p).toBitVec) :=
  exec_vload (src := .priv b) (S.at C.o hi hp) (by show _ ≤ (s.bufs.get b).size; rw [C.z]; exact S.lt hp)

/-- A store, on the lanes. -/
theorem ln_putV {p l r : Nat} {s : St} {f : Nat → W32} (hz : (16 * (O + p) + 16) * 4 ≤ (s.bufs.get b).size) (hl : l < 16) :
    ln b O (putV s b (16 * (O + p)) f) l r = if r = p then ⟨f l⟩ else ln b O s l r := by
  refine (congrArg UInt32.ofBitVec (rd_putV hz _)).trans ?_
  by_cases e : r = p
  · subst e
    rw [ite_eq_left (by omega), ite_eq_left (by rfl)]; exact congrArg (fun x => UInt32.ofBitVec (f x)) (by omega)
  · rw [ite_eq_right (by omega), ite_eq_right e]; rfl

theorem out_putV {p : Nat} {s : St} {f : Nat → W32} (hz : (16 * (O + p) + 16) * 4 ≤ (s.bufs.get b).size) (hp : p < N) :
    Out b O N s (putV s b (16 * (O + p)) f) := fun y hy => by
  rw [rd_putV hz, ite_eq_right (by omega)]

theorem stv_ok (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {i : Q} {p : Nat} {e : W16} {f : Nat → W32}
    (hi : EvN s.vars i p) (hp : p < N) (he : e.eval s.vars = L16 f) :
    (stv b i e).exec inp s = putV s b (16 * (O + p)) f :=
  exec_vstore (S.at C.o hi hp) he (by rw [C.z]; exact S.lt hp)

theorem Cx.put {s : St} (S : Ar O N Z) (C : Cx b O Z s) {p : Nat} (hp : p < N) (f : Nat → W32) :
    Cx b O Z (putV s b (16 * (O + p)) f) :=
  ⟨C.ok, C.o, (size_putV (by rw [C.z]; exact S.lt hp)).trans C.z⟩

/-- Stores to four places, one after the other. -/
theorem put4 (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {x y d g : Q} {p0 p1 p2 p3 : Nat}
    {e0 e1 e2 e3 : W16} {f0 f1 f2 f3 : Nat → W32}
    (ha : Ix s x p0) (hb : Ix s y p1) (hd : Ix s d p2) (hg : Ix s g p3)
    (h0 : p0 < N) (h1 : p1 < N) (h2 : p2 < N) (h3 : p3 < N)
    (x0 : e0.eval s.vars = L16 f0) (x1 : e1.eval s.vars = L16 f1) (x2 : e2.eval s.vars = L16 f2) (x3 : e3.eval s.vars = L16 f3) :
    let r := (block [stv b x e0, stv b y e1, stv b d e2, stv b g e3]).exec inp s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ p, ln b O r l p =
      if p = p3 then ⟨f3 l⟩ else if p = p2 then ⟨f2 l⟩ else if p = p1 then ⟨f1 l⟩ else if p = p0 then ⟨f0 l⟩ else ln b O s l p := by
  intro r
  have C1 := C.put S h0 f0
  have C2 := C1.put S h1 f1
  have C3 := C2.put S h2 f2
  have z : ∀ {u : St}, Cx b O Z u → ∀ {p}, p < N → (16 * (O + p) + 16) * 4 ≤ (u.bufs.get b).size :=
    fun C _ hp => by rw [C.z]; exact S.lt hp
  have e : r = putV (putV (putV (putV s b (16 * (O + p0)) f0) b (16 * (O + p1)) f1) b (16 * (O + p2)) f2) b (16 * (O + p3)) f3 := by
    show (block [stv b x e0, stv b y e1, stv b d e2, stv b g e3]).exec inp s = _
    rw [exec_block_cons, stv_ok S C (ha s fun _ => rfl) h0 x0, exec_block_cons, stv_ok S C1 (hb (putV s b _ f0) fun _ => rfl) h1 x1,
      exec_block_cons, stv_ok S C2 (hd (putV (putV s b _ f0) b _ f1) fun _ => rfl) h2 x2, exec_block_cons,
      stv_ok S C3 (hg (putV (putV (putV s b _ f0) b _ f1) b _ f2) fun _ => rfl) h3 x3]
    rfl
  rw [e]
  refine ⟨C.ok, ((out_putV (z C h0) h0).trans (out_putV (z C1 h1) h1)).trans ((out_putV (z C2 h2) h2).trans (out_putV (z C3 h3) h3)),
    fun l hl p => ?_⟩
  rw [ln_putV (z C3 h3) hl, ln_putV (z C2 h2) hl, ln_putV (z C1 h1) hl, ln_putV (z C h0) hl]

theorem Cx.vec {s : St} (C : Cx b O Z s) (v : Nat) (a : Vector W32 16) : Cx b O Z (s.setVar (.vec 16 .i32, v) a) :=
  ⟨C.ok, ((Same.vec s v a).rg 21).trans C.o, C.z⟩

theorem but4_ok (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {x y d g : Q} {p0 p1 p2 p3 : Nat}
    (ha : Ix s x p0) (hb : Ix s y p1) (hd : Ix s d p2) (hg : Ix s g p3)
    (h0 : p0 < N) (h1 : p1 < N) (h2 : p2 < N) (h3 : p3 < N) :
    let r := (block (but4 b x y d g)).exec inp s
    let A := ln b O s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ p, ln b O r l p =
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
  have C1 : Cx b O Z s1 := C.vec _ _
  have C2 : Cx b O Z s2 := C1.vec _ _
  have C3 : Cx b O Z s3 := C2.vec _ _
  have C8 : Cx b O Z s8 := ((((C3.vec _ _).vec _ _).vec _ _).vec _ _).vec _ _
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
  have e : r = (block [stv b x (addv 4 6), stv b y (addv 5 7), stv b d (subv 4 6), stv b g (subv 5 7)]).exec inp s8 := by
    show (block (but4 b x y d g)).exec inp s = _
    rw [but4, exec_block_cons, ldv_ok S C (ha s fun _ => rfl) h0, exec_block_cons, show (ldv b 1 y).exec inp (s.setVar _ _) = s2 from ldv_ok S C1 (hb s1 k1.rg) h1,
      exec_block_cons, show (ldv b 2 d).exec inp s2 = s3 from ldv_ok S C2 (hd s2 k2.rg) h2,
      exec_block_cons, show (ldv b 3 g).exec inp s3 = s4 from ldv_ok S C3 (hg s3 k3.rg) h3,
      exec_block_cons, show (Stmt.vset 16 .i32 4 (addv 0 1)).exec inp s4 = s5 from vset_ev y4,
      exec_block_cons, show (Stmt.vset 16 .i32 5 (subv 0 1)).exec inp s5 = s6 from vset_ev y5,
      exec_block_cons, show (Stmt.vset 16 .i32 6 (addv 2 3)).exec inp s6 = s7 from vset_ev y6,
      exec_block_cons, show (Stmt.vset 16 .i32 7 (subv 2 3)).exec inp s7 = s8 from vset_ev y7]
  have ix : ∀ {e : Q} {p : Nat}, Ix s e p → Ix s8 e p := fun h u hu => h u fun i => (hu i).trans (k8.rg i)
  rw [e]
  obtain ⟨r1, r2, r3⟩ := put4 S (inp := inp) C8 (ix ha) (ix hb) (ix hd) (ix hg) h0 h1 h2 h3
    (add_ev z4 z6) (add_ev z5 z7) (sub_ev z4 z6) (sub_ev z5 z7)
  exact ⟨r1, r2, r3⟩

theorem but2_ok (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {x y : Q} {p0 p1 : Nat}
    (ha : Ix s x p0) (hb : Ix s y p1) (h0 : p0 < N) (h1 : p1 < N) :
    let r := (block (but2 b x y)).exec inp s
    let A := ln b O s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ p, ln b O r l p =
      if p = p1 then A l p0 - A l p1 else if p = p0 then A l p0 + A l p1 else A l p := by
  intro r A
  let V := fun p => L16 fun l => (A l p).toBitVec
  let s1 := s.setVar (.vec 16 .i32, 0) (V p0)
  let s2 := s1.setVar (.vec 16 .i32, 1) (V p1)
  have k1 : Same s s1 := Same.vec _ _ _
  have k2 : Same s s2 := k1.trans (Same.vec _ _ _)
  have C1 : Cx b O Z s1 := C.vec _ _
  have C2 : Cx b O Z s2 := C1.vec _ _
  have x0 : (w 0).eval s2.vars = V p0 := (vget s1 _ (by decide)).trans (setVar_same _ _ _)
  have x1 : (w 1).eval s2.vars = V p1 := setVar_same _ _ _
  let f0 : Nat → W32 := fun l => (A l p0).toBitVec + (A l p1).toBitVec
  let f1 : Nat → W32 := fun l => (A l p0).toBitVec - (A l p1).toBitVec
  have C3 := C2.put S h0 f0
  have z : ∀ {u : St}, Cx b O Z u → ∀ {p}, p < N → (16 * (O + p) + 16) * 4 ≤ (u.bufs.get b).size :=
    fun C _ hp => by rw [C.z]; exact S.lt hp
  have e : r = putV (putV s2 b (16 * (O + p0)) f0) b (16 * (O + p1)) f1 := by
    show (block (but2 b x y)).exec inp s = _
    rw [but2, exec_block_cons, ldv_ok S C (ha s fun _ => rfl) h0, exec_block_cons, show (ldv b 1 y).exec inp (s.setVar _ _) = s2 from ldv_ok S C1 (hb s1 k1.rg) h1,
      exec_block_cons, stv_ok S C2 (f := f0) (ha s2 k2.rg) h0 (add_ev x0 x1),
      exec_block_cons, stv_ok S C3 (f := f1) (hb (putV s2 b _ f0) k2.rg) h1 (sub_ev x0 x1)]
    rfl
  rw [e]
  refine ⟨C.ok, (out_putV (s := s2) (z C2 h0) h0).trans (out_putV (z C3 h1) h1), fun l hl p => ?_⟩
  rw [ln_putV (z C3 h1) hl, ln_putV (z C2 h0) hl]
  rfl

/-! ## Passes -/

theorem Cx.exec {inp : Nat → ByteArray} {d : Stmt} {s : St} (C : Cx b O Z s) (h : (d.exec inp s).ok = true)
    (h' : (Ty.i64, 21) ∉ d.assigned) : Cx b O Z (d.exec inp s) :=
  ⟨h, (rg_exec h').trans C.o, (exec_size ..).trans C.z⟩

theorem Cx.around {d : Stmt} {s u : St} {y : Nat} (C : Cx b O Z s) (A : Around d y s u) (h : u.ok = true) (hy : 21 ≠ y)
    (h' : (Ty.i64, 21) ∉ d.assigned) : Cx b O Z u :=
  ⟨h, (rg_around A hy h').trans C.o, (A.size b).trans C.z⟩

/-- An expression that has the value `h` wherever `q 11` has it: `q 11`, or the constant `h`. -/
def Dist (e : Q) (h : Nat) : Prop := ∀ u : St, rg u 11 = h → EvN u.vars e h

/-- As `Walsh.pass_ok`, for the 16 lanes at once. -/
theorem pass_ok {inp : Nat → ByteArray} {bd : Stmt} {hE stepE : Q} {s : St} {Q R h : Nat}
    (G : (Nat → UInt32) → Nat → Nat → Nat → UInt32) (S : Ar O N Z) (C : Cx b O Z s) (hR : 0 < R) (h14 : rg s 14 = N)
    (hh : rg s 11 = h) (D : Dist hE h) (h0 : 0 < h) (hN : 0 < N) (hQ : N = Q * (R * h)) (hst : EvN s.vars stepE (R * h))
    (ax : (Ty.i64, 21) ∉ bd.assigned) (a11 : (Ty.i64, 11) ∉ bd.assigned) (a12 : (Ty.i64, 12) ∉ bd.assigned)
    (hG : ∀ A B q i, (∀ c, c < R → A (pos R h q i c) = B (pos R h q i c)) → G A q i = G B q i)
    (hb : ∀ u q j, Cx b O Z u → rg u 11 = h → rg u 12 = q * (R * h) → rg u 13 = j → q < Q → j < h →
      (bd.exec inp u).ok = true ∧ Out b O N u (bd.exec inp u) ∧ ∀ l, l < 16 →
      (∀ c, c < R → ln b O (bd.exec inp u) l (pos R h q j c) = G (ln b O u l) q j c) ∧
      ∀ r, (∀ c, c < R → r ≠ pos R h q j c) → ln b O (bd.exec inp u) l r = ln b O u l r) :
    let r := (Stmt.for_ 12 (c 0) (E3.q 14) stepE (.for_ 13 (c 0) hE (c 1) bd)).exec inp s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < R →
      ln b O r l (pos R h q i c) = G (ln b O s l) q i c := by
  have hd : 0 < R * h := Nat.mul_pos hR h0
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega
  have hle : R * h ≤ N := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hQ0
  have hhR : h ≤ R * h := Nat.le_mul_of_pos_left _ hR
  have hz := S.z
  have hz' := S.h
  have key := for_rule (inp := inp) (x := 12) (lo := c 0) (hi := E3.q 14) (step := stepE)
    (body := .for_ 13 (c 0) hE (c 1) bd) (s := s)
    (fun q t => Out b O N s t ∧ ∀ l, l < 16 → Tile R h Q q 0 (ln b O s l) (G (ln b O s l)) (ln b O t l))
    (.lit 0 (by omega)) ((EvN.var h14).to hQ) hst hd
    (by omega) C.ok (fun _ _ _ h => h) ⟨Out.rfl, fun l _ => Tile.start fun _ => rfl⟩ ?_
  · refine ⟨key.1, key.2.1, fun l hl q i c hq hi hc => ?_⟩
    have := key.2.2 l hl
    rw [trip_mul hd] at this
    exact this.done hq hi hc
  · intro q t hq ⟨O', T⟩ ht A h12
    have hq : q < Q := by
      rw [Nat.zero_add] at hq; exact Nat.lt_of_mul_lt_mul_right hq
    rw [Nat.zero_add] at h12
    have Ct : Cx b O Z t := C.around A ht (by decide) (by simp [Stmt.assigned, ax])
    have h11 : rg t 11 = h := (rg_around A (by decide) (by simp [Stmt.assigned, a11])).trans hh
    have key := for_rule (inp := inp) (x := 13) (lo := c 0) (hi := hE) (step := c 1)
      (body := bd) (s := t)
      (fun j u => Out b O N s u ∧ ∀ l, l < 16 → Tile R h Q q j (ln b O s l) (G (ln b O s l)) (ln b O u l))
      (.lit 0 (by omega)) (D t h11)
      (.lit 1 (by omega)) (by omega) (by omega) ht (fun _ _ _ h => h) ⟨O', T⟩ ?_
    · refine ⟨key.1, key.2.1, fun l hl => ?_⟩
      have := key.2.2 l hl
      rw [trip_one] at this
      exact this.next
    · intro j u hj ⟨O', T⟩ hu B h13
      rw [Nat.zero_add, Nat.mul_one] at hj h13
      obtain ⟨r1, r2, r3⟩ := hb u q j (Ct.around B hu (by decide) ax) ((rg_around B (by decide) a11).trans h11)
        ((rg_around B (by decide) a12).trans h12) h13 hq hj
      refine ⟨r1, O'.trans r2, fun l hl => (T l hl).step hj (fun c hc => ?_) (r3 l hl).2⟩
      rw [(r3 l hl).1 c hc, hG (ln b O u l) (ln b O s l) q j fun c hc => (T l hl).todo hq hj hc]

theorem pass2_ok {inp : Nat → ByteArray} {s : St} {Q h : Nat} {hE : E3.Q} (S : Ar O N Z) (C : Cx b O Z s) (h14 : rg s 14 = N)
    (hh : rg s 11 = h) (D : Dist hE h) (h0 : 0 < h) (hN : 0 < N) (hQ : N = Q * (2 * h)) :
    let r := (pass2 b hE).exec inp s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < 2 →
      ln b O r l (pos 2 h q i c) = G2 (ln b O s l) h q i c := by
  have hz := S.z
  have hz' := S.h
  have hle : 2 * h ≤ N := by
    rw [hQ]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega)
  refine pass_ok (fun A => G2 A h) S C (by omega) h14 hh D h0 hN hQ
    (((D s hh).mul (.lit 2 (by omega)) (by omega)).to (by omega))
    (by simp [but2, block, Stmt.assigned, ldv, stv])
    (by simp [but2, block, Stmt.assigned, ldv, stv]) (by simp [but2, block, Stmt.assigned, ldv, stv]) G2_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have k := fun c hc => hQ ▸ pos_lt (R := 2) (c := c) hq hj hc
  have k0 := k 0 (by omega)
  have k1 := k 1 (by omega)
  obtain ⟨r1, r2, r3⟩ := but2_ok (inp := inp) S Cu (p0 := pos 2 h q j 0) (p1 := pos 2 h q j 1)
    (x := E3.q 12 + E3.q 13) (y := E3.q 12 + hE + E3.q 13)
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos at k0 ⊢
      exact (e12.add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos at k1 ⊢
      exact ((e12.add (D v e11) (by omega)).add e13 (by omega)).to (by omega))
    k0 k1
  refine ⟨r1, r2, fun l hl => ⟨fun c hc => ?_, fun r hr => ?_⟩⟩
  · rw [r3 l hl]
    match c, hc with
    | 0, _ => rw [ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 1, _ => rw [ite_eq_left rfl]; rfl
  · rw [r3 l hl, ite_eq_right (hr 1 (by omega)), ite_eq_right (hr 0 (by omega))]

theorem pass4_ok {inp : Nat → ByteArray} {s : St} {Q h : Nat} {hE : E3.Q} (S : Ar O N Z) (C : Cx b O Z s) (h14 : rg s 14 = N)
    (hh : rg s 11 = h) (D : Dist hE h) (h0 : 0 < h) (hN : 0 < N) (hQ : N = Q * (4 * h)) :
    let r := (pass4 b hE).exec inp s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < 4 →
      ln b O r l (pos 4 h q i c) = G4 (ln b O s l) h q i c := by
  have hz := S.z
  have hz' := S.h
  have hle : 4 * h ≤ N := by
    rw [hQ]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega)
  refine pass_ok (fun A => G4 A h) S C (by omega) h14 hh D h0 hN hQ
    (((D s hh).mul (.lit 4 (by omega)) (by omega)).to (by omega))
    (by simp [but4, block, Stmt.assigned, ldv, stv])
    (by simp [but4, block, Stmt.assigned, ldv, stv]) (by simp [but4, block, Stmt.assigned, ldv, stv]) G4_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have k := fun c hc => hQ ▸ pos_lt (R := 4) (c := c) hq hj hc
  have k3 := k 3 (by omega)
  unfold pos at k3
  obtain ⟨r1, r2, r3⟩ := but4_ok (inp := inp) S Cu (p0 := pos 4 h q j 0) (p1 := pos 4 h q j 1)
    (p2 := pos 4 h q j 2) (p3 := pos 4 h q j 3)
    (x := E3.q 12 + E3.q 13) (y := E3.q 12 + hE + E3.q 13) (d := E3.q 12 + hE * c 2 + E3.q 13)
    (g := E3.q 12 + hE * c 3 + E3.q 13)
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact (e12.add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact ((e12.add (D v e11) (by omega)).add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact ((e12.add ((D v e11).mul (.lit 2 (by omega)) (by omega)) (by omega)).add e13 (by omega)).to (by omega))
    (fun v hv => by
      obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
      unfold pos
      exact ((e12.add ((D v e11).mul (.lit 3 (by omega)) (by omega)) (by omega)).add e13 (by omega)).to (by omega))
    (k 0 (by omega)) (k 1 (by omega)) (k 2 (by omega)) (k 3 (by omega))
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

/-! ## Columns -/

/-- `Lev` for each of `g` columns: entry `j` of column `v` is at `g * j + v`. -/
def LevC (f : Nat → UInt32) (g M k : Nat) (A : Nat → UInt32) : Prop :=
  ∀ v, v < g → Lev (fun j => f (g * j + v)) M k fun j => A (g * j + v)

theorem pos_col (g R h q i c v : Nat) : g * pos R h q i c + v = pos R (g * h) q (g * i + v) c := by
  unfold pos
  rw [Nat.mul_add, Nat.mul_add, show q * (R * (g * h)) = g * (q * (R * h)) by ac_rfl,
    show c * (g * h) = g * (c * h) by ac_rfl]
  omega

theorem col_lt {g h i v : Nat} (hi : i < h) (hv : v < g) : g * i + v < g * h := by
  have := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this; omega

theorem LevC.two {f : Nat → UInt32} {g M Q k : Nat} {A A' : Nat → UInt32} (L : LevC f g M k A)
    (hM : M = Q * (2 * 2 ^ k)) (hk : k < 64) (hA : ∀ q i c, q < Q → i < g * 2 ^ k → c < 2 →
      A' (pos 2 (g * 2 ^ k) q i c) = G2 A (g * 2 ^ k) q i c) : LevC f g M (k + 1) A' := fun v hv =>
  (L v hv).two hM hk fun q i c hq hi hc => by
    show A' (g * _ + v) = _
    rw [pos_col, hA q _ c hq (col_lt hi hv) hc]
    match c, hc with
    | 0, _ => simp only [G2, pos_col]
    | 1, _ => simp only [G2, pos_col]

theorem LevC.four {f : Nat → UInt32} {g M Q k : Nat} {A A' : Nat → UInt32} (L : LevC f g M k A)
    (hM : M = Q * (4 * 2 ^ k)) (hk : k + 1 < 64) (hA : ∀ q i c, q < Q → i < g * 2 ^ k → c < 4 →
      A' (pos 4 (g * 2 ^ k) q i c) = G4 A (g * 2 ^ k) q i c) : LevC f g M (k + 2) A' := fun v hv =>
  (L v hv).four hM hk fun q i c hq hi hc => by
    show A' (g * _ + v) = _
    rw [pos_col, hA q _ c hq (col_lt hi hv) hc]
    match c, hc with
    | 0, _ => simp only [G4, pos_col]
    | 1, _ => simp only [G4, pos_col]
    | 2, _ => simp only [G4, pos_col]
    | 3, _ => simp only [G4, pos_col]

/-! ## All passes -/

theorem pass4_as {e : Q} {v : Var} (h : v ∉ (pass4 0 (c 0)).assigned) : v ∉ (pass4 b e).assigned := h
theorem groups_as {g : Nat} {v : Var} (h : v ∉ (block (groups 0 0)).assigned) : v ∉ (block (groups b g)).assigned := h
theorem groups_writes {g b' : Nat} (h : b' ≠ b) : b' ∉ (block (groups b g)).writes := by
  simp [groups, block, Stmt.writes, pass4, pass2, but4, but2, round4, ldv, stv, h]

/-- The groups of `2 ^ k` rows are done. -/
structure At (b O N g M k : Nat) (s u : St) : Prop where
  h : rg u 11 = g * 2 ^ k
  out : Out b O N s u
  lev : ∀ l, l < 16 → LevC (ln b O s l) g M k (ln b O u l)

theorem four_ok {inp : Nat → ByteArray} {s u : St} {g ρ k : Nat} {hE e : Q} (S : Ar O (g * 2 ^ ρ) Z) (hg : 0 < g) (hρ : ρ ≤ 33)
    (Cu : Cx b O Z u) (h14 : rg u 14 = g * 2 ^ ρ) (A : At b O (g * 2 ^ ρ) g (2 ^ ρ) k s u) (D : Dist hE (g * 2 ^ k))
    (he : ∀ v : St, rg v 11 = g * 2 ^ k → EvN v.vars e (g * 2 ^ (k + 2))) (h : k + 2 ≤ ρ) :
    let r := (Stmt.seq (pass4 b hE) (.set .i64 11 e)).exec inp u
    r.ok = true ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) (k + 2) s r := by
  have hM : 2 ^ ρ = 2 ^ (ρ - k - 2) * (4 * 2 ^ k) := split_pow (m := ρ) (r := 2) h
  have hQ : g * 2 ^ ρ = 2 ^ (ρ - k - 2) * (4 * (g * 2 ^ k)) := by
    rw [hM]; ac_rfl
  obtain ⟨r1, r2, r3⟩ := pass4_ok (inp := inp) S Cu h14 A.h D (Nat.mul_pos hg (Nat.two_pow_pos k))
    (Nat.mul_pos hg (Nat.two_pow_pos ρ)) hQ
  have h11 : rg ((pass4 b hE).exec inp u) 11 = g * 2 ^ k := (rg_exec (pass4_as (by decide))).trans A.h
  exact ⟨r1, (set_ok (inp := inp) (he _ h11)).1, A.out.trans r2, fun l hl => (A.lev l hl).four hM (by omega) (r3 l hl)⟩

theorem groups_ok {inp : Nat → ByteArray} {s : St} {g ρ : Nat} (S : Ar O (g * 2 ^ ρ) Z) (C : Cx b O Z s) (hg : 0 < g)
    (hρ : ρ ≤ 33) (h14 : rg s 14 = g * 2 ^ ρ) :
    let r := (block (groups b g)).exec inp s
    r.ok = true ∧ Out b O (g * 2 ^ ρ) s r ∧ ∀ l, l < 16 → LevC (ln b O s l) g (2 ^ ρ) ρ (ln b O r l) := by
  have hz := S.z
  have hz' := S.h
  have cmp : ∀ {k}, g * 2 ^ k ≤ g * 2 ^ ρ ↔ k ≤ ρ := fun {k} =>
    (Nat.mul_le_mul_left_iff hg).trans (Nat.pow_le_pow_iff_right (by omega))
  have p4 : ∀ k, g * 2 ^ (k + 2) = g * 2 ^ k * 4 := fun k => by rw [Nat.pow_add, Nat.mul_assoc]
  have gp : g ≤ g * 2 ^ ρ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ρ)
  let s1 := (Stmt.set .i64 11 (c g)).exec inp s
  obtain ⟨u1, u2⟩ := set_ok (inp := inp) (s := s) (i := 11) (e := c g) (.lit g (by omega))
  have C1 : Cx b O Z s1 := C.exec (d := .set .i64 11 (c g)) C.ok (by simp [Stmt.assigned])
  have g1 : rg s1 14 = g * 2 ^ ρ := (u2 14 (by decide)).trans h14
  have H1 : At b O (g * 2 ^ ρ) g (2 ^ ρ) 0 s s1 := by
    refine ⟨by rw [Nat.pow_zero, Nat.mul_one]; exact u1, Out.rfl, fun l _ v _ q i _ hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [Nat.pow_zero, Nat.mul_one]
    exact (T_zero (fun j => ln b O s l (g * j + v)) q).symm
  let c2 := Stmt.ite (.cmp .ule (c (g * 4)) (q 14)) (.seq (pass4 b (c g)) (.set .i64 11 (c (g * 4)))) .skip
  let s2 := c2.exec inp s1
  have H2 : s2.ok = true ∧ ∃ k, k ≤ ρ ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s s2 := by
    have e : s2 = _ := exec_ite (inp := inp) (s := s1) (c := .cmp .ule (c (g * 4)) (q 14))
      (a := .seq (pass4 b (c g)) (.set .i64 11 (c (g * 4)))) (b := .skip) (p := 0 + 2 ≤ ρ)
      (((EvN.lit (g * 4) (by omega)).ule (b := q 14) g1).trans (decide_eq_decide.mpr (by
        rw [← cmp, p4, Nat.pow_zero, Nat.mul_one])))
    rw [e]
    by_cases h : 0 + 2 ≤ ρ
    · rw [ite_eq_left h]
      have := four_ok (inp := inp) (hE := c g) (e := c (g * 4)) S hg hρ C1 g1 H1
        (fun u _ => (EvN.lit g (by omega)).to (by rw [Nat.pow_zero, Nat.mul_one]))
        (fun u _ => (EvN.lit (g * 4) (by omega)).to (by rw [p4, Nat.pow_zero, Nat.mul_one])) h
      exact ⟨this.1, _, h, this.2⟩
    · rw [ite_eq_right h]; exact ⟨C1.ok, 0, by omega, H1⟩
  have C2 : Cx b O Z s2 := C1.exec (d := c2) H2.1
    (show _ ∉ (Stmt.ite (.cmp .ule (c 0) (q 14)) (.seq (pass4 0 (c 0)) (.set .i64 11 (c 0))) .skip).assigned by decide)
  have g2 : rg s2 14 = g * 2 ^ ρ := (rg_exec (c := c2)
    (show _ ∉ (Stmt.ite (.cmp .ule (c 0) (q 14)) (.seq (pass4 0 (c 0)) (.set .i64 11 (c 0))) .skip).assigned by decide)).trans g1
  let c3 := Stmt.for_ 10 (c 0) (c 16) (c 1) (round4 b)
  let s3 := c3.exec inp s2
  have H3 : s3.ok = true ∧ ∃ k, k ≤ ρ ∧ ρ < k + 2 ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s s3 := by
    obtain ⟨_, k0, hk0, H2⟩ := H2
    have key := for_rule (inp := inp) (x := 10) (lo := c 0) (hi := c 16) (step := c 1)
      (body := round4 b) (s := s2)
      (fun n t => ∃ k, k ≤ ρ ∧ (ρ < k + 2 ∨ 2 * n ≤ k) ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s t)
      (.lit 0 (by omega)) (.lit 16 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) C2.ok
      (fun n t a ⟨k, h1, h2, h3⟩ =>
        ⟨k, h1, h2, (congrArg _ (setVar_ne t a (by simp))).trans h3.h, h3.out, h3.lev⟩)
      ⟨k0, hk0, Or.inr (by omega), H2⟩ ?_
    · rw [trip_one] at key
      obtain ⟨k1, k, h1, h2, h3⟩ := key
      exact ⟨k1, k, h1, by omega, h3⟩
    · intro n u _ ⟨k, h1, h2, h3⟩ hu A _
      have Cu : Cx b O Z u := C2.around A hu (by decide) (show _ ∉ (round4 0).assigned by decide)
      have g' : rg u 14 = g * 2 ^ ρ := (rg_around A (by decide) (show _ ∉ (round4 0).assigned by decide)).trans g2
      have hk := cmp.2 h1
      have m4 : ∀ v : St, rg v 11 = g * 2 ^ k → EvN v.vars (q 11 * c 4) (g * 2 ^ (k + 2)) := fun v h =>
        ((EvN.var h).mul (.lit 4 (by omega)) (by omega)).to (p4 k).symm
      rw [round4, show ∀ a d, (Stmt.ite (.cmp .ule (q 11 * c 4) (q 14)) a d).exec inp u = _ from fun a d =>
        exec_ite (p := k + 2 ≤ ρ) (((m4 u h3.h).ule (b := q 14) g').trans (decide_eq_decide.mpr cmp))]
      by_cases h : k + 2 ≤ ρ
      · rw [ite_eq_left h]
        have := four_ok (inp := inp) (hE := q 11) S hg hρ Cu g' h3 (fun _ h => h) m4 h
        exact ⟨this.1, k + 2, h, by omega, this.2⟩
      · rw [ite_eq_right h]; exact ⟨hu, k, h1, by omega, h3⟩
  have C3 : Cx b O Z s3 := C2.exec (d := c3) H3.1
    (show _ ∉ (Stmt.for_ 10 (c 0) (c 16) (c 1) (round4 0)).assigned by decide)
  have g3 : rg s3 14 = g * 2 ^ ρ :=
    (rg_exec (c := c3) (show _ ∉ (Stmt.for_ 10 (c 0) (c 16) (c 1) (round4 0)).assigned by decide)).trans g2
  show ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip).exec inp s3).ok = true ∧
    Out b O (g * 2 ^ ρ) s ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip).exec inp s3) ∧ ∀ l, l < 16 →
      LevC (ln b O s l) g (2 ^ ρ) ρ (ln b O ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip).exec inp s3) l)
  obtain ⟨h3ok, k, h1, h2, h3⟩ := H3
  rw [show ∀ a d, (Stmt.ite (.cmp .ult (q 11) (q 14)) a d).exec inp s3 = _ from fun a d =>
    exec_ite (p := k + 1 ≤ ρ) ((EvN.ult (a := q 11) (b := q 14) h3.h g3).trans
    (decide_eq_decide.mpr ((Nat.mul_lt_mul_left hg).trans (Nat.pow_lt_pow_iff_right (by omega)))))]
  by_cases h : k + 1 ≤ ρ
  · rw [ite_eq_left h]
    have hM : 2 ^ ρ = 2 ^ (ρ - k - 1) * (2 * 2 ^ k) := split_pow (m := ρ) (r := 1) h
    have hQ : g * 2 ^ ρ = 2 ^ (ρ - k - 1) * (2 * (g * 2 ^ k)) := by rw [hM]; ac_rfl
    obtain ⟨r1, r2, r3⟩ := pass2_ok (inp := inp) S C3 g3 h3.h (hE := q 11) (fun _ h => h)
      (Nat.mul_pos hg (Nat.two_pow_pos k)) (Nat.mul_pos hg (Nat.two_pow_pos ρ)) hQ
    obtain rfl : ρ = k + 1 := by omega
    exact ⟨r1, h3.out.trans r2, fun l hl => (h3.lev l hl).two hM (by omega) (r3 l hl)⟩
  · rw [ite_eq_right h]
    obtain rfl : k = ρ := by omega
    exact ⟨h3ok, h3.out, h3.lev⟩

end
end LeanNative.Loop.WalshO
