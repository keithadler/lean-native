import LeanNative.Roadmap.Loop.Reason
import LeanNative.Roadmap.Loop.WalshK
import LeanNative.Roadmap.Loop.WalshV3
import LeanNative.Roadmap.Loop.Witness

/-! # `walshK` computes the naive Walsh transform -/

abbrev LeanNative.Loop.Ty.i32 : LeanNative.Loop.Ty := .int .i32

namespace LeanNative.Loop.Walsh

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open _root_.Walsh (parity val row sum signed sign idx build)

/-! ## The source, with its parts named -/

/-- The naive program with element map `e` and start value `c`. -/
def naiveG (e : UInt32 → UInt32) (c : UInt32) (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if parity (i.toUInt64 &&& j.toUInt64) then acc - e a[j] else acc + e a[j]) c))
    (Array.emptyWithCapacity a.size)

/-- The unchanged benchmark program is the case `e = id`, `c = 0`. -/
theorem naiveG_walsh (a : Array UInt32) :
    _root_.Walsh.walshHadamard a = naiveG (fun x => x) 0 a := rfl

theorem naiveG_build (e : UInt32 → UInt32) (c : UInt32) (a : Array UInt32) :
    naiveG e c a = build a.size fun i => row a.size i (fun j => e (val a j)) + c := by
  have shift : ∀ (n : Nat) (f : Nat → UInt32),
      n.fold (fun i _ x => x + f i) c = sum n f + c := by
    intro n f
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      rw [Nat.fold_succ, ih, _root_.Walsh.sum_next, UInt32.add_assoc, UInt32.add_assoc,
        UInt32.add_comm c]
  unfold naiveG build
  rw [Array.emptyWithCapacity_eq]
  apply congrArg (fun f => a.size.fold f (#[] : Array UInt32))
  funext i _ out
  apply congrArg out.push
  unfold row
  refine Eq.trans ?_ (shift _ _)
  apply congrArg (fun f => a.size.fold f c)
  funext j hj x
  simp only [signed, sign, val, Array.getElem?_eq_getElem hj, Option.getD_some]
  split <;> simp [UInt32.sub_eq_add_neg]

/-! ## The payload of an `Array UInt32` -/

/-- One 64-bit little-endian slot `2 * v + 1` for each word `v`. -/
def slots (a : Array UInt32) : ByteArray :=
  packW .i64 a.size fun i => box32 (val a i).toBitVec

@[simp] theorem size_slots (a : Array UInt32) : (slots a).size = a.size * 8 := size_packW _ _ _

theorem rd_slots (a : Array UInt32) {i : Nat} (h : i < a.size) :
    rd .i64 (slots a) i = box32 (val a i).toBitVec := rd_packW (by decide) _ h

theorem slots_inj {a b : Array UInt32} (h : slots a = slots b) : a = b := by
  have hs : a.size = b.size := by
    have := congrArg ByteArray.size h
    rw [size_slots, size_slots] at this; omega
  apply Array.ext hs
  intro i h1 h2
  have := box32_inj ((rd_slots a h1).symm.trans ((congrArg (rd .i64 · i) h).trans (rd_slots b h2)))
  have := UInt32.toBitVec_inj.mp this
  simpa only [val, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.getD_some]
    using this

/-! ## Levels -/

/-- Entry `i` of the transform of the `2 ^ k` inputs from `b` on. -/
def T (f : Nat → UInt32) (k b i : Nat) : UInt32 := row (2 ^ k) i fun j => f (b + j)

theorem T_zero (f : Nat → UInt32) (b : Nat) : T f 0 b 0 = f b := by
  show 0 + f (b + 0) = f b
  rw [UInt32.zero_add, Nat.add_zero]

theorem T_lo (f : Nat → UInt32) {k b i : Nat} (hi : i < 2 ^ k) :
    T f (k + 1) b i = T f k b i + T f k (b + 2 ^ k) i := by
  have := _root_.Walsh.splitRow k i false hi (fun j => f (b + j))
  simpa only [T, idx, Bool.false_eq_true, ite_false, Bool.false_and, signed, Nat.add_assoc] using this

theorem T_hi (f : Nat → UInt32) {k b i : Nat} (hi : i < 2 ^ k) (hk : k < 64) :
    T f (k + 1) b (2 ^ k + i) = T f k b i - T f k (b + 2 ^ k) i := by
  have := _root_.Walsh.splitRow k i true hi (fun j => f (b + j))
  simpa only [T, idx, ite_true, Bool.true_and, signed, hk, decide_true, Nat.add_assoc,
    ← UInt32.sub_eq_add_neg] using this

/-- `A` holds the transforms of all blocks of `2 ^ k` inputs. -/
def Lev (f : Nat → UInt32) (N k : Nat) (A : Nat → UInt32) : Prop :=
  ∀ q i, q * 2 ^ k + 2 ^ k ≤ N → i < 2 ^ k → A (q * 2 ^ k + i) = T f k (q * 2 ^ k) i

/-- New words of a radix-2 group. -/
def G2 (A : Nat → UInt32) (h q i : Nat) : Nat → UInt32
  | 0 => A (pos 2 h q i 0) + A (pos 2 h q i 1)
  | _ => A (pos 2 h q i 0) - A (pos 2 h q i 1)

/-- New words of a radix-4 group. -/
def G4 (A : Nat → UInt32) (h q i : Nat) : Nat → UInt32
  | 0 => (A (pos 4 h q i 0) + A (pos 4 h q i 1)) + (A (pos 4 h q i 2) + A (pos 4 h q i 3))
  | 1 => (A (pos 4 h q i 0) - A (pos 4 h q i 1)) + (A (pos 4 h q i 2) - A (pos 4 h q i 3))
  | 2 => (A (pos 4 h q i 0) + A (pos 4 h q i 1)) - (A (pos 4 h q i 2) + A (pos 4 h q i 3))
  | _ => (A (pos 4 h q i 0) - A (pos 4 h q i 1)) - (A (pos 4 h q i 2) - A (pos 4 h q i 3))

theorem Lev.at {f : Nat → UInt32} {N k : Nat} {A : Nat → UInt32} (L : Lev f N k A)
    {R q i c : Nat} (hN : q * (R * 2 ^ k) + R * 2 ^ k ≤ N) (hi : i < 2 ^ k) (hc : c < R) :
    A (pos R (2 ^ k) q i c) = T f k (q * (R * 2 ^ k) + c * 2 ^ k) i := by
  have e : q * (R * 2 ^ k) + c * 2 ^ k = (q * R + c) * 2 ^ k := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hw := word_le (sz := 2 ^ k) hc
  have := L (q * R + c) i (by rw [← e]; omega) hi
  rw [← e] at this
  rwa [pos, ← Nat.add_assoc]

theorem Lev.two {f : Nat → UInt32} {N Q k : Nat} {A A' : Nat → UInt32} (L : Lev f N k A)
    (hN : N = Q * (2 * 2 ^ k)) (hk : k < 64) (hA : ∀ q i c, q < Q → i < 2 ^ k → c < 2 →
      A' (pos 2 (2 ^ k) q i c) = G2 A (2 ^ k) q i c) : Lev f N (k + 1) A' := by
  intro q i hq hi
  rw [Nat.pow_succ'] at hq hi ⊢
  have hp := Nat.two_pow_pos k
  have hq' : q < Q := Nat.lt_of_mul_lt_mul_right (a := 2 * 2 ^ k) (by omega)
  have at_ := fun i c hi hc => L.at (R := 2) (q := q) (i := i) (c := c) hq hi hc
  by_cases h : i < 2 ^ k
  · have := hA q i 0 hq' h (by omega)
    rw [show q * (2 * 2 ^ k) + i = pos 2 (2 ^ k) q i 0 by unfold pos; omega, this, G2,
      at_ i 0 h (by omega), at_ i 1 h (by omega), T_lo f h]
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ k + j := ⟨i - 2 ^ k, by omega⟩
    have hj : j < 2 ^ k := by omega
    have := hA q j 1 hq' hj (by omega)
    rw [show q * (2 * 2 ^ k) + (2 ^ k + j) = pos 2 (2 ^ k) q j 1 by unfold pos; omega, this, G2,
      at_ j 0 hj (by omega), at_ j 1 hj (by omega), T_hi f hj hk]
    · simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
    · exact fun h => absurd h (by decide)

theorem Lev.four {f : Nat → UInt32} {N Q k : Nat} {A A' : Nat → UInt32} (L : Lev f N k A)
    (hN : N = Q * (4 * 2 ^ k)) (hk : k + 1 < 64) (hA : ∀ q i c, q < Q → i < 2 ^ k → c < 4 →
      A' (pos 4 (2 ^ k) q i c) = G4 A (2 ^ k) q i c) : Lev f N (k + 2) A' := by
  intro q i hq hi
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
  rw [e4] at hq hi ⊢
  have hp := Nat.two_pow_pos k
  have hq' : q < Q := Nat.lt_of_mul_lt_mul_right (a := 4 * 2 ^ k) (by omega)
  have at_ := fun i c hi hc => L.at (R := 4) (q := q) (i := i) (c := c) hq hi hc
  have lo := fun j (hj : j < 2 * 2 ^ k) =>
    T_lo f (b := q * (4 * 2 ^ k)) (show j < 2 ^ (k + 1) by omega)
  have hh := fun j (hj : j < 2 * 2 ^ k) =>
    T_hi f (b := q * (4 * 2 ^ k)) (show j < 2 ^ (k + 1) by omega) hk
  rw [e2] at lo hh
  obtain ⟨c, j, hj, hc, rfl⟩ : ∃ c j, j < 2 ^ k ∧ c < 4 ∧ i = c * 2 ^ k + j :=
    ⟨i / 2 ^ k, i % 2 ^ k, Nat.mod_lt _ hp, (Nat.div_lt_iff_lt_mul hp).2 hi, (Nat.div_add_mod' _ _).symm⟩
  have b3 : q * (4 * 2 ^ k) + 2 * 2 ^ k + 2 ^ k = q * (4 * 2 ^ k) + 3 * 2 ^ k := by omega
  have h := hA q j c hq' hj hc
  rw [show q * (4 * 2 ^ k) + (c * 2 ^ k + j) = pos 4 (2 ^ k) q j c from rfl, h]
  have a0 := at_ j 0 hj (by omega)
  have a1 := at_ j 1 hj (by omega)
  have a2 := at_ j 2 hj (by omega)
  have a3 := at_ j 3 hj (by omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at a0 a1
  have kk : k < 64 := by omega
  match c, hc with
  | 0, _ =>
    rw [G4, a0, a1, a2, a3, Nat.zero_mul, Nat.zero_add, lo j (by omega), T_lo f hj, T_lo f hj, b3]
  | 1, _ =>
    rw [G4, a0, a1, a2, a3, Nat.one_mul, lo _ (by omega), T_hi f hj kk, T_hi f hj kk, b3]
  | 2, _ =>
    rw [G4, a0, a1, a2, a3, hh j (by omega), T_lo f hj, T_lo f hj, b3]
  | 3, _ =>
    rw [G4, a0, a1, a2, a3, show 3 * 2 ^ k + j = 2 * 2 ^ k + (2 ^ k + j) by omega,
      hh _ (by omega), T_hi f hj kk, T_hi f hj kk, b3] <;>
    exact fun h => absurd h (by decide)

/-! ## States -/

/-- What holds from the start of the passes to the end. -/
structure Ctx (N : Nat) (s : St) : Prop where
  ok : s.ok = true
  n : (s.vars.get (.i64, 1)).toNat = N
  size0 : (s.bufs.get 0).size = N * 8
  size1 : (s.bufs.get 1).size = N * 4

/-- Word `i` of the private buffer. -/
def W (s : St) (i : Nat) : UInt32 := ⟨rd .i32 (s.bufs.get 1) i⟩

theorem Ctx.exec {N : Nat} {s : St} (C : Ctx N s) {inp : Nat → ByteArray} {c : Stmt}
    (h : (c.exec inp s).ok = true) (hv : (Ty.i64, 1) ∉ c.assigned) : Ctx N (c.exec inp s) :=
  ⟨h, (congrArg _ (exec_vars inp c hv s)).trans C.n, (exec_size ..).trans C.size0,
    (exec_size ..).trans C.size1⟩

theorem Ctx.around {N : Nat} {s t : St} (C : Ctx N s) {c : Stmt} {x : Nat} (h : t.ok = true)
    (A : Around c x s t) (hx : 1 ≠ x) (hv : (Ty.i64, 1) ∉ c.assigned) : Ctx N t :=
  ⟨h, (congrArg _ (A.vars _ (by simp [hx]) hv)).trans C.n, (A.size 0).trans C.size0,
    (A.size 1).trans C.size1⟩

theorem exec_block_cons (inp : Nat → ByteArray) (c : Stmt) (l : List Stmt) (s : St) :
    (block (c :: l)).exec inp s = (block l).exec inp (c.exec inp s) := by
  cases l <;> rfl

theorem exec_cons {inp : Nat → ByteArray} {c : Stmt} {l : List Stmt} {s t u : St}
    (h : c.exec inp s = t) (h' : (block l).exec inp t = u) : (block (c :: l)).exec inp s = u := by
  rw [exec_block_cons, h, h']

theorem exec_ld {inp : Nat → ByteArray} {s : St} {N x p : Nat} {a : Exp .i64} (hN : N < 2 ^ 32)
    (hs : (s.bufs.get 1).size = N * 4) (ha : EvN s.vars a p) (hp : p < N) :
    (ld x a).exec inp s = s.setVar (.i32, x) (rd .i32 (s.bufs.get 1) p) :=
  exec_load (w := .i32) (i := p) (ha.shl (by omega) (by omega))
    (by show p * 4 + 4 ≤ (s.bufs.get 1).size; omega)

theorem exec_st {inp : Nat → ByteArray} {s : St} {N p : Nat} {a : Exp .i64} {e : Exp .i32}
    (hN : N < 2 ^ 32) (hs : (s.bufs.get 1).size = N * 4) (ha : EvN s.vars a p) (hp : p < N) :
    (st a e).exec inp s = s.put .i32 1 p (e.eval s.vars) :=
  exec_store (w := .i32) (i := p) (ha.shl (by omega) (by omega))
    (by show p * 4 + 4 ≤ (s.bufs.get 1).size; omega)

/-- The value does not depend on the 32-bit variables. -/
def Ev64 (s : St) (a : Exp .i64) (p : Nat) : Prop :=
  ∀ env : Env, (∀ i, env.get (.i64, i) = s.vars.get (.i64, i)) → EvN env a p

theorem W_put {s : St} {N p : Nat} (hs : (s.bufs.get 1).size = N * 4) (hp : p < N)
    (v : BitVec IntWidth.i32.bits) (r : Nat) :
    W (s.put .i32 1 p v) r = if r = p then ⟨v⟩ else W s r := by
  have := put_rd (w := .i32) (by decide) v r (show p * 4 + 4 ≤ (s.bufs.get 1).size by omega)
  refine (congrArg UInt32.ofBitVec this).trans ?_
  by_cases e : r = p
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]; rfl

theorem size_put {s : St} {N p : Nat} (hs : (s.bufs.get 1).size = N * 4) (hp : p < N)
    (v : BitVec IntWidth.i32.bits) : ((s.put .i32 1 p v).bufs.get 1).size = N * 4 := by
  rw [put_size (w := .i32) v 1 (by show p * 4 + 4 ≤ _; omega), hs]

theorem but2_exec {inp : Nat → ByteArray} {s : St} {N p0 p1 : Nat} {a b : Exp .i64}
    (hN : N < 2 ^ 32) (hs : (s.bufs.get 1).size = N * 4)
    (ha : Ev64 s a p0) (hb : Ev64 s b p1) (h0 : p0 < N) (h1 : p1 < N) :
    ((but2 a b).exec inp s).ok = s.ok ∧ ∀ r, W ((but2 a b).exec inp s) r =
      if r = p1 then W s p0 - W s p1 else if r = p0 then W s p0 + W s p1 else W s r := by
  let s1 := s.setVar (.i32, 0) (rd .i32 (s.bufs.get 1) p0)
  let s2 := s1.setVar (.i32, 1) (rd .i32 (s.bufs.get 1) p1)
  have v2 : ∀ i, s2.vars.get (.i64, i) = s.vars.get (.i64, i) := fun i =>
    (setVar_ne _ _ (by simp)).trans (setVar_ne _ _ (by simp))
  have x0 : s2.vars.get (.i32, 0) = rd .i32 (s.bufs.get 1) p0 :=
    (setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)
  have x1 : s2.vars.get (.i32, 1) = rd .i32 (s.bufs.get 1) p1 := setVar_same _ _ _
  let s3 := s2.put .i32 1 p0 ((v32 0 + v32 1).eval s2.vars)
  have z3 : (s3.bufs.get 1).size = N * 4 := size_put (s := s2) hs h0 _
  have e : (but2 a b).exec inp s = s3.put .i32 1 p1 ((v32 0 - v32 1).eval s2.vars) := by
    exact exec_cons (exec_ld hN hs (ha _ fun _ => rfl) h0) <|
      exec_cons (exec_ld (s := s1) hN hs (hb _ fun i => setVar_ne _ _ (by simp)) h1) <|
      exec_cons (exec_st (s := s2) hN hs (ha _ v2) h0) <|
      exec_cons (exec_st (s := s3) hN z3 (hb _ v2) h1) rfl
  rw [e]
  refine ⟨rfl, fun r => ?_⟩
  rw [W_put z3 h1, W_put (s := s2) hs h0]
  have e1 : (v32 0 - v32 1).eval s2.vars = rd .i32 (s.bufs.get 1) p0 - rd .i32 (s.bufs.get 1) p1 :=
    show s2.vars.get (.i32, 0) - s2.vars.get (.i32, 1) = _ by rw [x0, x1]
  have e2 : (v32 0 + v32 1).eval s2.vars = rd .i32 (s.bufs.get 1) p0 + rd .i32 (s.bufs.get 1) p1 :=
    show s2.vars.get (.i32, 0) + s2.vars.get (.i32, 1) = _ by rw [x0, x1]
  rw [e1, e2]; rfl

theorem but4_exec {inp : Nat → ByteArray} {s : St} {N p0 p1 p2 p3 : Nat} {a b c d : Exp .i64}
    (hN : N < 2 ^ 32) (hs : (s.bufs.get 1).size = N * 4)
    (ha : Ev64 s a p0) (hb : Ev64 s b p1) (hc : Ev64 s c p2) (hd : Ev64 s d p3)
    (h0 : p0 < N) (h1 : p1 < N) (h2 : p2 < N) (h3 : p3 < N) :
    ((but4 a b c d).exec inp s).ok = s.ok ∧ ∀ r, W ((but4 a b c d).exec inp s) r =
      if r = p3 then (W s p0 - W s p1) - (W s p2 - W s p3) else
      if r = p2 then (W s p0 + W s p1) - (W s p2 + W s p3) else
      if r = p1 then (W s p0 - W s p1) + (W s p2 - W s p3) else
      if r = p0 then (W s p0 + W s p1) + (W s p2 + W s p3) else W s r := by
  let B := s.bufs.get 1
  let s1 := s.setVar (.i32, 0) (rd .i32 B p0)
  let s2 := s1.setVar (.i32, 1) (rd .i32 B p1)
  let s3 := s2.setVar (.i32, 2) (rd .i32 B p2)
  let s4 := s3.setVar (.i32, 3) (rd .i32 B p3)
  let s5 := s4.setVar (.i32, 4) ((v32 0 + v32 1).eval s4.vars)
  let s6 := s5.setVar (.i32, 5) ((v32 0 - v32 1).eval s5.vars)
  let s7 := s6.setVar (.i32, 6) ((v32 2 + v32 3).eval s6.vars)
  let s8 := s7.setVar (.i32, 7) ((v32 2 - v32 3).eval s7.vars)
  have k1 : ∀ i, s1.vars.get (.i64, i) = s.vars.get (.i64, i) := fun i => setVar_ne _ _ (by simp)
  have k2 : ∀ i, s2.vars.get (.i64, i) = s.vars.get (.i64, i) := fun i =>
    (setVar_ne _ _ (by simp)).trans (k1 i)
  have k3 : ∀ i, s3.vars.get (.i64, i) = s.vars.get (.i64, i) := fun i =>
    (setVar_ne _ _ (by simp)).trans (k2 i)
  have k8 : ∀ i, s8.vars.get (.i64, i) = s.vars.get (.i64, i) := fun i =>
    (setVar_ne _ _ (by simp)).trans <| (setVar_ne _ _ (by simp)).trans <|
    (setVar_ne _ _ (by simp)).trans <| (setVar_ne _ _ (by simp)).trans <|
    (setVar_ne _ _ (by simp)).trans (k3 i)
  have x0 : s4.vars.get (.i32, 0) = rd .i32 B p0 :=
    (setVar_ne _ _ (by simp)).trans <| (setVar_ne _ _ (by simp)).trans <|
    (setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)
  have x1 : s4.vars.get (.i32, 1) = rd .i32 B p1 :=
    (setVar_ne _ _ (by simp)).trans <| (setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)
  have x2 : s4.vars.get (.i32, 2) = rd .i32 B p2 :=
    (setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)
  have x3 : s4.vars.get (.i32, 3) = rd .i32 B p3 := setVar_same _ _ _
  have y4 : s8.vars.get (.i32, 4) = rd .i32 B p0 + rd .i32 B p1 :=
    ((setVar_ne _ _ (by simp)).trans <| (setVar_ne _ _ (by simp)).trans <|
    (setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)).trans
      (show s4.vars.get (.i32, 0) + s4.vars.get (.i32, 1) = _ by rw [x0, x1])
  have y5 : s8.vars.get (.i32, 5) = rd .i32 B p0 - rd .i32 B p1 :=
    ((setVar_ne _ _ (by simp)).trans <| (setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)).trans
      (show s5.vars.get (.i32, 0) - s5.vars.get (.i32, 1) = _ by
        rw [setVar_ne s4 _ (by simp), setVar_ne s4 _ (by simp), x0, x1])
  have y6 : s8.vars.get (.i32, 6) = rd .i32 B p2 + rd .i32 B p3 :=
    ((setVar_ne _ _ (by simp)).trans (setVar_same _ _ _)).trans
      (show s6.vars.get (.i32, 2) + s6.vars.get (.i32, 3) = _ by
        rw [setVar_ne s5 _ (by simp), setVar_ne s5 _ (by simp), setVar_ne s4 _ (by simp),
          setVar_ne s4 _ (by simp), x2, x3])
  have y7 : s8.vars.get (.i32, 7) = rd .i32 B p2 - rd .i32 B p3 :=
    (setVar_same _ _ _).trans
      (show s7.vars.get (.i32, 2) - s7.vars.get (.i32, 3) = _ by
        rw [setVar_ne s6 _ (by simp), setVar_ne s6 _ (by simp), setVar_ne s5 _ (by simp),
          setVar_ne s5 _ (by simp), setVar_ne s4 _ (by simp), setVar_ne s4 _ (by simp), x2, x3])
  let t0 := s8.put .i32 1 p0 ((v32 4 + v32 6).eval s8.vars)
  let t1 := t0.put .i32 1 p1 ((v32 5 + v32 7).eval s8.vars)
  let t2 := t1.put .i32 1 p2 ((v32 4 - v32 6).eval s8.vars)
  have z0 : (t0.bufs.get 1).size = N * 4 := size_put (s := s8) hs h0 _
  have z1 : (t1.bufs.get 1).size = N * 4 := size_put z0 h1 _
  have z2 : (t2.bufs.get 1).size = N * 4 := size_put z1 h2 _
  have e : (but4 a b c d).exec inp s = t2.put .i32 1 p3 ((v32 5 - v32 7).eval s8.vars) := by
    exact exec_cons (exec_ld hN hs (ha _ fun _ => rfl) h0) <|
      exec_cons (exec_ld (s := s1) hN hs (hb _ k1) h1) <|
      exec_cons (exec_ld (s := s2) hN hs (hc _ k2) h2) <|
      exec_cons (exec_ld (s := s3) hN hs (hd _ k3) h3) <|
      exec_cons (t := s5) rfl <| exec_cons (t := s6) rfl <|
      exec_cons (t := s7) rfl <| exec_cons (t := s8) rfl <|
      exec_cons (exec_st (s := s8) hN hs (ha _ k8) h0) <|
      exec_cons (exec_st (s := t0) hN z0 (hb _ k8) h1) <|
      exec_cons (exec_st (s := t1) hN z1 (hc _ k8) h2) <|
      exec_cons (exec_st (s := t2) hN z2 (hd _ k8) h3) rfl
  rw [e]
  refine ⟨rfl, fun r => ?_⟩
  rw [W_put z2 h3, W_put z1 h2, W_put z0 h1, W_put (s := s8) hs h0]
  have e0 : (v32 4 + v32 6).eval s8.vars = (rd .i32 B p0 + rd .i32 B p1) + (rd .i32 B p2 + rd .i32 B p3) :=
    show s8.vars.get (.i32, 4) + s8.vars.get (.i32, 6) = _ by rw [y4, y6]
  have e1 : (v32 5 + v32 7).eval s8.vars = (rd .i32 B p0 - rd .i32 B p1) + (rd .i32 B p2 - rd .i32 B p3) :=
    show s8.vars.get (.i32, 5) + s8.vars.get (.i32, 7) = _ by rw [y5, y7]
  have e2 : (v32 4 - v32 6).eval s8.vars = (rd .i32 B p0 + rd .i32 B p1) - (rd .i32 B p2 + rd .i32 B p3) :=
    show s8.vars.get (.i32, 4) - s8.vars.get (.i32, 6) = _ by rw [y4, y6]
  have e3 : (v32 5 - v32 7).eval s8.vars = (rd .i32 B p0 - rd .i32 B p1) - (rd .i32 B p2 - rd .i32 B p3) :=
    show s8.vars.get (.i32, 5) - s8.vars.get (.i32, 7) = _ by rw [y5, y7]
  rw [e0, e1, e2, e3]; rfl

/-! ## Passes -/

/-- Two nested loops over the groups of `R` words at distance `h` do one pass, if the body does
one group. -/
theorem pass_ok {inp : Nat → ByteArray} {bd : Stmt} {stepE : Exp .i64} {s : St} {N Q R h : Nat}
    (G : (Nat → UInt32) → Nat → Nat → Nat → UInt32) (C : Ctx N s) (hN : N < 2 ^ 32) (hR : 0 < R)
    (hh : (s.vars.get (.i64, 11)).toNat = h) (h0 : 0 < h) (hQ : N = Q * (R * h)) (hQ0 : 0 < Q)
    (hst : EvN s.vars stepE (R * h))
    (a1 : (Ty.i64, 1) ∉ bd.assigned) (a11 : (Ty.i64, 11) ∉ bd.assigned)
    (a12 : (Ty.i64, 12) ∉ bd.assigned)
    (hG : ∀ A B q i, (∀ c, c < R → A (pos R h q i c) = B (pos R h q i c)) → G A q i = G B q i)
    (hb : ∀ u q j, Ctx N u → (u.vars.get (.i64, 11)).toNat = h →
      (u.vars.get (.i64, 12)).toNat = q * (R * h) → (u.vars.get (.i64, 13)).toNat = j →
      q < Q → j < h → (bd.exec inp u).ok = true ∧
      (∀ c, c < R → W (bd.exec inp u) (pos R h q j c) = G (W u) q j c) ∧
      ∀ r, (∀ c, c < R → r ≠ pos R h q j c) → W (bd.exec inp u) r = W u r) :
    let r := (Stmt.for_ 12 (c64 0) (v64 1) stepE (.for_ 13 (c64 0) (v64 11) (c64 1) bd)).exec inp s
    r.ok = true ∧ ∀ q i c, q < Q → i < h → c < R → W r (pos R h q i c) = G (W s) q i c := by
  have hd : 0 < R * h := Nat.mul_pos hR h0
  have hle : R * h ≤ N := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hQ0
  have hhR : h ≤ R * h := Nat.le_mul_of_pos_left _ hR
  have key := for_rule (inp := inp) (x := 12) (lo := c64 0) (hi := v64 1) (step := stepE)
    (body := .for_ 13 (c64 0) (v64 11) (c64 1) bd) (s := s)
    (fun q t => Tile R h Q q 0 (W s) (G (W s)) (W t)) (.lit 0 (by omega)) (.var C.n) hst hd
    (by omega) C.ok (fun _ _ _ h => h) (Tile.start fun _ => rfl) ?_
  · refine ⟨key.1, fun q i c hq hi hc => ?_⟩
    have := key.2
    rw [hQ, trip_mul hd] at this
    exact this.done hq hi hc
  · intro q t hq T ht A h12
    have hq : q < Q := by
      rw [Nat.zero_add, hQ] at hq; exact Nat.lt_of_mul_lt_mul_right hq
    rw [Nat.zero_add] at h12
    have Ct : Ctx N t := C.around ht A (by omega) (by simp [Stmt.assigned, a1])
    have h11 : (t.vars.get (.i64, 11)).toNat = h :=
      (congrArg _ (A.vars _ (by simp) (by simp [Stmt.assigned, a11]))).trans hh
    have key := for_rule (inp := inp) (x := 13) (lo := c64 0) (hi := v64 11) (step := c64 1)
      (body := bd) (s := t)
      (fun j u => Tile R h Q q j (W s) (G (W s)) (W u)) (.lit 0 (by omega)) (.var h11)
      (.lit 1 (by omega)) (by omega) (by omega) ht (fun _ _ _ h => h) T ?_
    · refine ⟨key.1, ?_⟩
      have := key.2
      rw [trip_one] at this
      exact this.next
    · intro j u hj T hu B h13
      rw [Nat.zero_add, Nat.mul_one] at hj h13
      obtain ⟨r1, r2, r3⟩ := hb u q j (Ct.around hu B (by omega) a1)
        ((congrArg _ (B.vars _ (by simp) a11)).trans h11)
        ((congrArg _ (B.vars _ (by simp) a12)).trans h12) h13 hq hj
      refine ⟨r1, T.step hj (fun c hc => ?_) r3⟩
      rw [r2 c hc, hG (W u) (W s) q j fun c hc => T.todo hq hj hc]

theorem G2_congr {h : Nat} (A B : Nat → UInt32) (q i : Nat)
    (e : ∀ c, c < 2 → A (pos 2 h q i c) = B (pos 2 h q i c)) : G2 A h q i = G2 B h q i := by
  funext c
  unfold G2
  rw [e 0 (by omega), e 1 (by omega)]

theorem G4_congr {h : Nat} (A B : Nat → UInt32) (q i : Nat)
    (e : ∀ c, c < 4 → A (pos 4 h q i c) = B (pos 4 h q i c)) : G4 A h q i = G4 B h q i := by
  funext c
  unfold G4
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

theorem pass2_ok {inp : Nat → ByteArray} {s : St} {N Q h : Nat} (C : Ctx N s) (hN : N < 2 ^ 32)
    (hh : (s.vars.get (.i64, 11)).toNat = h) (h0 : 0 < h) (hQ : N = Q * (2 * h)) (hQ0 : 0 < Q) :
    (pass2.exec inp s).ok = true ∧ ∀ q i c, q < Q → i < h → c < 2 →
      W (pass2.exec inp s) (pos 2 h q i c) = G2 (W s) h q i c := by
  have hle : 2 * h ≤ N := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hQ0
  refine pass_ok (fun A => G2 A h) C hN (by omega) hh h0 hQ hQ0
    (((EvN.var hh).shl (by omega) (by omega)).to (by omega))
    (by decide) (by decide) (by decide) G2_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have b := fun c hc => hQ ▸ pos_lt (R := 2) (c := c) hq hj hc
  have b0 := b 0 (by omega)
  have b1 := b 1 (by omega)
  obtain ⟨r1, r2⟩ := but2_exec (inp := inp) (p0 := pos 2 h q j 0) (p1 := pos 2 h q j 1)
    (a := v64 12 + v64 13) (b := v64 12 + v64 11 + v64 13) hN Cu.size1
    (fun env he => by
      have e12 : EvN env (v64 12) _ := .var ((congrArg _ (he 12)).trans h12)
      have e13 : EvN env (v64 13) _ := .var ((congrArg _ (he 13)).trans h13)
      unfold pos at b0 ⊢
      exact (e12.add e13 (by omega)).to (by omega))
    (fun env he => by
      have e11 : EvN env (v64 11) _ := .var ((congrArg _ (he 11)).trans h11)
      have e12 : EvN env (v64 12) _ := .var ((congrArg _ (he 12)).trans h12)
      have e13 : EvN env (v64 13) _ := .var ((congrArg _ (he 13)).trans h13)
      unfold pos at b1 ⊢
      exact ((e12.add e11 (by omega)).add e13 (by omega)).to (by omega))
    b0 b1
  refine ⟨r1.trans Cu.ok, fun c hc => ?_, fun r hr => ?_⟩
  · rw [r2]
    match c, hc with
    | 0, _ => rw [ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 1, _ => rw [ite_eq_left rfl]; rfl
  · rw [r2, ite_eq_right (hr 1 (by omega)), ite_eq_right (hr 0 (by omega))]

/-- One radix-4 group, for any four index expressions with the right values. -/
theorem group4 {inp : Nat → ByteArray} {u : St} {N Q h q j : Nat} {a b c d : Exp .i64}
    (Cu : Ctx N u) (hN : N < 2 ^ 32) (hQ : N = Q * (4 * h)) (hq : q < Q) (hj : j < h)
    (ha : Ev64 u a (pos 4 h q j 0)) (hb : Ev64 u b (pos 4 h q j 1))
    (hc : Ev64 u c (pos 4 h q j 2)) (hd : Ev64 u d (pos 4 h q j 3)) :
    ((but4 a b c d).exec inp u).ok = true ∧
      (∀ k, k < 4 → W ((but4 a b c d).exec inp u) (pos 4 h q j k) = G4 (W u) h q j k) ∧
      ∀ r, (∀ k, k < 4 → r ≠ pos 4 h q j k) → W ((but4 a b c d).exec inp u) r = W u r := by
  have B := fun k hk => hQ ▸ pos_lt (R := 4) (c := k) hq hj hk
  obtain ⟨r1, r2⟩ := but4_exec (inp := inp) hN Cu.size1 ha hb hc hd
    (B 0 (by omega)) (B 1 (by omega)) (B 2 (by omega)) (B 3 (by omega))
  refine ⟨r1.trans Cu.ok, fun k hk => ?_, fun r hr => ?_⟩
  · rw [r2]
    match k, hk with
    | 0, _ =>
      rw [ite_eq_right (by unfold pos; omega), ite_eq_right (by unfold pos; omega),
        ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 1, _ =>
      rw [ite_eq_right (by unfold pos; omega), ite_eq_right (by unfold pos; omega),
        ite_eq_left rfl]; rfl
    | 2, _ => rw [ite_eq_right (by unfold pos; omega), ite_eq_left rfl]; rfl
    | 3, _ => rw [ite_eq_left rfl]; rfl
  · rw [r2, ite_eq_right (hr 3 (by omega)), ite_eq_right (hr 2 (by omega)),
      ite_eq_right (hr 1 (by omega)), ite_eq_right (hr 0 (by omega))]

theorem pass4_ok {inp : Nat → ByteArray} {s : St} {N Q h : Nat} (C : Ctx N s) (hN : N < 2 ^ 32)
    (hh : (s.vars.get (.i64, 11)).toNat = h) (h0 : 0 < h) (hQ : N = Q * (4 * h)) (hQ0 : 0 < Q) :
    (pass4.exec inp s).ok = true ∧ ∀ q i c, q < Q → i < h → c < 4 →
      W (pass4.exec inp s) (pos 4 h q i c) = G4 (W s) h q i c := by
  have hle : 4 * h ≤ N := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hQ0
  refine pass_ok (fun A => G4 A h) C hN (by omega) hh h0 hQ hQ0
    (((EvN.var hh).shl (by omega) (by omega)).to (by omega))
    (by decide) (by decide) (by decide) G4_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have b3 : pos 4 h q j 3 < N := hQ ▸ pos_lt hq hj (by omega)
  have E : ∀ env : Env, (∀ i, env.get (.i64, i) = u.vars.get (.i64, i)) →
      EvN env (v64 11) h ∧ EvN env (v64 12) (q * (4 * h)) ∧ EvN env (v64 13) j := fun env he =>
    ⟨.var ((congrArg _ (he 11)).trans h11), .var ((congrArg _ (he 12)).trans h12),
      .var ((congrArg _ (he 13)).trans h13)⟩
  unfold pos at b3
  refine group4 Cu hN hQ hq hj (fun env he => ?_) (fun env he => ?_) (fun env he => ?_)
    (fun env he => ?_) <;> obtain ⟨e11, e12, e13⟩ := E env he <;> unfold pos
  · exact (e12.add e13 (by omega)).to (by omega)
  · exact ((e12.add e11 (by omega)).add e13 (by omega)).to (by omega)
  · exact ((e12.add (e11.shl (k := 1) (by omega) (by omega)) (by omega)).add e13 (by omega)).to
      (by omega)
  · exact (((e12.add e11 (by omega)).add (e11.shl (k := 1) (by omega) (by omega)) (by omega)).add
      e13 (by omega)).to (by omega)

theorem pass4one_ok {inp : Nat → ByteArray} {s : St} {N Q : Nat} (C : Ctx N s) (hN : N < 2 ^ 32)
    (hQ : N = Q * (4 * 1)) :
    (pass4one.exec inp s).ok = true ∧ ∀ q i c, q < Q → i < 1 → c < 4 →
      W (pass4one.exec inp s) (pos 4 1 q i c) = G4 (W s) 1 q i c := by
  have key := for_rule (inp := inp) (x := 12) (lo := c64 0) (hi := v64 1) (step := c64 4)
    (body := but4 (v64 12) (v64 12 + c64 1) (v64 12 + c64 2) (v64 12 + c64 3)) (s := s)
    (fun q t => Tile 4 1 Q q 0 (W s) (G4 (W s) 1) (W t)) (.lit 0 (by omega)) (.var C.n)
    (.lit 4 (by omega)) (by omega) (by omega) C.ok (fun _ _ _ h => h) (Tile.start fun _ => rfl) ?_
  · refine ⟨key.1, fun q i c hq hi hc => ?_⟩
    have := key.2
    rw [hQ, trip_mul (d := 4 * 1) (by omega)] at this
    exact this.done hq hi hc
  · intro q u hq T hu A h12
    have hq : q < Q := by omega
    rw [Nat.zero_add] at h12
    have Cu : Ctx N u := C.around hu A (by omega) (by decide)
    have E : ∀ env : Env, (∀ i, env.get (.i64, i) = u.vars.get (.i64, i)) →
        EvN env (v64 12) (q * 4) := fun env he => .var ((congrArg _ (he 12)).trans h12)
    obtain ⟨r1, r2, r3⟩ := group4 (inp := inp) (j := 0) Cu hN hQ hq (by omega)
      (fun env he => (E env he).to (by unfold pos; omega))
      (fun env he => ((E env he).add (.lit 1 (by omega)) (by omega)).to (by unfold pos; omega))
      (fun env he => ((E env he).add (.lit 2 (by omega)) (by omega)).to (by unfold pos; omega))
      (fun env he => ((E env he).add (.lit 3 (by omega)) (by omega)).to (by unfold pos; omega))
    refine ⟨r1, (T.step (by omega) (fun c hc => ?_) r3).next⟩
    rw [r2 c hc, G4_congr (W u) (W s) q 0 fun c hc => T.todo hq (by omega) hc]

/-! ## All passes -/

/-- `h` is `2 ^ k` and the blocks of `2 ^ k` words are transformed. -/
def At (f : Nat → UInt32) (N k : Nat) (s : St) : Prop :=
  (s.vars.get (.i64, 11)).toNat = 2 ^ k ∧ Lev f N k (W s)

theorem split_pow {m k r : Nat} (h : k + r ≤ m) : 2 ^ m = 2 ^ (m - k - r) * (2 ^ r * 2 ^ k) := by
  rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

theorem le_of_pow {m k r : Nat} (h : 2 ^ (k + r) ≤ 2 ^ m) : k + r ≤ m :=
  (Nat.pow_le_pow_iff_right (by omega)).1 h

theorem fits4_eval {s : St} {m k : Nat} (C : Ctx (2 ^ m) s) (hN : 2 ^ m < 2 ^ 32)
    (h11 : (s.vars.get (.i64, 11)).toNat = 2 ^ k) (hk : k ≤ m) :
    truth (fits4.eval s.vars) = decide (k + 2 ≤ m) := by
  have := Nat.pow_le_pow_right (n := 2) (by omega) hk
  have := EvN.ule ((EvN.var h11).shl (k := 2) (by omega) (by omega)) (.var C.n)
  refine this.trans (decide_eq_decide.mpr ?_)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_iff_right (by omega)

theorem round_ok {inp : Nat → ByteArray} {s : St} {f : Nat → UInt32} {m k : Nat}
    (C : Ctx (2 ^ m) s) (hN : 2 ^ m < 2 ^ 32) (H : At f (2 ^ m) k s) (hk : k + 2 ≤ m) :
    let r := (Stmt.seq pass4 (.set .i64 11 (shl (v64 11) 2))).exec inp s
    r.ok = true ∧ At f (2 ^ m) (k + 2) r := by
  have hm : m < 32 := (Nat.pow_lt_pow_iff_right (by omega)).1 hN
  have hQ := split_pow hk
  obtain ⟨r1, r2⟩ := pass4_ok (inp := inp) C hN H.1 (Nat.two_pow_pos k) hQ (Nat.two_pow_pos _)
  have h11 : ((pass4.exec inp s).vars.get (.i64, 11)).toNat = 2 ^ k :=
    (congrArg _ (exec_vars inp pass4 (by decide) s)).trans H.1
  have hp := Nat.pow_le_pow_right (n := 2) (by omega) hk
  rw [Nat.pow_add] at hp
  have h' := (EvN.var h11).shl (k := 2) (by omega) (by omega)
  refine ⟨r1, ?_, H.2.four hQ (by omega) r2⟩
  refine (congrArg BitVec.toNat (setVar_same _ (.i64, 11) _)).trans (h'.trans ?_)
  rw [Nat.pow_add]

theorem transform_ok {inp : Nat → ByteArray} {s : St} {f : Nat → UInt32} {m : Nat} {rest : Stmt}
    (C : Ctx (2 ^ m) s) (hN : 2 ^ m < 2 ^ 32) (hf : ∀ i, i < 2 ^ m → W s i = f i) :
    ∃ r, (block (transform ++ [rest])).exec inp s = rest.exec inp r ∧ Ctx (2 ^ m) r ∧
      ∀ i, i < 2 ^ m → W r i = row (2 ^ m) i f := by
  have hm : m < 32 := (Nat.pow_lt_pow_iff_right (by omega)).1 hN
  -- distance 1
  let s1 := (Stmt.set .i64 11 (c64 1)).exec inp s
  have C1 : Ctx (2 ^ m) s1 := C.exec (c := .set .i64 11 (c64 1)) C.ok (by decide)
  have H1 : At f (2 ^ m) 0 s1 := by
    refine ⟨congrArg BitVec.toNat (setVar_same s (.i64, 11) 1#64), fun q i hq hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [Nat.pow_zero, Nat.mul_one] at hq ⊢
    rw [T_zero]; exact hf q (by omega)
  -- the first radix-4 pass
  let c2 := Stmt.ite fits4 (.seq pass4one (.set .i64 11 (c64 4))) .skip
  let s2 := c2.exec inp s1
  have H2 : s2.ok = true ∧ ∃ k, k ≤ m ∧ At f (2 ^ m) k s2 := by
    have e : s2 = _ := exec_ite (fits4_eval C1 hN H1.1 (Nat.zero_le _))
    rw [e]
    by_cases h : 0 + 2 ≤ m
    · rw [ite_eq_left h]
      have hQ := split_pow h
      obtain ⟨r1, r2⟩ := pass4one_ok (inp := inp) C1 hN hQ
      exact ⟨r1, 2, by omega, congrArg BitVec.toNat (setVar_same _ (.i64, 11) 4#64),
        H1.2.four hQ (by omega) r2⟩
    · rw [ite_eq_right h]; exact ⟨C1.ok, 0, by omega, H1⟩
  have C2 : Ctx (2 ^ m) s2 := C1.exec (c := c2) H2.1 (by decide)
  -- the radix-4 rounds
  let c3 := Stmt.for_ 10 (c64 0) (c64 16) (c64 1)
    (.ite fits4 (.seq pass4 (.set .i64 11 (shl (v64 11) 2))) .skip)
  let s3 := c3.exec inp s2
  have H3 : s3.ok = true ∧ ∃ k, k ≤ m ∧ m < k + 2 ∧ At f (2 ^ m) k s3 := by
    have key := for_rule (inp := inp) (x := 10) (lo := c64 0) (hi := c64 16) (step := c64 1)
      (body := .ite fits4 (.seq pass4 (.set .i64 11 (shl (v64 11) 2))) .skip) (s := s2)
      (fun n t => ∃ k, k ≤ m ∧ (m < k + 2 ∨ 2 * n ≤ k) ∧ At f (2 ^ m) k t)
      (.lit 0 (by omega)) (.lit 16 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) H2.1
      (fun n t a ⟨k, h1, h2, h3, h4⟩ =>
        ⟨k, h1, h2, (congrArg _ (setVar_ne t a (by simp))).trans h3, h4⟩)
      (let ⟨k, h1, h2⟩ := H2.2; ⟨k, h1, Or.inr (by omega), h2⟩) ?_
    · rw [trip_one] at key
      obtain ⟨k1, k, h1, h2, h3⟩ := key
      exact ⟨k1, k, h1, by omega, h3⟩
    · intro n t _ ⟨k, h1, h2, h3⟩ ht A _
      have Ct : Ctx (2 ^ m) t := C2.around ht A (by omega) (by decide)
      rw [exec_ite (fits4_eval Ct hN h3.1 h1)]
      by_cases h : k + 2 ≤ m
      · rw [ite_eq_left h]
        obtain ⟨r1, r2⟩ := round_ok (inp := inp) Ct hN h3 h
        exact ⟨r1, k + 2, h, by omega, r2⟩
      · rw [ite_eq_right h]; exact ⟨ht, k, h1, by omega, h3⟩
  have C3 : Ctx (2 ^ m) s3 := C2.exec (c := c3) H3.1 (by decide)
  -- the last radix-2 pass
  let c4 := Stmt.ite (.cmp .ult (v64 11) (v64 1)) pass2 .skip
  let s4 := c4.exec inp s3
  have H4 : s4.ok = true ∧ Lev f (2 ^ m) m (W s4) := by
    obtain ⟨h3ok, k, h1, h2, h3, h4⟩ := H3
    have e : s4 = _ := exec_ite (p := k + 1 ≤ m) ((EvN.ult (.var h3) (.var C3.n)).trans
      (decide_eq_decide.mpr (Nat.pow_lt_pow_iff_right (by omega))))
    rw [e]
    by_cases h : k + 1 ≤ m
    · rw [ite_eq_left h]
      have hQ := split_pow h
      obtain ⟨r1, r2⟩ := pass2_ok (inp := inp) C3 hN h3 (Nat.two_pow_pos k) hQ (Nat.two_pow_pos _)
      have := h4.two hQ (by omega) r2
      rw [show k + 1 = m by omega] at this
      exact ⟨r1, this⟩
    · rw [ite_eq_right h]
      obtain rfl : k = m := by omega
      exact ⟨h3ok, h4⟩
  have C4 : Ctx (2 ^ m) s4 := C3.exec (c := c4) H4.1 (by decide)
  refine ⟨s4, rfl, C4, fun i hi => ?_⟩
  have := H4.2 0 i (by omega) hi
  simpa only [Nat.zero_mul, Nat.zero_add, T] using this

/-! ## Unpacking and repacking -/

theorem unpack_ok {inp : Nat → ByteArray} {s : St} {a : Array UInt32} {elt : Exp .i32}
    {e : UInt32 → UInt32} (he : ∀ env : Env, elt.eval env = (e ⟨env.get (.i32, 0)⟩).toBitVec)
    (C : Ctx a.size s) (hN : a.size < 2 ^ 32) (hin : inp 0 = slots a) :
    ((unpack elt).exec inp s).ok = true ∧
      ∀ i, i < a.size → W ((unpack elt).exec inp s) i = e (val a i) := by
  have key := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := v64 1) (step := c64 1)
    (body := block [.load .i64 40 (.inp 0) (shl (v64 2) 3),
      .set .i32 0 (.conv false .i32 (lshr (v64 40) 1)), st (v64 2) elt]) (s := s)
    (fun k t => ∀ i, i < k → W t i = e (val a i)) (.lit 0 (by omega)) (.var C.n)
    (.lit 1 (by omega)) (by omega) (by omega) C.ok (fun _ _ _ h => h) (fun i hi => by omega) ?_
  · rw [trip_one] at key; exact key
  · intro k t hk P ht A h2
    rw [Nat.zero_add, Nat.mul_one] at hk h2
    have Ct : Ctx a.size t := C.around ht A (by omega) (by simp [Stmt.assigned, block, st])
    have hz : (inp 0).size = a.size * 8 := by rw [hin, size_slots]
    let t1 := t.setVar (.i64, 40) (rd .i64 (inp 0) k)
    let x := (Exp.conv false .i32 (lshr (v64 40) 1)).eval t1.vars
    let t2 := t1.setVar (.i32, 0) x
    have hx : x = (val a k).toBitVec := by
      show ((t1.vars.get (.i64, 40)) >>> (1#64).toNat).setWidth 32 = _
      have : t1.vars.get (.i64, 40) = box32 (val a k).toBitVec :=
        (setVar_same t (.i64, 40) _).trans (by rw [hin, rd_slots a hk])
      rw [this]; exact unbox_box _
    have h2' : EvN t2.vars (v64 2) k :=
      .var ((congrArg _ ((setVar_ne t1 _ (by simp)).trans (setVar_ne t _ (by simp)))).trans h2)
    have ex : (block [.load .i64 40 (.inp 0) (shl (v64 2) 3),
        .set .i32 0 (.conv false .i32 (lshr (v64 40) 1)), st (v64 2) elt]).exec inp t =
        t2.put .i32 1 k (elt.eval t2.vars) :=
      exec_cons (exec_load (w := .i64) (i := k) ((EvN.var h2).shl (by omega) (by omega))
        (show k * 8 + 8 ≤ (inp 0).size by omega)) <|
      exec_cons (t := t2) rfl <|
      exec_cons (exec_st (s := t2) hN Ct.size1 h2' hk) rfl
    rw [ex]
    refine ⟨ht, fun i hi => ?_⟩
    rw [W_put (s := t2) Ct.size1 hk]
    by_cases ei : i = k
    · rw [ite_eq_left ei, ei, he]
      have : t2.vars.get (.i32, 0) = (val a k).toBitVec := (setVar_same t1 (.i32, 0) _).trans hx
      rw [this]
    · rw [ite_eq_right ei]; exact P i (by omega)

theorem repack_ok {inp : Nat → ByteArray} {s : St} {N : Nat} {bias : Exp .i32} {c : UInt32}
    (hc : ∀ env : Env, bias.eval env = c.toBitVec) (C : Ctx N s) (hN : N < 2 ^ 32) :
    ((repack bias).exec inp s).ok = true ∧ ∀ i, i < N →
      rd .i64 (((repack bias).exec inp s).bufs.get 0) i = box32 (W s i + c).toBitVec := by
  have key := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := v64 1) (step := c64 1)
    (body := block [ld 0 (v64 2),
      .store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 0 + bias)) 1 + c64 1)]) (s := s)
    (fun k t => ∀ i, i < k → rd .i64 (t.bufs.get 0) i = box32 (W s i + c).toBitVec)
    (.lit 0 (by omega)) (.var C.n)
    (.lit 1 (by omega)) (by omega) (by omega) C.ok (fun _ _ _ h => h) (fun i hi => by omega) ?_
  · rw [trip_one] at key; exact key
  · intro k t hk P ht A h2
    rw [Nat.zero_add, Nat.mul_one] at hk h2
    have Ct : Ctx N t := C.around ht A (by omega) (by simp [Stmt.assigned, block, ld])
    have hb : t.bufs.get 1 = s.bufs.get 1 := A.bufs 1 (by simp [Stmt.writes, block, ld])
    let t1 := t.setVar (.i32, 0) (rd .i32 (t.bufs.get 1) k)
    let y := (shl (.conv false .i64 (v32 0 + bias)) 1 + c64 1).eval t1.vars
    have hy : y = box32 (W s k + c).toBitVec := by
      have h0 : t1.vars.get (.i32, 0) = (W s k).toBitVec :=
        (setVar_same t (.i32, 0) _).trans (by rw [hb]; rfl)
      show ((t1.vars.get (.i32, 0) + bias.eval t1.vars).setWidth 64 <<< (1#64).toNat) + 1#64 = _
      rw [h0, hc]; exact box32_eq _
    have h2' : EvN t1.vars (v64 2) k := .var ((congrArg _ (setVar_ne t _ (by simp))).trans h2)
    have hs0 : k * 8 + 8 ≤ (t.bufs.get 0).size := by rw [Ct.size0]; omega
    have ex : (block [ld 0 (v64 2),
        .store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 0 + bias)) 1 + c64 1)]).exec inp t =
        t1.put .i64 0 k y :=
      exec_cons (exec_ld hN Ct.size1 (.var h2) hk) <|
      exec_cons (exec_store (s := t1) (w := .i64) (i := k) (h2'.shl (by omega) (by omega)) hs0) rfl
    rw [ex]
    refine ⟨ht, fun i hi => ?_⟩
    rw [put_rd (s := t1) (w := .i64) (by decide) y i hs0]
    by_cases ei : i = k
    · rw [ite_eq_left ei, ei, hy]
    · rw [ite_eq_right ei]; exact P i (by omega)

/-! ## The program -/

section general

variable {elt bias : Exp .i32} {e : UInt32 → UInt32} {c : UInt32}

/-- The state in which the body starts: both buffers exist and `n` is set. -/
theorem open_ok {inp : Nat → ByteArray} {s : St} {N : Nat} (hN : N < 2 ^ 32)
    (v0 : EvN s.vars (v64 0) (N * 8)) (b0 : (s.bufs.get 0).size = N * 8) (ok : s.ok = true) :
    Ctx N ((Stmt.set .i64 1 (lshr (v64 0) 3)).exec inp (s.push 1 (N * 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (s.ok && decide (N * 4 < 2 ^ 63)) = true
    rw [ok, Bool.true_and, decide_eq_true_eq]; omega
  · refine (congrArg BitVec.toNat (setVar_same (s.push 1 (N * 4)) (.i64, 1) _)).trans ?_
    exact (EvN.lshr (env := (s.push 1 (N * 4)).vars) (k := 3) v0 (by omega)).trans (by omega)
  · exact (congrArg ByteArray.size (Bufs.get_put_ne s.bufs (zeros (N * 4)) (by decide))).trans b0
  · exact (congrArg ByteArray.size (Bufs.get_put_same s.bufs 1 (zeros (N * 4)))).trans
      (size_zeros _)

/-- The body, from any state that has the output buffer. -/
theorem body_ok {inp : Nat → ByteArray} {s : St} {a : Array UInt32} {m : Nat}
    (he : ∀ env : Env, elt.eval env = (e ⟨env.get (.i32, 0)⟩).toBitVec)
    (hc : ∀ env : Env, bias.eval env = c.toBitVec) (hm : a.size = 2 ^ m) (hN : a.size < 2 ^ 32)
    (hin : inp 0 = slots a) (v0 : EvN s.vars (v64 0) (a.size * 8))
    (b0 : (s.bufs.get 0).size = a.size * 8) (ok : s.ok = true) :
    let r := (block (.set .i64 1 (lshr (v64 0) 3) :: unpack elt ::
      (transform ++ [repack bias]))).exec inp (s.push 1 (a.size * 4))
    r.ok = true ∧ r.bufs.get 0 = slots (naiveG e c a) := by
  have C2 := open_ok (inp := inp) hN v0 b0 ok
  obtain ⟨u1, u2⟩ := unpack_ok (inp := inp) he C2 hN hin
  have C3 := C2.exec (c := unpack elt) u1 (by simp [Stmt.assigned, unpack, block, st])
  obtain ⟨s4, h4, C4, w4⟩ := transform_ok (inp := inp) (rest := repack bias)
    (f := fun j => e (val a j)) (m := m) (hm ▸ C3) (hm ▸ hN) (fun i hi => u2 i (hm ▸ hi))
  rw [← hm] at C4 w4
  obtain ⟨r1, r2⟩ := repack_ok (inp := inp) hc C4 hN
  have hbody : (block (.set .i64 1 (lshr (v64 0) 3) :: unpack elt ::
      (transform ++ [repack bias]))).exec inp (s.push 1 (a.size * 4)) =
      (repack bias).exec inp s4 := exec_cons rfl <| exec_cons rfl h4
  intro r
  have hr : r = (repack bias).exec inp s4 := hbody
  rw [hr]
  refine ⟨r1, ?_⟩
  have hsz : (naiveG e c a).size = a.size := by
    rw [naiveG_build, _root_.Walsh.build_size]
  rw [slots, hsz]
  refine eq_packW (w := .i64) (by decide) ((exec_size ..).trans C4.size0) fun i hi => ?_
  rw [r2 i hi, w4 i hi, naiveG_build, _root_.Walsh.build_val _ _ _ hi]

/-- A scoped scratch buffer 1 of `n` bytes. -/
theorem alloc_exec {inp : Nat → ByteArray} {s : St} {z : Exp .i64} {b : Stmt} {n : Nat}
    (hz : (z.eval s.vars).toNat = n) (ha : b.allocs = false) :
    let r := b.exec inp (s.push 1 n)
    ((Stmt.alloc 1 z b).exec inp s).ok = r.ok ∧
      ((Stmt.alloc 1 z b).exec inp s).bufs.get 0 = r.bufs.get 0 ∧
      ((Stmt.alloc 1 z b).exec inp s).used = s.used + (n + 32) := by
  subst hz
  refine ⟨rfl, ?_, ?_⟩
  · exact Bufs.get_put_ne (b.exec inp (s.push 1 _)).bufs (s.bufs.get 1) (by decide)
  · exact exec_used inp b ha (s.push 1 _)

private theorem runPlaced (caller : Bool) (he : ∀ env : Env, elt.eval env = (e ⟨env.get (.i32, 0)⟩).toBitVec)
    (hc : ∀ env : Env, bias.eval env = c.toBitVec) (a : Array UInt32)
    (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32) :
    let k := if caller then callerK elt bias else walshK elt bias
    (k.run [.bytes (slots a)]).ok = true ∧
      (k.run [.bytes (slots a)]).bufs.get 0 = slots (naiveG e c a) ∧
      (k.run [.bytes (slots a)]).used = if caller then 4 * a.size + 32 else 12 * a.size + 64 := by
  intro k
  obtain ⟨m, hm⟩ := hp
  obtain ⟨s, hs, v0, b0, ok, hu⟩ : ∃ s, k.start [.bytes (slots a)] = s ∧
      EvN s.vars (v64 0) (a.size * 8) ∧ (s.bufs.get 0).size = a.size * 8 ∧ s.ok = true ∧
      s.used = (if caller then 0 else a.size * 8 + 32) := by
    have v0 : (BitVec.ofNat 64 (slots a).size).toNat = a.size * 8 := by
      rw [BitVec.toNat_ofNat, size_slots]; exact Nat.mod_eq_of_lt (by omega)
    unfold k
    cases caller <;> refine ⟨_, rfl, v0, ?_, ?_, ?_⟩
    · exact (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans ((size_zeros _).trans v0)
    · show (true && decide ((BitVec.ofNat 64 (slots a).size).toNat < 2 ^ 63)) = true
      rw [v0, Bool.true_and, decide_eq_true_eq]; omega
    · show 0 + ((BitVec.ofNat 64 (slots a).size).toNat + 32) = a.size * 8 + 32
      rw [v0]; omega
    · exact (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans ((size_zeros _).trans v0)
    · show (true && decide ((BitVec.ofNat 64 (slots a).size).toNat < 2 ^ 63)) = true
      rw [v0, Bool.true_and, decide_eq_true_eq]; omega
    · rfl
  have hz : ((lshr (v64 0) 1).eval s.vars).toNat = a.size * 4 :=
    (v0.lshr (k := 1) (by omega)).trans (by omega)
  have hrun : k.run [.bytes (slots a)] =
      (Stmt.alloc 1 (lshr (v64 0) 1) (block (.set .i64 1 (lshr (v64 0) 3) :: unpack elt ::
        (transform ++ [repack bias])))).exec (inputBuf [.bytes (slots a)]) s := by
    rw [← hs]; unfold k; cases caller <;> rfl
  obtain ⟨a1, a2, a3⟩ := alloc_exec (inp := inputBuf [.bytes (slots a)]) (b := block
    (.set .i64 1 (lshr (v64 0) 3) :: unpack elt :: (transform ++ [repack bias]))) hz rfl
  obtain ⟨b1, b2⟩ := body_ok (inp := inputBuf [.bytes (slots a)]) he hc hm hN rfl v0 b0 ok
  rw [hrun]
  exact ⟨a1.trans b1, a2.trans b2, a3.trans (by rw [hu]; split <;> omega)⟩

theorem walshK_run (he : ∀ env : Env, elt.eval env = (e ⟨env.get (.i32, 0)⟩).toBitVec)
    (hc : ∀ env : Env, bias.eval env = c.toBitVec) (a : Array UInt32)
    (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32) :
    ((walshK elt bias).run [.bytes (slots a)]).ok = true ∧
      ((walshK elt bias).run [.bytes (slots a)]).bufs.get 0 = slots (naiveG e c a) ∧
      ((walshK elt bias).run [.bytes (slots a)]).used = 12 * a.size + 64 :=
  runPlaced false he hc a hp hN

theorem callerK_correct (he : ∀ env : Env, elt.eval env = (e ⟨env.get (.i32, 0)⟩).toBitVec)
    (hc : ∀ env : Env, bias.eval env = c.toBitVec) (a : Array UInt32)
    (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32) :
    (callerK elt bias).inBounds [.bytes (slots a)] = true ∧
      (callerK elt bias).denote [.bytes (slots a)] = .buf (slots (naiveG e c a)) ∧
      (callerK elt bias).used [.bytes (slots a)] = 4 * a.size + 32 :=
  have h := runPlaced true he hc a hp hN
  ⟨h.1, congrArg Res.buf h.2.1, h.2.2⟩

/-- **Task 2, for every element map and start value.** -/
theorem walshK_correct (he : ∀ env : Env, elt.eval env = (e ⟨env.get (.i32, 0)⟩).toBitVec)
    (hc : ∀ env : Env, bias.eval env = c.toBitVec) (a : Array UInt32)
    (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32) :
    (walshK elt bias).inBounds [.bytes (slots a)] = true ∧
      (walshK elt bias).denote [.bytes (slots a)] = .buf (slots (naiveG e c a)) :=
  have h := walshK_run he hc a hp hN
  ⟨h.1, congrArg Res.buf h.2.1⟩

theorem walshK_check : (walshK elt bias).check = true := by
  show (true && !reserved.contains "k1_walsh_hadamard") = true
  decide

end general

/-- **Task 2 for the benchmark**, whose program is `Walsh.walshHadamard`, unchanged. -/
theorem walsh_denote (a : Array UInt32) (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32) :
    walsh.inBounds [.bytes (slots a)] = true ∧
      walsh.denote [.bytes (slots a)] = .buf (slots (_root_.Walsh.walshHadamard a)) :=
  walshK_correct (e := fun x => x) (c := 0) (fun _ => rfl) (fun _ => rfl) a hp hN

/-! ## The machine-level loop -/

/-- **Task 3.** In every module `M` that contains `lower walsh`, from every well-formed state `st`
where the payload of `a` lies at `p`, for every allocator with room: the call returns, for all large
fuels, a pointer to a new block that holds the payload of the naive answer. No block that was live
before has changed, and the scratch buffer is freed. -/
theorem walsh_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M walsh) (st : ExecState)
    (hm : WF st.mem) (a : Array UInt32) (hp : ∃ m, a.size = 2 ^ m) (hN : a.size < 2 ^ 32)
    (p : BitVec 64) (hb : Borrowed st.mem p (slots a)) (hr : A.Room (12 * a.size + 64) st.mem) :
    ∃ F k m',
      (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = k :: st.mem.allocs ∧ Sane k ∧
        (∀ k' ∈ st.mem.allocs, Apart k k') ∧ A.Heap k ∧
        (slots (_root_.Walsh.walshHadamard a)).size ≤ k.size ∧
        Holds m' k.base (slots (_root_.Walsh.walshHadamard a))) ∧
      ∀ f, F ≤ f → ∀ dst,
        runCallWith M f st (some dst) .ccc ptrTy "k1_walsh_hadamard"
            [.ptr p, .bits .i64 (BitVec.ofNat 64 (slots a).size)] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr (BitVec.ofNat 64 k.base))) := by
  have h := walsh_denote a hp hN
  have hu : walsh.used [.bytes (slots a)] = 12 * a.size + 64 :=
    (walshK_run (e := fun x => x) (c := 0) (fun _ => rfl) (fun _ => rfl) a hp hN).2.2
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A walsh M walshK_check hM st hm
    (.bytes (slots a) p hb .nil) h.1 (hu ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, k, rfl, k1, k2, k3, k4, k5⟩ := h1
  exact ⟨F, k, m', ⟨k0, k1, k2, k3, k4, k5⟩, run⟩

/-! ## The premises hold on a concrete input -/

def four : Array UInt32 := #[1, 2, 3, 4294967295]

/-- A read-only block at 4096 with the payload of `four`. -/
def fourMem : ByteMem :=
  { cells := (List.range 32).map fun i => (4096 + i, .init (getB (slots four) i).toBitVec)
    allocs := [⟨4096, 32, 8, false⟩]
    nextAlloc := 4128 }

theorem fourMem_wf : WF fourMem :=
  ⟨fun k h => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by decide, by decide, by decide⟩, List.pairwise_singleton _ _⟩

theorem fourMem_borrowed : Borrowed fourMem 4096 (slots four) :=
  ⟨by decide +kernel, fun _ => ⟨_, List.mem_singleton.mpr rfl, by decide, by decide +kernel⟩,
    show ∀ i, i < 32 → fourMem.readByte (4096 + i) = .init (getB (slots four) i).toBitVec by
      decide +kernel⟩

/-- Every premise of `walsh_machine` is discharged; the answer is `#[5, 3, 1, 4294967291]`. -/
theorem walsh_machine_four : ∃ (F : Nat) (k : AllocBlock) (m' : ByteMem),
    Holds m' k.base (slots #[5, 3, 1, 4294967291]) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule walsh) f { mem := fourMem } (some dst) .ccc ptrTy
          "k1_walsh_hadamard" [.ptr 4096, .bits .i64 32] bump.oracle =
        .inr (bindReg { mem := m' } dst (.ptr (BitVec.ofNat 64 k.base))) := by
  have hv : _root_.Walsh.walshHadamard four = #[5, 3, 1, 4294967291] := by decide +kernel
  obtain ⟨F, k, m', h, run⟩ := walsh_machine bump (lowerModule walsh)
    (lowerModule_hosts walshK_check) { mem := fourMem } fourMem_wf four ⟨2, rfl⟩ (by decide) 4096
    fourMem_borrowed
    ⟨fun k h => by obtain rfl := List.mem_singleton.mp h; decide, by decide⟩
  exact ⟨F, k, m', hv ▸ h.2.2.2.2.2.2, run⟩

#print axioms slots_inj
#print axioms walshK_correct
#print axioms walsh_denote
#print axioms walsh_machine
#print axioms walsh_machine_four

end LeanNative.Loop.Walsh
