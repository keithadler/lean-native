import LeanNative.Roadmap.Loop.Lang

/-!
# Structured machine code, for any CPU

Words have 64 bits and vectors 128. `Code R` is generic in the names `R` of the registers: first
virtual, then physical ones. A condition is a comparison, so no flags are visible.
`Runs` is inductive: a run is finite.
-/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

variable {R : Type}

/-- An operand: a register or a constant. -/
inductive Opd (R : Type) where
  | reg (r : R)
  | imm (v : BitVec 64)
  deriving Repr, DecidableEq

structure Cond (R : Type) where
  op : CmpOp
  a : Opd R
  b : Opd R
  deriving Repr, DecidableEq

/-- What a word register is set to. -/
inductive Rhs (R : Type) where
  | opd (a : Opd R)
  | bin (op : BinOp) (a b : Opd R)
  /-- The low `w` bits of `a`, extended. -/
  | ext (signed : Bool) (w : IntWidth) (a : Opd R)
  /-- 1 if `c` holds, else 0. -/
  | cset (c : Cond R)
  | csel (c : Cond R) (t e : Opd R)
  | pop (a : Opd R)
  /-- The little-endian word of width `w` at `b + o`. -/
  | load (w : IntWidth) (b : R) (o : Opd R)
  /-- Lane `i` of the vector `a`, for lanes of `k` bits. -/
  | lane (k i : Nat) (a : R)
  deriving Repr, DecidableEq

/-- What a vector register is set to. Lanes have `k` bits. -/
inductive VRhs (R : Type) where
  | mov (a : R)
  | splat (k : Nat) (a : Opd R)
  | bin (k : Nat) (op : VBin) (a b : R)
  /-- All ones in each lane where the comparison holds, else 0. -/
  | cmp (k : Nat) (op : CmpOp) (a b : R)
  /-- The bits of `a` where `c` has ones, else those of `b`. -/
  | blend (c a b : R)
  /-- 16 bytes of `a` followed by `b`, from byte `n` on. -/
  | ext (n : Nat) (a b : R)
  /-- The lanes of `a` where the lane of `c` is not 0, in order, then zeros. -/
  | compress (k : Nat) (c a : R)
  /-- The 16 bytes at `b + o`. -/
  | load (b : R) (o : Opd R)
  deriving Repr, DecidableEq

inductive Instr (R : Type) where
  | set (d : R) (r : Rhs R)
  | store (w : IntWidth) (b : R) (o a : Opd R)
  | vset (d : R) (r : VRhs R)
  | vstore (b : R) (o : Opd R) (a : R)
  deriving Repr, DecidableEq

inductive Code (R : Type) where
  | skip
  | ins (i : Instr R)
  | seq (a b : Code R)
  | ite (c : Cond R) (a b : Code R)
  /-- Run `pre`; stop if `c` fails; run `body`; again. -/
  | loop (pre : Code R) (c : Cond R) (body : Code R)
  deriving Repr

def block : List (Instr R) → Code R
  | [] => .skip
  | i :: is => .seq (.ins i) (block is)

/-! ## Meaning -/

abbrev FlatMem := BitVec 64 → BitVec 8

structure MSt (R : Type) where
  x : R → BitVec 64
  v : R → BitVec 128
  m : FlatMem

def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun c => if c = a then b else f c

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a c : α} (b : β) (h : c ≠ a) :
    upd f a b c = f c := by simp [upd, h]

/-- The little-endian number in `n` bytes at `a`. -/
def rdN (m : FlatMem) (a : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => (m a).toNat + 256 * rdN m (a + 1) n

def wrN (m : FlatMem) (a : BitVec 64) : Nat → Nat → FlatMem
  | 0, _ => m
  | n + 1, v => wrN (upd m a (BitVec.ofNat 8 v)) (a + 1) n (v / 256)

/-- All of the `n` bytes at `a` satisfy `p`. -/
def Span (p : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → p (a + BitVec.ofNat 64 i)

/-! ### Lanes -/

/-- Lane `i` of `v`, for lanes of `k` bits. -/
def laneAt (k : Nat) (v : BitVec 128) (i : Nat) : BitVec k := v.extractLsb' (i * k) k

/-- The word with the bits `f 0, f 1, ..`. -/
def ofBits (f : Nat → Bool) : (n : Nat) → BitVec n
  | 0 => 0
  | n + 1 => .cons (f n) (ofBits f n)

theorem ofBits_bit (f : Nat → Bool) (n j : Nat) : (ofBits f n).getLsbD j = (decide (j < n) && f j) := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    rw [ofBits, BitVec.getLsbD_cons, ih]
    split
    · next h => subst h; simp
    · next h => rw [show decide (j < n) = decide (j < n + 1) by rw [decide_eq_decide]; omega]

/-- The vector with the lanes `f 0, f 1, ..`. -/
def vec (k : Nat) (f : Nat → BitVec k) : BitVec 128 := ofBits (fun j => (f (j / k)).getLsbD (j % k)) 128

theorem vec_bit (k : Nat) (f : Nat → BitVec k) (j : Nat) :
    (vec k f).getLsbD j = (decide (j < 128) && (f (j / k)).getLsbD (j % k)) := ofBits_bit _ _ _

theorem laneAt_vec {k i : Nat} (f : Nat → BitVec k) (h : (i + 1) * k ≤ 128) : laneAt k (vec k f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : (i * k + j) / k = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (i * k + j) % k = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [Nat.add_mul] at h
  rw [laneAt, BitVec.getLsbD_extractLsb', vec_bit, h1, h2]
  simp only [hj, decide_true, Bool.true_and, show i * k + j < 128 by omega]

theorem laneAt_bit (k : Nat) (v : BitVec 128) (j : Nat) (hk : 0 < k) :
    (laneAt k v (j / k)).getLsbD (j % k) = v.getLsbD j := by
  rw [laneAt, BitVec.getLsbD_extractLsb', Nat.mul_comm, Nat.div_add_mod]
  simp [Nat.mod_lt _ hk]

theorem vec_congr {k n : Nat} {f g : Nat → BitVec k} (hn : n * k = 128) (h : ∀ i, i < n → f i = g i) :
    vec k f = vec k g := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => by subst e; omega
  rw [vec_bit, vec_bit, h _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, hn]))]

/-- A vector is the vector of its lanes. -/
theorem vec_lanes {k : Nat} (v : BitVec 128) (hk : 0 < k) : vec k (laneAt k v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [vec_bit, laneAt_bit k v j hk]
  simp [hj]

/-- Vectors with equal lanes are equal. -/
theorem lanes_ext {k n : Nat} {u v : BitVec 128} (hn : n * k = 128)
    (h : ∀ i, i < n → laneAt k u i = laneAt k v i) : u = v := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => by subst e; omega
  rw [← vec_lanes u hk, ← vec_lanes v hk]
  exact vec_congr hn h

/-- All ones or 0. -/
def mask (k : Nat) (b : Bool) : BitVec k := if b then BitVec.allOnes k else 0

/-- The lanes of `a` where the lane of `c` is not 0, in order. -/
def kept (k : Nat) (c a : BitVec 128) : List (BitVec k) :=
  (List.range (128 / k)).filterMap fun i => if laneAt k c i = 0 then none else some (laneAt k a i)

def Opd.eval (s : MSt R) : Opd R → BitVec 64
  | .reg r => s.x r
  | .imm v => v

def Cond.eval (s : MSt R) (c : Cond R) : Bool := c.op.eval (c.a.eval s) (c.b.eval s)

def extend (signed : Bool) (n : Nat) (a : BitVec 64) : BitVec 64 :=
  if signed then (a.setWidth n).signExtend 64 else (a.setWidth n).setWidth 64

def Rhs.eval (s : MSt R) : Rhs R → BitVec 64
  | .opd a => a.eval s
  | .bin op a b => op.eval (a.eval s) (b.eval s)
  | .ext sg w a => extend sg w.bits (a.eval s)
  | .cset c => (BitVec.ofBool (c.eval s)).setWidth 64
  | .csel c t e => if c.eval s then t.eval s else e.eval s
  | .pop a => BitVec.ofNat 64 (ones (a.eval s))
  | .load w b o => BitVec.ofNat 64 (rdN s.m (s.x b + o.eval s) w.byteSize)
  | .lane k i a => (laneAt k (s.v a) i).setWidth 64

def VRhs.eval (s : MSt R) : VRhs R → BitVec 128
  | .mov a => s.v a
  | .splat k a => vec k fun _ => (a.eval s).setWidth k
  | .bin k op a b => vec k fun i => op.eval (laneAt k (s.v a) i) (laneAt k (s.v b) i)
  | .cmp k op a b => vec k fun i => mask k (op.eval (laneAt k (s.v a) i) (laneAt k (s.v b) i))
  | .blend c a b => (s.v a &&& s.v c) ||| (s.v b &&& ~~~s.v c)
  | .ext n a b => ((s.v b ++ s.v a) >>> (8 * n)).setWidth 128
  | .compress k c a => vec k fun i => (kept k (s.v c) (s.v a)).getD i 0
  | .load b o => BitVec.ofNat 128 (rdN s.m (s.x b + o.eval s) 16)

/-- Memory is only touched where it is allowed: `rd` for loads, `wr` for both. -/
def Rhs.Ok (rd wr : BitVec 64 → Prop) (s : MSt R) : Rhs R → Prop
  | .load w b o => Span (fun a => rd a ∨ wr a) (s.x b + o.eval s) w.byteSize
  | _ => True

def VRhs.Ok (rd wr : BitVec 64 → Prop) (s : MSt R) : VRhs R → Prop
  | .load b o => Span (fun a => rd a ∨ wr a) (s.x b + o.eval s) 16
  | _ => True

def Instr.Ok (rd wr : BitVec 64 → Prop) (s : MSt R) : Instr R → Prop
  | .set _ r => r.Ok rd wr s
  | .store w b o _ => Span wr (s.x b + o.eval s) w.byteSize
  | .vset _ r => r.Ok rd wr s
  | .vstore b o _ => Span wr (s.x b + o.eval s) 16

def Instr.exec [DecidableEq R] (s : MSt R) : Instr R → MSt R
  | .set d r => { s with x := upd s.x d (r.eval s) }
  | .store w b o a => { s with m := wrN s.m (s.x b + o.eval s) w.byteSize (a.eval s).toNat }
  | .vset d r => { s with v := upd s.v d (r.eval s) }
  | .vstore b o a => { s with m := wrN s.m (s.x b + o.eval s) 16 (s.v a).toNat }

inductive Runs [DecidableEq R] (rd wr : BitVec 64 → Prop) : Code R → MSt R → MSt R → Prop where
  | skip {s} : Runs rd wr .skip s s
  | ins {i : Instr R} {s} (h : i.Ok rd wr s) : Runs rd wr (.ins i) s (i.exec s)
  | seq {a b s t u} (h : Runs rd wr a s t) (h' : Runs rd wr b t u) : Runs rd wr (.seq a b) s u
  | iteT {c a b s t} (hc : c.eval s = true) (h : Runs rd wr a s t) : Runs rd wr (.ite c a b) s t
  | iteF {c a b s t} (hc : c.eval s = false) (h : Runs rd wr b s t) : Runs rd wr (.ite c a b) s t
  | stop {pre c body s t} (h : Runs rd wr pre s t) (hc : c.eval t = false) :
      Runs rd wr (.loop pre c body) s t
  | next {pre c body s t u w} (h : Runs rd wr pre s t) (hc : c.eval t = true)
      (hb : Runs rd wr body t u) (hl : Runs rd wr (.loop pre c body) u w) :
      Runs rd wr (.loop pre c body) s w

theorem wrN_other (p : BitVec 64 → Prop) (n : Nat) : ∀ (m : FlatMem) (a : BitVec 64) (v : Nat)
    (x : BitVec 64), Span p a n → ¬ p x → wrN m a n v x = m x := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m a v x h hx
    have h0 : p a := by simpa using h 0 (by omega)
    rw [wrN, ih _ _ _ _ _ hx, upd_ne _ _ (fun e : x = a => hx (e.symm ▸ h0))]
    intro i hi
    have := h (i + 1) (by omega)
    rwa [show a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]

/-- Memory outside `wr` never changes. -/
theorem Runs.frame [DecidableEq R] {rd wr : BitVec 64 → Prop} {c : Code R} {s t : MSt R}
    (h : Runs rd wr c s t) : ∀ a, ¬ wr a → t.m a = s.m a := by
  induction h with
  | skip => intros; rfl
  | @ins i s h =>
    intro a ha
    cases i with
    | set d r | vset d r => rfl
    | store w b o v => exact wrN_other wr _ _ _ _ _ h ha
    | vstore b o v => exact wrN_other wr _ _ _ _ _ h ha
  | seq _ _ i j => intro a ha; rw [j a ha, i a ha]
  | iteT _ _ i => exact i
  | iteF _ _ i => exact i
  | stop _ _ i => exact i
  | next _ _ _ _ i j k => intro a ha; rw [k a ha, j a ha, i a ha]

theorem Runs.block [DecidableEq R] {rd wr : BitVec 64 → Prop} : ∀ (is js : List (Instr R)) (s t u),
    Runs rd wr (block is) s t → Runs rd wr (block js) t u → Runs rd wr (block (is ++ js)) s u
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: is, js, _, _, _, h, h' => by
    cases h with | seq a b => exact .seq a (Runs.block is js _ _ _ b h')

end LeanNative.Loop.Mach
