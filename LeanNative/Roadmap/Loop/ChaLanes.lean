import LeanNative.Roadmap.Loop.MaxSubLanesProof
import LeanNative.Roadmap.Loop.ChaMath
import LeanNative.Roadmap.Loop.WrapStream

/-!
# Sixteen blocks of ChaCha20 in sixteen lanes

`work_ok`: the pure part of a round of the kernel leaves word `l` of block `16 m + j` in lane `l` of the
vector variable `64 + j`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Cha

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo LeanNative.Loop.MaxSub
open ChaCha (State rotl quarter doubleRound initial)

/-! ## The program, piece by piece -/

def addS (i j : Nat) : Stmt := vs i (.bin .add (w32 i) (w32 j))
def rotS (i j r : Nat) : Stmt :=
  vs i (.bin .or_ (.bin .shl (.bin .xor (w32 i) (w32 j)) (lit16 r))
    (.bin .lshr (.bin .xor (w32 i) (w32 j)) (lit16 (32 - r))))

def row (a b c d : Nat) : List Stmt :=
  [addS a b, rotS d a 16, addS c d, rotS b c 12, addS a b, rotS d a 8, addS c d, rotS b c 7]

def mixL : List Stmt := row 0 4 8 12 ++ (row 1 5 9 13 ++ (row 2 6 10 14 ++ (row 3 7 11 15 ++
  (row 0 5 10 15 ++ (row 1 6 11 12 ++ (row 2 7 8 13 ++ row 3 4 9 14))))))

/-- 0, 1, …, 15. -/
def index : L16 :=
  let one := fun j => (VExp.splat (KRules.lit j) : VExp 1 .i32)
  let two := fun j => (VExp.shuffle [0, 1] (one j) (one (j + 1)) : VExp 2 .i32)
  let four := fun j => (VExp.shuffle (List.range 4) (two j) (two (j + 2)) : VExp 4 .i32)
  let eight := fun j => (VExp.shuffle (List.range 8) (four j) (four (j + 4)) : VExp 8 .i32)
  .shuffle (List.range 16) (eight 0) (eight 8)

def counter : Exp .i32 := .bin .add (.conv false .i32 (.bin .lshr (.var 3 : Exp .i64) (KRules.lit 6))) (KRules.lit 1)

def initE (i : Nat) : L16 := if i == 12 then .bin .add (.splat counter) index else .splat (.var (40 + i))

/-- The transposition: one bit of the row is exchanged with one of the column in each stage. -/
def crossL : List Shuf := (List.range 4).flatMap fun stage => (List.range 16).map fun i =>
  let bit := 2 ^ stage
  let first := i - i % (2 * bit) + i % bit
  (16 * (stage + 1) + i, (List.range 16).map fun j => j - (j &&& bit) + (i &&& bit) + 16 * ((j / bit) % 2),
    16 * stage + first, 16 * stage + first + bit)

def openL : List Stmt := (List.range 16).map fun i => vs i (initE i)
def closeL : List Stmt := (List.range 16).map fun i => vs i (.bin .add (w32 i) (initE i))
def rounds : Stmt := .for_ 5 (KRules.lit 0) (KRules.lit 10) (KRules.lit 1) (KRules.block mixL)

theorem work_eq : streamWork chachaS =
    KRules.block [KRules.block openL, rounds, KRules.block (closeL ++ crossL.map shuf)] := by decide +kernel

/-! ## Lists of statements -/

variable {inp : Nat → ByteArray}

theorem kb_cons (c : Stmt) (l : List Stmt) (s : St) :
    (KRules.block (c :: l)).exec inp s = (KRules.block l).exec inp (c.exec inp s) := rfl

theorem kb_nil (s : St) : (KRules.block []).exec inp s = s := rfl

theorem kb_append (l r : List Stmt) (s : St) :
    (KRules.block (l ++ r)).exec inp s = (KRules.block r).exec inp ((KRules.block l).exec inp s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rw [List.cons_append, kb_cons, ih, kb_cons]

theorem kb_block (l : List Stmt) (s : St) :
    (KRules.block l).exec inp s = (Demo.block l).exec inp s := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rw [kb_cons, ih, block_cons]

theorem kb_range (f : Nat → Stmt) (P : Nat → St → Prop) {s : St} (h0 : P 0 s) (n : Nat)
    (h : ∀ k t, k < n → P k t → P (k + 1) ((f k).exec inp t)) :
    P n ((KRules.block ((List.range n).map f)).exec inp s) := by
  rw [kb_block]; exact block_range f P h0 n h

/-! ## The initial state -/

/-- What the lanes need: the position in the message and the words of the initial state. -/
structure Pre (k : Vector UInt32 8) (n : Vector UInt32 3) (m : Nat) (s : St) : Prop where
  at_ : s.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * m)
  words : ∀ i (h : i < 16), i ≠ 12 → ∀ c, s.vars.get (.int .i32, 40 + i) = ((initial k n c)[i]).toBitVec

/-- The counter of block `b`. -/
def ctr (b : Nat) : UInt32 := b.toUInt32 + 1

theorem index_le (env : Env) : ∀ l, l < 16 → le env index l = BitVec.ofNat 32 l := by
  have e : index.eval env = index.eval [] := rfl
  intro l
  rw [le, e]
  revert l; decide +kernel

variable {k : Vector UInt32 8} {n : Vector UInt32 3} {m : Nat}

theorem counter_eval {s : St} (h : Pre k n m s) (hm : 1024 * m < 2 ^ 64) :
    counter.eval s.vars = BitVec.ofNat 32 (16 * m) + 1#32 := by
  have e : ∀ q : BitVec 64, s.vars.get (.i64, 3) = q → counter.eval s.vars = (q >>> 6).setWidth 32 + 1#32 :=
    fun q hq => by subst hq; rfl
  rw [e _ h.at_]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow]
  congr 1; omega

theorem initE_le {s : St} (h : Pre k n m s) (hm : 1024 * m < 2 ^ 64) {i l : Nat} (hi : i < 16) (hl : l < 16) :
    le s.vars (initE i) l = ((initial k n (ctr (16 * m + l)))[i]).toBitVec := by
  by_cases e : i = 12
  · subst e
    have e1 : initE 12 = .bin .add (.splat counter) index := rfl
    have e2 : (initial k n (ctr (16 * m + l)))[12] = ctr (16 * m + l) := rfl
    rw [e1, le_bin _ _ _ hl, index_le _ _ hl, e2]
    have e3 : le s.vars (.splat counter) l = counter.eval s.vars := at16_rep _ hl
    rw [e3, counter_eval h hm]
    show BitVec.ofNat 32 (16 * m) + 1#32 + BitVec.ofNat 32 l = BitVec.ofNat 32 (16 * m + l) + 1#32
    rw [BitVec.ofNat_add]; ac_rfl
  · have e1 : initE i = .splat (.var (40 + i)) := by
      unfold initE; rw [ite_eq_right (by simpa using e)]
    rw [e1]
    exact (at16_rep _ hl).trans (h.words i hi e _)

/-- What a statement must leave alone for `Pre`. -/
def calm (c : Stmt) : Bool := c.assigned.all fun v => decide (v.1 ≠ .int .i32 ∧ v ≠ (.i64, 3))

theorem Pre.exec {s : St} (h : Pre k n m s) {c : Stmt} (hc : calm c = true) : Pre k n m (c.exec inp s) := by
  have hc := List.all_eq_true.1 hc
  refine ⟨?_, fun i hi e c' => ?_⟩
  · exact (exec_vars inp c (fun hv => (of_decide_eq_true (hc _ hv)).2 rfl) s).trans h.at_
  · exact (exec_vars inp c (fun hv => (of_decide_eq_true (hc _ hv)).1 rfl) s).trans (h.words i hi e c')

/-! ## One lane is one state -/

/-- Lane `l` of the first sixteen variables is the state `x`. -/
def Lane (s : St) (l : Nat) (x : State) : Prop := ∀ i (h : i < 16), lv s i l = (x[i]).toBitVec

theorem Lane.vs {s : St} {l : Nat} {x : State} (h : Lane s l x) (a : Fin 16) (e : L16) (v : UInt32)
    (he : le s.vars e l = v.toBitVec) : Lane ((vs a e).exec inp s) l (x.set a v) := by
  intro i hi
  by_cases c : i = a
  · subst c; rw [lv_same, he, Vector.getElem_set_self]
  · rw [lv_ne _ _ _ c, h i hi, Vector.getElem_set_ne _ _ (Ne.symm c)]

theorem Lane.add {s : St} {l : Nat} {x : State} (hl : l < 16) (h : Lane s l x) (a b : Fin 16) :
    Lane ((addS a b).exec inp s) l (x.set a (x[a] + x[b])) := by
  refine h.vs a _ _ ?_
  rw [le_bin _ _ _ hl, le_var, le_var, h a a.2, h b b.2]; rfl

theorem rot_eq (x y : UInt32) (r : Nat) (h0 : 0 < r) (hr : r < 32) :
    ((x.toBitVec ^^^ y.toBitVec) <<< r ||| (x.toBitVec ^^^ y.toBitVec) >>> (32 - r)) =
      (rotl (x ^^^ y) (UInt32.ofNat r)).toBitVec := by
  have e : ∀ r, r < 32 → 0 < r → (UInt32.ofNat r).toBitVec.toNat % 32 = r ∧
      (32 - UInt32.ofNat r).toBitVec.toNat % 32 = 32 - r := by decide +kernel
  obtain ⟨e1, e2⟩ := e r hr h0
  show _ = (x.toBitVec ^^^ y.toBitVec) <<< ((UInt32.ofNat r).toBitVec.toNat % 32) |||
    (x.toBitVec ^^^ y.toBitVec) >>> ((32 - UInt32.ofNat r).toBitVec.toNat % 32)
  rw [e1, e2]

theorem rotS_le (s : St) {l : Nat} (hl : l < 16) (a b r : Nat) (h0 : 0 < r) (hr : r < 32) :
    le s.vars (.bin .or_ (.bin .shl (.bin .xor (w32 a) (w32 b)) (lit16 r))
      (.bin .lshr (.bin .xor (w32 a) (w32 b)) (lit16 (32 - r)))) l =
      (lv s a l ^^^ lv s b l) <<< r ||| (lv s a l ^^^ lv s b l) >>> (32 - r) := by
  rw [le_bin _ _ _ hl, le_bin _ _ _ hl, le_bin _ _ _ hl, le_bin _ _ _ hl, le_bin _ _ _ hl, le_lit _ hl, le_lit _ hl, le_var, le_var]
  have e1 : (BitVec.ofNat 32 r).toNat % 32 = r := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 32 (32 - r)).toNat % 32 = 32 - r := by rw [BitVec.toNat_ofNat]; omega
  have s1 : ∀ x : BitVec 32, VBin.shl.eval x (BitVec.ofNat 32 r) = x <<< r := fun x => congrArg (x <<< ·) e1
  have s2 : ∀ x : BitVec 32, VBin.lshr.eval x (BitVec.ofNat 32 (32 - r)) = x >>> (32 - r) :=
    fun x => congrArg (x >>> ·) e2
  exact congr (congrArg (fun a b : BitVec 32 => a ||| b) (s1 _)) (s2 _)

theorem Lane.rot {s : St} {l : Nat} {x : State} (hl : l < 16) (h : Lane s l x) (a b : Fin 16) (r : Nat)
    (h0 : 0 < r) (hr : r < 32) :
    Lane ((rotS a b r).exec inp s) l (x.set a (rotl (x[a] ^^^ x[b]) (UInt32.ofNat r))) := by
  refine h.vs a _ _ ?_
  rw [← rot_eq _ _ r h0 hr, rotS_le s hl a b r h0 hr, h a a.2, h b b.2]
  rfl

theorem Lane.row {s : St} {l : Nat} {x : State} (hl : l < 16) (h : Lane s l x) (a b c d : Fin 16) :
    Lane ((KRules.block (row a b c d)).exec inp s) l (quarter x a b c d) := by
  have h1 := h.add (inp := inp) hl a b
  have h2 := h1.rot (inp := inp) hl d a 16 (by decide) (by decide)
  have h3 := h2.add (inp := inp) hl c d
  have h4 := h3.rot (inp := inp) hl b c 12 (by decide) (by decide)
  have h5 := h4.add (inp := inp) hl a b
  have h6 := h5.rot (inp := inp) hl d a 8 (by decide) (by decide)
  have h7 := h6.add (inp := inp) hl c d
  exact h7.rot (inp := inp) hl b c 7 (by decide) (by decide)

theorem Lane.mix {s : St} {l : Nat} {x : State} (hl : l < 16) (h : Lane s l x) :
    Lane ((KRules.block mixL).exec inp s) l (doubleRound x) := by
  unfold mixL
  iterate 7 rw [kb_append]
  have h1 := h.row (inp := inp) hl 0 4 8 12
  have h2 := h1.row (inp := inp) hl 1 5 9 13
  have h3 := h2.row (inp := inp) hl 2 6 10 14
  have h4 := h3.row (inp := inp) hl 3 7 11 15
  have h5 := h4.row (inp := inp) hl 0 5 10 15
  have h6 := h5.row (inp := inp) hl 1 6 11 12
  have h7 := h6.row (inp := inp) hl 2 7 8 13
  exact h7.row (inp := inp) hl 3 4 9 14

/-- Assignments to scalars do not touch the lanes. -/
theorem Lane.scalar {s : St} {l : Nat} {x : State} (h : Lane s l x) (a) : Lane (s.setVar (.i64, 5) a) l x :=
  fun i hi => (congrArg (at16 · l) (setVar_ne s _ (by simp))).trans (h i hi)

theorem row_same (a b c d : Nat) (s : St) : ((KRules.block (row a b c d)).exec inp s).ok = s.ok := rfl

theorem mix_same (s : St) : ((KRules.block mixL).exec inp s).ok = s.ok := by
  unfold mixL
  iterate 7 rw [kb_append]
  iterate 8 rw [row_same]

/-- `K` double rounds. -/
def many (K : Nat) (x : State) : State := Nat.fold K (fun _ _ s => doubleRound s) x

theorem many_succ (K : Nat) (x : State) : many (K + 1) x = doubleRound (many K x) := Nat.fold_succ ..

theorem block_eq (k : Vector UInt32 8) (n : Vector UInt32 3) (c : UInt32) :
    ChaCha.block k n c = (many 10 (initial k n c)).zipWith (· + ·) (initial k n c) := rfl

/-! ## The three parts -/

/-- Lists of assignments to vectors do not touch `ok`. -/
theorem vs_ok (f : Nat → Nat × L16) (n : Nat) (s : St) :
    ((KRules.block ((List.range n).map fun i => MaxSub.vs (f i).1 (f i).2)).exec inp s).ok = s.ok :=
  kb_range _ (fun _ t => t.ok = s.ok) rfl n fun _ _ _ h => h

theorem open_ok {s : St} (h : Pre k n m s) (hm : 1024 * m < 2 ^ 64) :
    ((KRules.block openL).exec inp s).ok = s.ok ∧
      ∀ l, l < 16 → Lane ((KRules.block openL).exec inp s) l (initial k n (ctr (16 * m + l))) := by
  refine ⟨vs_ok (fun i => (i, initE i)) 16 s, fun l hl => ?_⟩
  have := kb_range (inp := inp) (fun i => MaxSub.vs i (initE i)) (fun J t => Pre k n m t ∧ ∀ i (hi : i < 16), i < J →
    lv t i l = ((initial k n (ctr (16 * m + l)))[i]).toBitVec) (s := s) ⟨h, fun _ _ h => by omega⟩ 16
    fun J t hJ ⟨p, q⟩ => ⟨⟨(setVar_ne t _ (by simp)).trans p.at_, fun i hi e c =>
      (setVar_ne t _ (by simp)).trans (p.words i hi e c)⟩, fun i hi hiJ => by
        by_cases e : i = J
        · subst e; rw [lv_same]; exact initE_le p hm hi hl
        · rw [lv_ne _ _ _ e]; exact q i hi (by omega)⟩
  exact fun i hi => this.2 i hi hi

theorem rounds_ok {s : St} {X : Nat → State} (hs : s.ok = true) (h : ∀ l, l < 16 → Lane s l (X l)) :
    (rounds.exec inp s).ok = true ∧
      ∀ l, l < 16 → Lane (rounds.exec inp s) l (many 10 (X l)) := by
  have := for_rule (inp := inp) (x := 5) (body := KRules.block mixL) (s := s)
    (fun K t => ∀ l, l < 16 → Lane t l (many K (X l)))
    (EvN.lit 0 (by decide)) (EvN.lit 10 (by decide)) (EvN.lit 1 (by decide)) (by decide) (by decide) hs
    (fun K t a H l hl => (H l hl).scalar a) h
    (fun K t _ H ok _ _ => ⟨(mix_same t).trans ok, fun l hl => by rw [many_succ]; exact (H l hl).mix hl⟩)
  exact this

theorem close_ok {s : St} (h : Pre k n m s) (hm : 1024 * m < 2 ^ 64) {l : Nat} (hl : l < 16) {x : State}
    (hx : Lane s l x) :
    Lane ((KRules.block closeL).exec inp s) l (x.zipWith (· + ·) (initial k n (ctr (16 * m + l)))) := by
  have := kb_range (inp := inp) (fun i => MaxSub.vs i (.bin .add (w32 i) (initE i))) (fun J t => Pre k n m t ∧
    ∀ i (hi : i < 16), lv t i l = if i < J then (x[i] + (initial k n (ctr (16 * m + l)))[i]).toBitVec
      else (x[i]).toBitVec) (s := s) ⟨h, fun i hi => (hx i hi).trans (ite_eq_right (by omega)).symm⟩ 16
    fun J t hJ ⟨p, q⟩ => ⟨⟨(setVar_ne t _ (by simp)).trans p.at_, fun i hi e c =>
      (setVar_ne t _ (by simp)).trans (p.words i hi e c)⟩, fun i hi => by
        by_cases e : i = J
        · subst e
          rw [lv_same, le_bin _ _ _ hl, le_var, initE_le p hm hi hl, q i hi, ite_eq_right (by omega),
            ite_eq_left (by omega)]
          rfl
        · rw [lv_ne _ _ _ e, q i hi]
          by_cases c : i < J
          · rw [ite_eq_left c, ite_eq_left (by omega)]
          · rw [ite_eq_right c, ite_eq_right (by omega)]⟩
  intro i hi
  rw [Vector.getElem_zipWith]
  exact (this.2 i hi).trans (ite_eq_left hi)

theorem cross_trace : ∀ j, j < 16 → ∀ l, l < 16 → trace crossL (64 + j, l) = (l, j) := by decide +kernel

/-- **The pure part of a round.** -/
theorem work_ok {s : St} (h : Pre k n m s) (hm : 1024 * m < 2 ^ 64) (hs : s.ok = true) :
    ((streamWork chachaS).exec inp s).ok = true ∧ ∀ j, j < 16 → ∀ l (hl : l < 16),
      lv ((streamWork chachaS).exec inp s) (64 + j) l =
        ((ChaCha.block k n (ctr (16 * m + j)))[l]).toBitVec := by
  rw [work_eq]
  obtain ⟨a1, a2⟩ := open_ok (inp := inp) h hm
  have p1 := h.exec (inp := inp) (c := KRules.block openL) (by decide +kernel)
  obtain ⟨b1, b2⟩ := rounds_ok (inp := inp) (a1.trans hs) a2
  have p2 := p1.exec (inp := inp) (c := rounds) (by decide +kernel)
  have e : ∀ t, (KRules.block [KRules.block openL, rounds, KRules.block (closeL ++ crossL.map shuf)]).exec inp t =
      (Demo.block (crossL.map shuf)).exec inp ((KRules.block closeL).exec inp
        (rounds.exec inp ((KRules.block openL).exec inp t))) := fun t => by
    rw [kb_cons, kb_cons, kb_cons, kb_append, kb_block (crossL.map shuf), kb_nil]
  rw [e]
  obtain ⟨c1, c2⟩ := shuffles_exec (inp := inp) crossL ((KRules.block closeL).exec inp
    (rounds.exec inp ((KRules.block openL).exec inp s)))
  refine ⟨c1.trans ((vs_ok (fun i => (i, .bin .add (w32 i) (initE i))) 16 _).trans b1), fun j hj l hl => ?_⟩
  rw [c2 _ _ hl, cross_trace j hj l hl, block_eq]
  exact close_ok p2 hm hj (b2 j hj) l hl

end LeanNative.Loop.Cha
