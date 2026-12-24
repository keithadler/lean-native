import LeanNative.Driver.InPlaceProof
import LeanNative.Roadmap.Loop.ChaChaSource
import LeanNative.Roadmap.Loop.Lanes
import LeanNative.Roadmap.Loop.WalshProof

/-! # The keystream of the chacha20 kernel: sixteen blocks of the source, one per lane -/

namespace LeanNative.ChaChaProof
open Loop Loop.Lanes KRules Backend.TargetIR Backend.LLVMAst

/-- What `streamRule` extracts from the source. -/
def params : Stream :=
  ⟨[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574],
   [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]],
   [16,12,8,7], 10, 1⟩

/-! ## The program, with its parts named -/

abbrev i32v (x : Nat) : Var := (.int .i32, x)

def lane1 (j : Nat) : VExp 1 .i32 := .splat (lit j)
def lane2 (j : Nat) : VExp 2 .i32 := .shuffle [0,1] (lane1 j) (lane1 (j+1))
def lane4 (j : Nat) : VExp 4 .i32 := .shuffle (List.range 4) (lane2 j) (lane2 (j+2))
def lane8 (j : Nat) : VExp 8 .i32 := .shuffle (List.range 8) (lane4 j) (lane4 (j+4))
def index : L16 := .shuffle (List.range 16) (lane8 0) (lane8 8)
def counter : D := .conv false .i32 (q 3 >>> 6) + lit 1
def initE (i : Nat) : L16 :=
  if i == 12 then .bin .add (.splat counter) index else .splat (.var (40+i))

def prepOne (i : Nat) : List Stmt :=
  if i < 4 then [.set .i32 (40+i) (lit (params.constants[i]?.getD 0))]
  else if i == 12 then [] else
    [.load .i64 6 (.inp (if i < 12 then 0 else 1)) (lit (8*(if i < 12 then i-4 else i-13))),
     .set .i32 (40+i) (slot 6)]

def addS (i j : Nat) : Stmt := vs i (.bin .add (.var i) (.var j))
def rotS (i j r : Nat) : Stmt :=
  vs i (.bin .or_ (.bin .shl (.bin .xor (.var i) (.var j)) (.splat (lit r)))
    (.bin .lshr (.bin .xor (.var i) (.var j)) (.splat (lit (32-r)))))
def quarterS (a b c d : Nat) : List Stmt :=
  [addS a b, rotS d a 16, addS c d, rotS b c 12, addS a b, rotS d a 8, addS c d, rotS b c 7]
def mixS : Stmt := seqs (quarterS 0 4 8 12 ++ (quarterS 1 5 9 13 ++ (quarterS 2 6 10 14 ++
  (quarterS 3 7 11 15 ++ (quarterS 0 5 10 15 ++ (quarterS 1 6 11 12 ++ (quarterS 2 7 8 13 ++
  quarterS 3 4 9 14)))))))

/-- Stage `t` of the transposition exchanges bit `t` of the row with bit `t` of the column. -/
def swaps : List Shuf := (List.range 4).flatMap fun t => (List.range 16).map fun i =>
  let bit := 2^t
  let first := i - i % (2*bit) + i % bit
  (16*(t+1)+i, (List.range 16).map (fun j => j - (j &&& bit) + (i &&& bit) + 16*((j/bit)%2)),
    16*t+first, 16*t+first+bit)

def initS : Stmt := seqs ((List.range 16).map fun i => vs i (initE i))
def feedS : List Stmt := (List.range 16).map fun i => vs i (.bin .add (.var i) (initE i))
def finishS : Stmt := seqs (feedS ++ swaps.map shuf)
def roundsS : Stmt := .for_ 5 0 (lit 10) 1 mixS
def workS : Stmt := seqs [initS, roundsS, finishS]
def prepS : Stmt := seqs ((List.range 16).flatMap prepOne)

theorem parts : streamParts params = (prepS, workS) := by decide +kernel

/-! ## One lane of the rounds -/

variable {inp : Nat → ByteArray} {l : Nat}

/-- Lane `l` of the vectors 0 to 15 is the state `S`. -/
def Row (s : St) (l : Nat) (S : ChaCha.State) : Prop :=
  ∀ i (h : i < 16), lv s i l = S[i].toBitVec

theorem Row.set {s : St} {S : ChaCha.State} (H : Row s l S) (a : Fin 16) (e : L16)
    (v : UInt32) (hv : le s.vars e l = v.toBitVec) :
    Row ((vs a e).exec inp s) l (S.set a v) := by
  intro i hi
  rw [Vector.getElem_set]
  by_cases h : a.val = i
  · subst h; rw [ite_eq_left rfl, lv_same, hv]
  · rw [ite_eq_right h, lv_ne _ _ _ (Ne.symm h)]; exact H i hi

/-- The two kinds of step of a quarter round. -/
def addF (S : ChaCha.State) (a b : Fin 16) : ChaCha.State := S.set a (S[a] + S[b])
def rotF (S : ChaCha.State) (a b : Fin 16) (r : UInt32) : ChaCha.State :=
  S.set a (ChaCha.rotl (S[a] ^^^ S[b]) r)

theorem quarter_steps (S : ChaCha.State) (a b c d : Fin 16) : ChaCha.quarter S a b c d =
    rotF (addF (rotF (addF (rotF (addF (rotF (addF S a b) d a 16) c d) b c 12) a b) d a 8) c d)
      b c 7 := rfl

theorem Row.add {s : St} {S : ChaCha.State} (H : Row s l S) (hl : l < 16) (a b : Fin 16) :
    Row ((addS a b).exec inp s) l (addF S a b) :=
  H.set a _ _ (by rw [le_bin _ _ _ hl, le_var, le_var, H a a.isLt, H b b.isLt]; rfl)

theorem rot_eval (x y : BitVec 32) {m n : Nat} (hm : m < 32) (hn : n < 32) :
    VBin.or_.eval (VBin.shl.eval (VBin.xor.eval x y) (BitVec.ofNat 32 m))
      (VBin.lshr.eval (VBin.xor.eval x y) (BitVec.ofNat 32 n)) =
    ((x ^^^ y) <<< m) ||| ((x ^^^ y) >>> n) := by
  show ((x ^^^ y) <<< ((BitVec.ofNat 32 m).toNat % 32)) |||
    ((x ^^^ y) >>> ((BitVec.ofNat 32 n).toNat % 32)) = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show m % 2^32 % 32 = m by omega,
    show n % 2^32 % 32 = n by omega]

theorem Row.rot {s : St} {S : ChaCha.State} (H : Row s l S) (hl : l < 16) (a b : Fin 16) (r : Nat)
    (R : UInt32) (h0 : 0 < r) (h1 : r < 32)
    (hr : ∀ x : UInt32, (ChaCha.rotl x R).toBitVec =
      (x.toBitVec <<< r) ||| (x.toBitVec >>> (32 - r))) :
    Row ((rotS a b r).exec inp s) l (rotF S a b R) :=
  H.set a _ _ (by
    have hx : le s.vars (.bin .xor (.var a) (.var b)) l =
        VBin.xor.eval S[a].toBitVec S[b].toBitVec := by
      rw [le_bin _ _ _ hl, le_var, le_var, H a a.isLt, H b b.isLt]; rfl
    rw [le_bin .or_ _ _ hl, le_bin .shl _ _ hl, le_bin .lshr _ _ hl, le_splat _ hl, le_splat _ hl,
      hx, hr]
    exact rot_eval _ _ h1 (by omega))

theorem rot16 (x : UInt32) : (ChaCha.rotl x 16).toBitVec =
    (x.toBitVec <<< 16) ||| (x.toBitVec >>> (32 - 16)) := by simp [ChaCha.rotl]
theorem rot12 (x : UInt32) : (ChaCha.rotl x 12).toBitVec =
    (x.toBitVec <<< 12) ||| (x.toBitVec >>> (32 - 12)) := by simp [ChaCha.rotl]
theorem rot8 (x : UInt32) : (ChaCha.rotl x 8).toBitVec =
    (x.toBitVec <<< 8) ||| (x.toBitVec >>> (32 - 8)) := by simp [ChaCha.rotl]
theorem rot7 (x : UInt32) : (ChaCha.rotl x 7).toBitVec =
    (x.toBitVec <<< 7) ||| (x.toBitVec >>> (32 - 7)) := by simp [ChaCha.rotl]

theorem Row.quarter {s : St} {S : ChaCha.State} (H : Row s l S) (hl : l < 16) (a b c d : Fin 16) :
    Row ((seqs (quarterS a b c d)).exec inp s) l (ChaCha.quarter S a b c d) := by
  rw [quarter_steps]
  have h1 := H.add (inp := inp) hl a b
  have h2 := h1.rot (inp := inp) hl d a 16 16 (by omega) (by omega) rot16
  have h3 := h2.add (inp := inp) hl c d
  have h4 := h3.rot (inp := inp) hl b c 12 12 (by omega) (by omega) rot12
  have h5 := h4.add (inp := inp) hl a b
  have h6 := h5.rot (inp := inp) hl d a 8 8 (by omega) (by omega) rot8
  have h7 := h6.add (inp := inp) hl c d
  exact h7.rot (inp := inp) hl b c 7 7 (by omega) (by omega) rot7

theorem Row.double {s : St} {S : ChaCha.State} (H : Row s l S) (hl : l < 16) :
    Row (mixS.exec inp s) l (ChaCha.doubleRound S) := by
  unfold mixS
  rw [seqs_append, seqs_append, seqs_append, seqs_append, seqs_append, seqs_append, seqs_append]
  have h1 := H.quarter (inp := inp) hl 0 4 8 12
  have h2 := h1.quarter (inp := inp) hl 1 5 9 13
  have h3 := h2.quarter (inp := inp) hl 2 6 10 14
  have h4 := h3.quarter (inp := inp) hl 3 7 11 15
  have h5 := h4.quarter (inp := inp) hl 0 5 10 15
  have h6 := h5.quarter (inp := inp) hl 1 6 11 12
  have h7 := h6.quarter (inp := inp) hl 2 7 8 13
  exact h7.quarter (inp := inp) hl 3 4 9 14

/-! ## The initial state -/

theorem index_lane (env : Env) : ∀ l, l < 16 → le env index l = BitVec.ofNat 32 l := by
  have h : ∀ l, l < 16 → le [] index l = BitVec.ofNat 32 l := by decide +kernel
  exact h

/-- The scalar variables hold key, nonce, constants and the offset `o` of the batch. -/
structure Ready (key : Vector UInt32 8) (nonce : Vector UInt32 3) (o : Nat) (s : St) : Prop where
  words : ∀ i (h : i < 16), i ≠ 12 →
    s.vars.get (i32v (40+i)) = ((ChaCha.initial key nonce 0)[i]).toBitVec
  offset : s.vars.get (.i64, 3) = BitVec.ofNat 64 o

/-- The counter of lane `l`: block `o / 64 + l`, counted from 1. -/
def ctr (o l : Nat) : UInt32 := (o / 64 + l).toUInt32 + 1

theorem ctr_lane {o : Nat} (ho : o < 2^64) (l : Nat) :
    ((BitVec.ofNat 64 o >>> 6).setWidth 32 + 1#32) + BitVec.ofNat 32 l = (ctr o l).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  show _ = (BitVec.ofNat 32 (o / 64 + l) + 1#32).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem initial_ne (key : Vector UInt32 8) (nonce : Vector UInt32 3) (c d : UInt32) :
    ∀ i (h : i < 16), i ≠ 12 → (ChaCha.initial key nonce c)[i] = (ChaCha.initial key nonce d)[i]
  | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
  | 9, _, _ | 10, _, _ | 11, _, _ | 13, _, _ | 14, _, _ | 15, _, _ => rfl
  | 12, _, h => absurd rfl h
  | _ + 16, h, _ => by omega

variable {key : Vector UInt32 8} {nonce : Vector UInt32 3} {o : Nat} {s : St}

theorem initE_lane (H : Ready key nonce o s) (ho : o < 2^64) (hl : l < 16) {i : Nat} (hi : i < 16) :
    le s.vars (initE i) l = ((ChaCha.initial key nonce (ctr o l))[i]).toBitVec := by
  unfold initE
  by_cases h : i = 12
  · subst h
    show le s.vars (.bin .add (.splat counter) index) l = (ctr o l).toBitVec
    rw [le_bin _ _ _ hl, le_splat _ hl, index_lane _ _ hl, ← ctr_lane ho l]
    show ((s.vars.get (.i64, 3) >>> 6).setWidth 32 + 1#32) + BitVec.ofNat 32 l = _
    exact congrArg (fun v : BitVec 64 => ((v >>> 6).setWidth 32 + 1#32) + BitVec.ofNat 32 l) H.offset
  · rw [ite_eq_right (by simp [h]), le_splat _ hl, initial_ne key nonce _ 0 i hi h]
    exact H.words i hi h

theorem Ready.frame (H : Ready key nonce o s) (c : Stmt)
    (h : (c.assigned.all fun v => match v with | (.vec _ _, _) => true | _ => false) = true) :
    Ready key nonce o (c.exec inp s) := by
  have no : ∀ w x, (Ty.int w, x) ∉ c.assigned := fun w x m => by
    have := List.all_eq_true.1 h _ m
    cases this
  exact ⟨fun i hi h => (exec_vars inp c (no _ _) s).trans (H.words i hi h),
    (exec_vars inp c (no _ _) s).trans H.offset⟩

/-- What holds between the parts of the work. -/
def Phase (key : Vector UInt32 8) (nonce : Vector UInt32 3) (o : Nat) (R : ChaCha.State → ChaCha.State)
    (s : St) : Prop :=
  s.ok = true ∧ Ready key nonce o s ∧ ∀ l, l < 16 → Row s l (R (ChaCha.initial key nonce (ctr o l)))

theorem init_exec (H : Ready key nonce o s) (hok : s.ok = true) (ho : o < 2^64) :
    Phase key nonce o id (initS.exec inp s) := by
  have := map_rule (inp := inp) (fun i => vs i (initE i)) (fun k t => t.ok = true ∧
      Ready key nonce o t ∧ ∀ l, l < 16 → ∀ i (h : i < 16), i < k →
        lv t i l = ((ChaCha.initial key nonce (ctr o l))[i]).toBitVec)
    ⟨hok, H, fun _ _ _ _ h => by omega⟩ 16 fun k t hk ⟨h1, h2, h3⟩ => by
      refine ⟨h1, h2.frame _ rfl, fun l hl i hi hik => ?_⟩
      by_cases e : i = k
      · subst e; rw [lv_same]; exact initE_lane h2 ho hl hi
      · rw [lv_ne _ _ _ e]; exact h3 l hl i hi (by omega)
  exact ⟨this.1, this.2.1, fun l hl i hi => this.2.2 l hl i hi hi⟩

theorem feed_exec {R : ChaCha.State → ChaCha.State} (H : Phase key nonce o R s) (ho : o < 2^64) :
    let t := (seqs feedS).exec inp s
    t.ok = true ∧ ∀ l, l < 16 → Row t l
      ((R (ChaCha.initial key nonce (ctr o l))).zipWith (· + ·) (ChaCha.initial key nonce (ctr o l))) := by
  have := map_rule (inp := inp) (fun i => vs i (.bin .add (.var i) (initE i))) (fun k t => t.ok = true ∧
      Ready key nonce o t ∧ ∀ l, l < 16 → ∀ i (h : i < 16), lv t i l =
        if i < k then ((R (ChaCha.initial key nonce (ctr o l)))[i] +
          (ChaCha.initial key nonce (ctr o l))[i]).toBitVec
        else ((R (ChaCha.initial key nonce (ctr o l)))[i]).toBitVec)
    ⟨H.1, H.2.1, fun l hl i hi => by rw [ite_eq_right (by omega)]; exact H.2.2 l hl i hi⟩
    16 fun k t hk ⟨h1, h2, h3⟩ => by
      refine ⟨h1, h2.frame _ rfl, fun l hl i hi => ?_⟩
      by_cases e : i = k
      · subst e
        rw [lv_same, le_bin _ _ _ hl, le_var, h3 l hl i hi, initE_lane h2 ho hl hi,
          ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      · rw [lv_ne _ _ _ e, h3 l hl i hi]
        by_cases c : i < k
        · rw [ite_eq_left c, ite_eq_left (by omega)]
        · rw [ite_eq_right c, ite_eq_right (by omega)]
  refine ⟨this.1, fun l hl i hi => ?_⟩
  exact ((this.2.2 l hl i hi).trans (ite_eq_left hi)).trans
    (congrArg UInt32.toBitVec (Vector.getElem_zipWith hi).symm)

/-- Assignments of vectors only. -/
def vsets : Stmt → Bool
  | .skip | .vset .. => true
  | .seq a b => vsets a && vsets b
  | _ => false

theorem vsets_ok : ∀ (c : Stmt), vsets c = true → ∀ s : St, (c.exec inp s).ok = s.ok
  | .skip, _, _ | .vset .., _, _ => rfl
  | .seq a b, h, s => by
    simp only [vsets, Bool.and_eq_true] at h
    exact (vsets_ok b h.2 _).trans (vsets_ok a h.1 s)

theorem rounds_exec (H : Phase key nonce o id s) :
    Phase key nonce o (fun S => Nat.fold 10 (fun _ _ S => ChaCha.doubleRound S) S)
      (roundsS.exec inp s) := by
  have nv : ∀ w x, (Ty.int w, x) ∉ mixS.assigned := by
    have h : (mixS.assigned.all fun v => match v with | (.vec _ _, _) => true | _ => false) = true := by
      decide +kernel
    exact fun w x m => by cases List.all_eq_true.1 h _ m
  have okm : ∀ t : St, (mixS.exec inp t).ok = t.ok := vsets_ok mixS (by decide +kernel)
  obtain ⟨h1, h2⟩ := for_rule (inp := inp) (x := 5) (lo := 0) (hi := lit 10) (step := 1)
    (body := mixS) (s := s) (l := 0) (h := 10) (d := 1)
    (fun k t => ∀ l, l < 16 → Row t l (Nat.fold k (fun _ _ S => ChaCha.doubleRound S)
      (ChaCha.initial key nonce (ctr o l))))
    rfl rfl rfl (by omega) (by omega) H.1
    (fun _ t _ h l hl i hi => (congrArg (at16 · l) (setVar_ne t _ (by simp))).trans (h l hl i hi)) (fun l hl => H.2.2 l hl)
    (fun k t _ hP hok _ _ => ⟨(okm t).trans hok, fun l hl => by
      rw [Nat.fold_succ]; exact (hP l hl).double hl⟩)
  have nr : ∀ w x, (Ty.int w, x) ∉ roundsS.assigned := fun w x m =>
    nv w x (List.mem_filter.1 m).1
  exact ⟨h1, ⟨fun i hi h => (exec_vars inp roundsS (nr _ _) s).trans (H.2.1.words i hi h),
    (exec_vars inp roundsS (nr _ _) s).trans H.2.1.offset⟩, h2⟩

theorem swaps_trace : ∀ j, j < 16 → ∀ i, i < 16 → trace swaps (64+j, i) = (i, j) := by
  decide +kernel

/-- **The keystream.** Vector `64 + j` holds the words of source block `o / 64 + j`. -/
theorem work_exec (H : Ready key nonce o s) (hok : s.ok = true) (ho : o < 2^64) :
    (workS.exec inp s).ok = true ∧ ∀ j, j < 16 → ∀ i (hi : i < 16),
      lv (workS.exec inp s) (64+j) i = ((ChaCha.block key nonce (ctr o j))[i]).toBitVec := by
  have p1 := init_exec (inp := inp) H hok ho
  have p2 := rounds_exec (inp := inp) p1
  obtain ⟨k1, r1⟩ := feed_exec (inp := inp) p2 ho
  obtain ⟨k2, r2⟩ := shuffles_exec (inp := inp) swaps
    ((seqs feedS).exec inp (roundsS.exec inp (initS.exec inp s)))
  have e : workS.exec inp s = (seqs (swaps.map shuf)).exec inp
      ((seqs feedS).exec inp (roundsS.exec inp (initS.exec inp s))) :=
    seqs_append feedS (swaps.map shuf) _
  rw [e]
  refine ⟨k2.trans k1, fun j hj i hi => ?_⟩
  rw [r2 _ i hi, swaps_trace j hj i hi]
  exact r1 j hj i hi

end LeanNative.ChaChaProof
