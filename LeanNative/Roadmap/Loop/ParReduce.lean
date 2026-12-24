import LeanNative.Roadmap.Loop.ParSlices

/-!
# Source theorem for reductions

`reduce_par`: for every number `W ≥ 1` of chunks, folding the summaries of the chunks gives the
sequential result. The premise is `Splits`: there is a summary `S i j` for every range, and `join`
of the summaries of two neighbour ranges is the summary of both. An associative `join` with its unit
has it (`Splits.of_assoc`).
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

/-! ## Words in variables -/

/-- Variable `k` of 64 bits. -/
def word (env : Env) (k : Nat) : BitVec 64 := env.get (.i64, k)

/-- The words in variables `a` to `a + r`. -/
def words (env : Env) (a r : Nat) : List (BitVec 64) := (List.range' a r).map (word env)

/-- Variables `a, a+1, ...` with these words. -/
def envOf : Nat → List (BitVec 64) → Env
  | _, [] => []
  | a, w :: ws => ⟨(.i64, a), w⟩ :: envOf (a + 1) ws

theorem words_succ (env : Env) (a r : Nat) :
    words env a (r + 1) = word env a :: words env (a + 1) r := by
  simp only [words, List.range'_succ, List.map_cons]

theorem length_words (env : Env) (a r : Nat) : (words env a r).length = r := by simp [words]

theorem words_add (env : Env) (a m n : Nat) :
    words env a (m + n) = words env a m ++ words env (a + m) n := by
  rw [words, words, words, ← List.map_append]; congr 1
  have := List.range'_append (s := a) (m := m) (n := n) (step := 1)
  rw [Nat.one_mul] at this; exact this.symm

theorem words_congr {e e' : Env} {a r : Nat}
    (h : ∀ k, a ≤ k → k < a + r → e.get (.i64, k) = e'.get (.i64, k)) : words e a r = words e' a r := by
  refine List.map_congr_left fun k hk => ?_
  have := List.mem_range'_1.mp hk
  exact h k this.1 this.2

theorem Env.get_cons_same (v : Var) (b : v.1.Val) (r : Env) : Env.get (⟨v, b⟩ :: r) v = b := by
  simp [Env.get]

theorem envOf_get {env : Env} : ∀ {ws : List (BitVec 64)} {a : Nat}, words env a ws.length = ws →
    ∀ v ∈ i64s a ws.length, env.get v = (envOf a ws).get v := by
  intro ws
  induction ws with
  | nil => intro a _ v hv; simp [i64s] at hv
  | cons w ws ih =>
    intro a h v hv
    rw [List.length_cons, words_succ] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨t, k⟩ := v
    obtain ⟨h3, h4, h5⟩ := mem_i64s.mp hv
    simp only [List.length_cons] at h3 h4 h5
    subst h3
    by_cases e : k = a
    · subst e; exact h1.trans (Env.get_cons_same (.i64, k) w _).symm
    · have ne : ((.i64, a) : Var) ≠ (.i64, k) := fun h => e (congrArg Prod.snd h).symm
      simp only [envOf, Env.get, ne, dite_false]
      exact ih h2 _ (mem_i64s.mpr ⟨rfl, by simp only []; omega, by simp only []; omega⟩)

/-- `v` is none of the variables `a` to `a + r`. -/
def Off (v : Var) (a r : Nat) : Prop := ∀ k, a ≤ k → k < a + r → v ≠ (.i64, k)

theorem Off.of_lt {v : Var} {a r : Nat} (h : v.2 < a) : Off v a r := fun k h1 _ e => by
  subst e; simp only [] at h; omega

theorem setAll_exec (inp : Nat → ByteArray) {D : List Var} : ∀ {es : List (Exp .i64)} {a : Nat}
    (s : St), (∀ e ∈ es, e.within D = true) → (∀ v ∈ D, Off v a es.length) →
    ((setAll a es).exec inp s).bufs = s.bufs ∧ ((setAll a es).exec inp s).ok = s.ok ∧
    (∀ v, Off v a es.length → ((setAll a es).exec inp s).vars.get v = s.vars.get v) ∧
    words ((setAll a es).exec inp s).vars a es.length = es.map (·.eval s.vars) := by
  intro es
  induction es with
  | nil => intro a s _ _; exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
  | cons e es ih =>
    intro a s hD hd
    simp only [List.length_cons] at hd ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih (a := a + 1) (s.setVar (.i64, a) (e.eval s.vars))
      (fun e he => hD e (List.mem_cons_of_mem _ he))
      (fun v hv k h1 h2 => hd v hv k (by omega) (by omega))
    simp only [setAll, Stmt.exec]
    refine ⟨h1, h2, fun v hv => ?_, ?_⟩
    · exact (h3 v fun k h1 h2 => hv k (by omega) (by omega)).trans
        (Env.get_set_ne _ _ (hv a (Nat.le_refl _) (by omega)))
    · rw [words_succ, h4, List.map_cons]
      congr 1
      · refine (h3 _ fun k h1 _ e => ?_).trans (Env.get_set_same s.vars (.i64, a) _)
        have := congrArg Prod.snd e; simp only [] at this; omega
      · refine List.map_congr_left fun e' he' => ?_
        exact e'.within_eval (fun v hv => Env.get_set_ne _ _ (hd v hv a (Nat.le_refl _) (by omega)))
          (hD e' (List.mem_cons_of_mem _ he'))

theorem varsFrom_eval (env : Env) (a r : Nat) : (varsFrom a r).map (·.eval env) = words env a r := by
  simp only [varsFrom, words, List.map_map]; rfl

/-! ## Words in bytes -/

theorem par_readLE_writeLE {n : Nat} : ∀ {b : ByteArray} {o v : Nat}, o + n ≤ b.size →
    readLE (writeLE b o n v) o n = v % 256 ^ n := by
  induction n with
  | zero => intro b o v _; simp [readLE, Nat.mod_one]
  | succ n ih =>
    intro b o v h
    simp only [readLE, writeLE]
    rw [ih (by rw [size_setB]; omega), par_getB_writeLE_out (by rw [size_setB]; omega) (by omega),
      getB_setB _ _ _ _ (by omega), ite_eq_left rfl]
    have : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      simp only [UInt8.toNat_ofNat']; omega
    rw [this, Nat.pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]

-- Eight bytes are not to be unfolded.
attribute [local irreducible] readLE writeLE

/-- `r` words from byte `o` on. -/
def readWords (b : ByteArray) (o : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | r + 1 => BitVec.ofNat 64 (readLE b o 8) :: readWords b (o + 8) r

theorem readWords_congr {a b : ByteArray} : ∀ {r p q : Nat}, Agree a b p q (8 * r) →
    readWords a p r = readWords b q r := by
  intro r
  induction r with
  | zero => intro p q _; rfl
  | succ r ih =>
    intro p q h
    have h1 := h.readLE (n := 8) (e := 0) (by omega)
    simp only [readWords]
    rw [show readLE a p 8 = readLE b q 8 from h1, ih (p := p + 8) (q := q + 8) fun e he => by
      have := h (8 + e) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at this; exact this]

/-- The bytes of a summary. -/
def enc (ws : List (BitVec 64)) : ByteArray :=
  writeWords (zeros (8 * ws.length)) 0 8 (ws.map BitVec.toNat)

theorem size_enc (ws : List (BitVec 64)) : (enc ws).size = 8 * ws.length := by
  rw [enc, size_writeWords, size_zeros]

theorem readWords_writeWords : ∀ {ws : List (BitVec 64)} {b : ByteArray} {o : Nat},
    o + 8 * ws.length ≤ b.size →
    readWords (writeWords b o 8 (ws.map BitVec.toNat)) o ws.length = ws := by
  intro ws
  induction ws with
  | nil => intro b o _; rfl
  | cons w ws ih =>
    intro b o h
    rw [List.length_cons] at h
    simp only [List.map_cons, writeWords, List.length_cons, readWords]
    rw [ih (by rw [size_writeLE]; omega)]
    congr 1
    have : Agree (writeWords (writeLE b o 8 w.toNat) (o + 8) 8 (ws.map BitVec.toNat))
        (writeLE b o 8 w.toNat) o o 8 := fun e he =>
      getB_writeWords_out (by rw [size_writeLE, List.length_map]; omega) (by omega)
    have := this.readLE (n := 8) (e := 0) (by omega)
    simp only [Nat.add_zero] at this
    rw [this, par_readLE_writeLE (by omega), Nat.mod_eq_of_lt (show w.toNat < 256 ^ 8 from w.isLt)]
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt w.isLt)

theorem readWords_enc (ws : List (BitVec 64)) : readWords (enc ws) 0 ws.length = ws :=
  readWords_writeWords (by rw [size_zeros]; omega)

theorem storeAll_exec (inp : Nat → ByteArray) : ∀ {r a off : Nat} (s : St),
    off + 8 * r ≤ (s.bufs.get 0).size → off + 8 * r < 2 ^ 64 →
    ((storeAll a off r).exec inp s).vars = s.vars ∧ ((storeAll a off r).exec inp s).ok = s.ok ∧
    ((storeAll a off r).exec inp s).bufs.get 0 =
      writeWords (s.bufs.get 0) off 8 ((words s.vars a r).map BitVec.toNat) := by
  intro r
  induction r with
  | zero => intro a off s _ _; exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    intro a off s h1 h2
    have eo : ((lit64 off).eval s.vars).toNat = off := by
      rw [lit64_eval]; exact Nat.mod_eq_of_lt (by omega)
    have e8 : IntWidth.i64.byteSize = 8 := rfl
    simp only [storeAll, Stmt.exec, eo, e8]
    rw [ite_eq_left (by omega)]
    have hg : Bufs.get (s.bufs.modify 0 fun a_1 => writeLE a_1 off 8
        ((Exp.var a : Exp .i64).eval s.vars).toNat) 0 =
        writeLE (s.bufs.get 0) off 8 (s.vars.get (.i64, a)).toNat := by
      rw [get_modify _ _ _ _ (lt_of_get_size (by omega)), ite_eq_left rfl]; rfl
    obtain ⟨i1, i2, i3⟩ := ih (a := a + 1) (off := off + 8)
      { s with bufs := s.bufs.modify 0 (fun a_1 => writeLE a_1 off 8
        ((Exp.var a : Exp .i64).eval s.vars).toNat) } (by rw [hg, size_writeLE]; omega) (by omega)
    refine ⟨i1, i2, i3.trans ?_⟩
    rw [hg, words_succ]; rfl

/-! ## Joins -/

namespace Par

variable {P : Par}

/-- `join` as a function on summaries. -/
def joinW (P : Par) (join : List (Exp .i64)) (l r : List (BitVec 64)) : List (BitVec 64) :=
  join.map (·.eval (envOf P.acc (l ++ r)))

/-- The summary of round `i` alone. -/
def value (P : Par) (one : List (Exp .i64)) (xs : List Arg) (i : Nat) : List (BitVec 64) :=
  one.map (·.eval (P.after 0 xs i).vars)

theorem joinS_exec (inp : Nat → ByteArray) {join : List (Exp .i64)} (s : St)
    (hl : join.length = P.width) (hj : ∀ e ∈ join, e.within (i64s P.acc (2 * P.width)) = true) :
    let s' := (P.joinS join).exec inp s
    s'.bufs = s.bufs ∧ s'.ok = s.ok ∧ (∀ v : Var, v.2 < P.acc → s'.vars.get v = s.vars.get v) ∧
    words s'.vars P.acc P.width =
      P.joinW join (words s.vars P.acc P.width) (words s.vars (P.acc + P.width) P.width) := by
  intro s'
  obtain ⟨a1, a2, a3, a4⟩ := setAll_exec inp (es := join) (a := P.acc + 2 * P.width) s hj
    (fun v hv => .of_lt (by have := (mem_i64s.mp hv).2.2; omega))
  have hlen : (varsFrom (P.acc + 2 * P.width) P.width).length = P.width := by simp [varsFrom]
  obtain ⟨b1, b2, b3, b4⟩ := setAll_exec inp (es := varsFrom (P.acc + 2 * P.width) P.width)
    (a := P.acc) (D := i64s (P.acc + 2 * P.width) P.width)
    ((setAll (P.acc + 2 * P.width) join).exec inp s)
    (fun e he => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩))
    (fun v hv k h1 h2 e => by
      have := (mem_i64s.mp hv).2.1
      subst e; simp only [] at this; omega)
  rw [hlen] at b3 b4
  rw [hl] at a3 a4
  refine ⟨b1.trans a1, b2.trans a2, fun v hv => (b3 v (.of_lt hv)).trans (a3 v (.of_lt (by omega))), ?_⟩
  refine b4.trans ?_
  rw [varsFrom_eval, a4, joinW]
  refine List.map_congr_left fun e he => e.within_eval ?_ (hj e he)
  have hw : words s.vars P.acc P.width ++ words s.vars (P.acc + P.width) P.width =
      words s.vars P.acc (2 * P.width) := by rw [Nat.two_mul, words_add]
  rw [hw]
  have := envOf_get (env := s.vars) (ws := words s.vars P.acc (2 * P.width)) (a := P.acc)
    (by rw [length_words])
  rw [length_words] at this
  exact this

theorem width_eq {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) : P.width = u.length := by simp only [width, hk]

/-- What the check says of a reduction. -/
structure RedOk (P : Par) (u : List (BitVec 64)) (one join : List (Exp .i64)) (D : List Var) : Prop where
  count : P.count.within (shared 0 P.params) = true
  flow : P.elem.flow P.idx 0 P.known = some D
  hone : ∀ e ∈ one, e.within D = true
  lone : one.length = P.width
  ljoin : join.length = P.width
  lunit : u.length = P.width
  pos : 0 < P.width
  small : P.width < 2 ^ 20
  hjoin : ∀ e ∈ join, e.within (i64s P.acc (2 * P.width)) = true

theorem indep_reduce {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) : ∃ D, RedOk P u one join D := by
  simp only [indep, hk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hI
  obtain ⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := hI
  have hw := width_eq hk
  split at h2
  · rename_i D hD
    exact ⟨D, h1, hD, List.all_eq_true.mp h2, by omega, by omega, hw.symm, by omega, by omega, h6⟩
  · cases h2

/-- Before round `i` of a reduction over `[l, h)`. -/
structure RInv (P : Par) (u : List (BitVec 64)) (one join : List (Exp .i64)) (xs : List Arg)
    (l : Nat) (o : Bool) (i : Nat) (t : St) : Prop where
  vars : ∀ v ∈ shared 0 P.params, t.vars.get v = (P.vars0 xs).get v
  acc : words t.vars P.acc P.width =
    ((List.range' l (i - l)).map (P.value one xs)).foldl (P.joinW join) u
  buf : t.bufs.get 0 = zeros (8 * P.width)
  ok : t.ok = true ↔ o = true ∧ ∀ j, l ≤ j → j < i → (P.after 0 xs j).ok = true

theorem reduce_step {u : List (BitVec 64)} {one join : List (Exp .i64)} {D : List Var}
    (hR : RedOk P u one join D) {xs : List Arg} {l i : Nat} {o : Bool} (hl : l ≤ i) (hi : i < 2 ^ 64)
    {t : St} (hI : RInv P u one join xs l o i t) :
    RInv P u one join xs l o (i + 1) ((P.foldS one join).exec (inputBuf xs)
      (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))) := by
  have A := elem_step (P := P) (c := ⟨P.idx, 0, i, 0, P.lo, t.vars.get (.i64, P.lo), id⟩)
    ⟨hi, by simp, by simp, fun env off _ => by
      simp only [id, Nat.sub_zero, Nat.add_mod_right]
      exact (Nat.mod_eq_of_lt (BitVec.isLt (off.eval env))).symm⟩
    rfl rfl (xs := xs) hR.flow hI.vars rfl (by simp) (fun e he => by simp at he)
  simp only [shift_id] at A
  generalize hE : P.elem.exec (inputBuf xs) (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i)) = E at A
  have low : ∀ v, v ∈ P.known.F → v ≠ (.i64, P.idx) → E.vars.get v = t.vars.get v :=
    fun v hv hne => (A.sb.vars v hv).trans (setVar_ne _ _ hne)
  have sh : ∀ v ∈ shared 0 P.params, v.2 < P.acc ∧ E.vars.get v = t.vars.get v := fun v hv => by
    have := shared_lt hv
    refine ⟨by simp only [Par.acc, lo] at *; omega, low v (List.mem_append_right _ hv) fun e => ?_⟩
    subst e; simp only [idx, lo] at this; omega
  have wacc : words E.vars P.acc P.width = words t.vars P.acc P.width :=
    words_congr fun k h1 h2 => low _ (List.mem_append_left _ (mem_i64s.mpr
      ⟨rfl, by simp only [Par.acc, lo] at *; omega, by simp only [Par.acc, lo] at *; omega⟩)) fun e => by
        have := congrArg Prod.snd e; simp only [Par.acc, idx] at *; omega
  obtain ⟨b1, b2, b3, b4⟩ := setAll_exec (inputBuf xs) (es := one) (a := P.acc + P.width) E hR.hone
    (fun v hv k h1 h2 e => by
      rw [hR.lone] at h2
      subst e
      rcases (flow_adds P.elem hR.flow).2 _ hv with h | h
      · rcases List.mem_cons.mp h with h | h
        · have := congrArg Prod.snd h; simp only [Par.acc, idx] at *; omega
        · have := shared_lt h; simp only [Par.acc, lo] at *; omega
      · exact h (List.mem_append_left _ (mem_i64s.mpr
          ⟨rfl, by simp only [Par.acc, lo] at *; omega, by simp only [Par.acc, lo] at *; omega⟩)))
  rw [hR.lone] at b3 b4
  generalize hO : (setAll (P.acc + P.width) one).exec (inputBuf xs) E = O at b1 b2 b3 b4
  obtain ⟨c1, c2, c3, c4⟩ := joinS_exec (P := P) (inputBuf xs) O hR.ljoin hR.hjoin
  have hr : (P.foldS one join).exec (inputBuf xs) (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i)) =
      (P.joinS join).exec (inputBuf xs) O := by simp only [foldS, Stmt.exec, hE, hO]
  rw [hr]
  have h0 : i + 1 - l = (i - l) + 1 := by omega
  refine ⟨fun v hv => ?_, ?_, ?_, ?_⟩
  · have := sh v hv
    exact ((c3 v this.1).trans (b3 v (.of_lt (by omega)))).trans (this.2.trans (hI.vars v hv))
  · have e1 : words O.vars P.acc P.width = words t.vars P.acc P.width :=
      (words_congr fun k h1 h2 => b3 _ (.of_lt (by simp only []; omega))).trans wacc
    have e2 : words O.vars (P.acc + P.width) P.width = P.value one xs i := by
      rw [b4]
      exact List.map_congr_left fun e he => (e.within_eval A.sim.vars (hR.hone e he)).symm
    rw [c4, e1, e2, hI.acc, h0, List.range'_1_concat, List.map_append, List.foldl_append,
      show l + (i - l) = i by omega]
    rfl
  · rw [c1, b1, ← hI.buf]
    refine bytes_ext ?_ fun p _ => (A.sb.out p (by simp only []; omega))
    rw [← hE]; exact exec_size _ _ _ _
  · rw [c2, b2, A.sim.ok, Bool.and_eq_true, hI.ok]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j h4 h5 => ?_⟩
      by_cases hj : j = i
      · subst hj; exact h3
      · exact h2 j h4 (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j h4 h5 => h2 j h4 (by omega)⟩, h2 i hl (by omega)⟩

theorem par_loop_inv {f : Nat → St → St} {I : Nat → St → Prop} {l h : Nat}
    (hf : ∀ i t, l ≤ i → i < h → I i t → I (i + 1) (f i t)) :
    ∀ (m i : Nat) (t : St), l ≤ i → i + m = h → I i t → I h (loop f 1 m i t) := by
  intro m
  induction m with
  | zero => intro i t _ hi hI; rw [Nat.add_zero] at hi; subst hi; exact hI
  | succ m ih =>
    intro i t hl hi hI
    exact ih (i + 1) _ (by omega) (by omega) (hf i t hl (by omega) hI)

/-- Any reduction with a loop invariant on its accumulator. -/
theorem redS_run (inp : Nat → ByteArray) {u : List (BitVec 64)} {round : Stmt} {l h : Nat}
    {F : Nat → List (BitVec 64)} {O : Nat → Prop} (Q : St → Prop)
    (hlu : u.length = P.width) (hw : P.width < 2 ^ 20)
    (hh : h < 2 ^ 64) (hlh : l ≤ h) (hF : F l = u) (hO : O l)
    {lo hi : Exp .i64} {t : St} (h1 : (lo.eval t.vars).toNat = l) (h2 : (hi.eval t.vars).toNat = h)
    (h1' : lo.within ((.i64, P.lo) :: (.i64, P.hi) :: shared 0 P.params) = true)
    (h2' : hi.within ((.i64, P.lo) :: (.i64, P.hi) :: shared 0 P.params) = true)
    (hb : t.bufs.get 0 = zeros (8 * P.width)) (ht : t.ok = true)
    (hQ : ∀ s : St, (∀ v : Var, v.2 < P.acc → s.vars.get v = t.vars.get v) → Q s)
    (step : ∀ i s, l ≤ i → i < h → Q s → words s.vars P.acc P.width = F i →
      s.bufs.get 0 = zeros (8 * P.width) → (s.ok = true ↔ O i) →
      let s' := round.exec inp (s.setVar (.i64, P.idx) (BitVec.ofNat 64 i))
      Q s' ∧ words s'.vars P.acc P.width = F (i + 1) ∧ s'.bufs.get 0 = zeros (8 * P.width) ∧
        (s'.ok = true ↔ O (i + 1))) :
    let r := (P.redS u round lo hi).exec inp t
    r.bufs.get 0 = enc (F h) ∧ (r.ok = true ↔ O h) := by
  intro r
  obtain ⟨a1, a2, a3, a4⟩ := setAll_exec inp (es := u.map .lit) (a := P.acc) (D := []) t
    (fun e he => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp he; rfl) (fun v hv => by cases hv)
  have hlm : (u.map (Exp.lit (w := .i64))).length = P.width := (List.length_map _).trans hlu
  rw [hlm] at a3 a4
  generalize hs : (setAll P.acc (u.map .lit)).exec inp t = s0 at a1 a2 a3 a4
  have hacc : ∀ v ∈ ((.i64, P.lo) :: (.i64, P.hi) :: shared 0 P.params : List Var), v.2 < P.acc := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [Par.acc, Par.lo]; omega
    · rcases List.mem_cons.mp hv with rfl | hv
      · simp only [Par.acc, Par.hi]; omega
      · have := shared_lt hv; simp only [Par.acc, Par.lo] at *; omega
  have e0 : ∀ v ∈ ((.i64, P.lo) :: (.i64, P.hi) :: shared 0 P.params : List Var),
      s0.vars.get v = t.vars.get v := fun v hv => a3 v (.of_lt (hacc v hv))
  have e1 : ((lit64 1).eval s0.vars).toNat = 1 := rfl
  have hn : s0.need (decide (1 ≠ 0 ∧ h + 1 ≤ 2 ^ 64)) = s0 := by
    rw [decide_eq_true ⟨by omega, by omega⟩]; exact par_need_true s0
  let I : Nat → St → Prop := fun i s => Q s ∧ words s.vars P.acc P.width = F i ∧
    s.bufs.get 0 = zeros (8 * P.width) ∧ (s.ok = true ↔ O i)
  have R := par_loop_inv (f := fun i t => round.exec inp (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i)))
    (I := I) (l := l) (h := h) (fun i s h3 h4 h5 => step i s h3 h4 h5.1 h5.2.1 h5.2.2.1 h5.2.2.2)
    (h - l) l s0 (Nat.le_refl _) (by omega)
    ⟨hQ s0 fun v hv => a3 v (.of_lt hv), by
      rw [a4, hF]; exact (List.map_map ..).trans (List.map_id' u), by rw [a1]; exact hb,
      ⟨fun _ => hO, fun _ => a2.trans ht⟩⟩
  generalize hL : loop (fun i t => round.exec inp (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))) 1
    (h - l) l s0 = s1 at R
  obtain ⟨_, r1, r2, r3⟩ := R
  have hw1 : words (s1.setVar (.i64, P.idx) (s0.vars.get (.i64, P.idx))).vars P.acc P.width = F h := by
    rw [← r1]
    refine words_congr fun k h1 h2 => setVar_ne _ _ fun e => ?_
    have := congrArg Prod.snd e; simp only [Par.acc, idx] at *; omega
  obtain ⟨c1, c2, c3⟩ := storeAll_exec inp (r := P.width) (a := P.acc) (off := 0)
    (s1.setVar (.i64, P.idx) (s0.vars.get (.i64, P.idx)))
    (by show _ ≤ (s1.bufs.get 0).size; rw [r2, size_zeros]; omega) (by omega)
  have hr : r = (storeAll P.acc 0 P.width).exec inp
      (s1.setVar (.i64, P.idx) (s0.vars.get (.i64, P.idx))) := by
    show Stmt.exec _ _ _ = _
    simp only [redS, Stmt.exec, hs, lo.within_eval e0 h1', hi.within_eval e0 h2', h1, h2, e1,
      par_trip_one, hn, hL]
  rw [hr]
  refine ⟨?_, by rw [c2]; exact r3⟩
  rw [c3, hw1, enc]
  have : (F h).length = P.width := by rw [← r1, length_words]
  rw [this]; congr 1

/-- A run of a reduction over `[a, b)` as a kernel: its bytes and its `ok`. -/
structure Fold (P : Par) (xs : List Arg) (a b : Nat) (ws : List (BitVec 64)) (k : K) (ys : List Arg) :
    Prop where
  res : k.denote ys = .buf (enc ws)
  ok : k.inBounds ys = true ↔ ∀ j, a ≤ j → j < b → (P.after 0 xs j).ok = true

/-- The fold of rounds `[a, b)`. -/
def foldW (P : Par) (u : List (BitVec 64)) (one join : List (Exp .i64)) (xs : List Arg) (a b : Nat) :
    List (BitVec 64) := ((List.range' a (b - a)).map (P.value one xs)).foldl (P.joinW join) u

theorem fold_run {u : List (BitVec 64)} {one join : List (Exp .i64)} {D : List Var}
    (hR : RedOk P u one join D) {xs : List Arg} {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64)
    {lo hi : Exp .i64} {t : St} (h1 : (lo.eval t.vars).toNat = a) (h2 : (hi.eval t.vars).toNat = b)
    (h1' : lo.within ((.i64, P.lo) :: (.i64, P.hi) :: shared 0 P.params) = true)
    (h2' : hi.within ((.i64, P.lo) :: (.i64, P.hi) :: shared 0 P.params) = true)
    (hV : ∀ v ∈ shared 0 P.params, t.vars.get v = (P.vars0 xs).get v)
    (hz : t.bufs.get 0 = zeros (8 * P.width)) (ht : t.ok = true) :
    let r := (P.redS u (P.foldS one join) lo hi).exec (inputBuf xs) t
    r.bufs.get 0 = enc (P.foldW u one join xs a b) ∧
    (r.ok = true ↔ ∀ j, a ≤ j → j < b → (P.after 0 xs j).ok = true) := by
  refine redS_run (P := P) (inputBuf xs) (F := fun i => P.foldW u one join xs a i)
    (O := fun i => ∀ j, a ≤ j → j < i → (P.after 0 xs j).ok = true)
    (fun s => ∀ v ∈ shared 0 P.params, s.vars.get v = (P.vars0 xs).get v)
    hR.lunit hR.small hb hab (by simp [foldW]) (fun j _ _ => by omega) h1 h2 h1' h2' hz ht
    (fun s hs v hv => (hs v (by have := shared_lt hv; simp only [Par.acc, Par.lo] at *; omega)).trans
      (hV v hv))
    (fun i s h3 h4 h5 h6 h7 h8 => ?_)
  have := reduce_step hR (xs := xs) (l := a) (o := true) h3 (by omega) (t := s)
    ⟨h5, h6, h7, h8.trans ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩⟩
  exact ⟨this.vars, this.acc, this.buf, this.ok.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩⟩

theorem size8 {w : Nat} (hw : w < 2 ^ 20) (env : Env) : ((lit64 (8 * w)).eval env).toNat = 8 * w := by
  rw [lit64_eval]; exact Nat.mod_eq_of_lt (by omega)

theorem seq_fold {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) {xs : List Arg}
    (hx : P.shaped xs = true) :
    Fold P xs 0 (P.rounds xs) (P.foldW u one join xs 0 (P.rounds xs)) P.seq xs := by
  obtain ⟨D, hR⟩ := indep_reduce hk hI
  have hn : P.rounds xs < 2 ^ 64 := BitVec.isLt (P.count.eval (P.vars0 xs))
  have hw := hR.small
  have hsq : P.seq = ⟨P.name ++ "__seq", P.params, P.redS u (P.foldS one join) (lit64 0) P.count,
      .into (lit64 (8 * P.width))⟩ := by simp only [seq, hk]
  rw [hsq]
  have hst : K.start ⟨P.name ++ "__seq", P.params, P.redS u (P.foldS one join) (lit64 0) P.count,
      .into (lit64 (8 * P.width))⟩ xs = St.lend ⟨P.vars0 xs, #[], true, 0⟩ 0 (8 * P.width) := by
    simp only [K.start]; rw [size8 hw]; congr 1
    show St.mk _ _ (P.shaped xs) _ = _
    rw [hx]; rfl
  have R := fold_run hR (xs := xs) (Nat.zero_le _) hn (lo := lit64 0) (hi := P.count)
    (t := St.lend ⟨P.vars0 xs, #[], true, 0⟩ 0 (8 * P.width)) rfl rfl rfl
    (by
      have := hR.count
      exact Exp.within_mono (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)) _ this)
    (fun _ _ => rfl) (Bufs.get_put_same _ _ _)
    (by simp only [St.lend, Bool.true_and]; exact decide_eq_true (by omega))
  refine ⟨?_, ?_⟩
  · show Res.buf _ = _
    unfold K.run; rw [hst]; exact congrArg _ R.1
  · unfold K.inBounds K.run; rw [hst]; exact R.2

theorem chunk_fold {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hI : P.indep = true) {xs : List Arg}
    (hx : P.shaped xs = true) {a b : Nat} (hab : a ≤ b) (hb : b ≤ P.rounds xs) :
    Fold P xs a b (P.foldW u one join xs a b) P.chunk (chunkArgs xs a b) := by
  obtain ⟨D, hR⟩ := indep_reduce hk hI
  have hn : P.rounds xs < 2 ^ 64 := BitVec.isLt (P.count.eval (P.vars0 xs))
  have hw := hR.small
  generalize hV : ((P.vars0 xs).set (.i64, P.lo) (BitVec.ofNat 64 a)).set (.i64, P.hi)
    (BitVec.ofNat 64 b) = V
  have ha : V.get (.i64, P.lo) = BitVec.ofNat 64 a := by rw [← hV]; exact chunk_lo _ _ _
  have hb' : V.get (.i64, P.hi) = BitVec.ofNat 64 b := by rw [← hV]; exact chunk_hi _ _ _
  have ea : ((Exp.var P.lo : Exp .i64).eval V).toNat = a := by
    simp only [Exp.eval]; rw [ha]; exact Nat.mod_eq_of_lt (by omega)
  have eb : ((Exp.var P.hi : Exp .i64).eval V).toNat = b := by
    simp only [Exp.eval]; rw [hb']; exact Nat.mod_eq_of_lt (by omega)
  have hsq : P.chunk = ⟨P.name ++ "__chunk", P.params ++ [.word .i64, .word .i64],
      P.redS u (P.foldS one join) (.var P.lo) (.var P.hi), .into (lit64 (8 * P.width))⟩ := by
    simp only [chunk, hk]
  rw [hsq]
  have hst : K.start ⟨P.name ++ "__chunk", P.params ++ [.word .i64, .word .i64],
      P.redS u (P.foldS one join) (.var P.lo) (.var P.hi), .into (lit64 (8 * P.width))⟩
      (chunkArgs xs a b) = St.lend ⟨V, #[], true, 0⟩ 0 (8 * P.width) := by
    simp only [K.start, chunk_vars hx, hV]; rw [size8 hw]
  have R := fold_run hR (xs := xs) hab (by omega) (lo := .var P.lo) (hi := .var P.hi)
    (t := St.lend ⟨V, #[], true, 0⟩ 0 (8 * P.width)) ea eb
    (List.contains_iff_mem.mpr List.mem_cons_self)
    (List.contains_iff_mem.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun v hv => by rw [← hV]; exact chunk_get (shared_lt hv)) (Bufs.get_put_same _ _ _)
    (by simp only [St.lend, Bool.true_and]; exact decide_eq_true (by omega))
  refine ⟨?_, ?_⟩
  · show Res.buf _ = _
    unfold K.run; rw [hst, inputBuf_chunkArgs]; exact congrArg _ R.1
  · unfold K.inBounds K.run; rw [hst, inputBuf_chunkArgs]; exact R.2

end Par

end LeanNative.Loop
