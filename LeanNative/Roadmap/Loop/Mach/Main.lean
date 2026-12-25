import LeanNative.Roadmap.Loop.Mach.StmtProof
import LeanNative.Roadmap.Loop.Main

/-! # The virtual code of a program computes `K.denote` -/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

/-! ## Arguments -/

/-- The argument registers `A`, from number `p` on, and the memory `m` hold the arguments. The upper
bits of a narrow word are open. Byte arrays are readable and not in the writable part; they may
overlap each other. -/
inductive Args (rd wr : BitVec 64 → Prop) (A : Nat → BitVec 64) (m : FlatMem) :
    Nat → List PTy → List Arg → Prop where
  | nil {p} : Args rd wr A m p [] []
  | word {p w v ps xs} (hv : (A p).setWidth w.bits = v) (h : Args rd wr A m (p + 1) ps xs) :
      Args rd wr A m p (.word w :: ps) (.word w v :: xs)
  | bytes {p b ps xs} (hs : A (p + 1) = BitVec.ofNat 64 b.size) (hb : Holds m (A p) b)
      (hr : Span (fun a => rd a ∧ ¬ wr a) (A p) b.size) (h : Args rd wr A m (p + 2) ps xs) :
      Args rd wr A m p (.bytes :: ps) (.bytes b :: xs)

/-- The registers at the start: the arguments, and 0 elsewhere. -/
def initX (A : Nat → BitVec 64) : VR → BitVec 64
  | .arg p => A p
  | _ => 0

variable {rd wr : BitVec 64 → Prop} {A : Nat → BitVec 64} {m : FlatMem}

theorem entry_word {w : IntWidth} (hw : w.bits ≤ 64) (t : VSt) (p : Nat) :
    Rhs.eval t (if w = .i64 then .opd (.reg (.arg p)) else .ext false w (.reg (.arg p))) =
      ((t.x (.arg p)).setWidth w.bits).setWidth 64 := by
  split
  · next h => subst h; simp [Rhs.eval, Opd.eval, IntWidth.bits]
  · rfl

theorem nm_ne_arg (lv : Lv) (w : IntWidth) (i p : Nat) : nm lv w i ≠ .arg p := by simp [nm]

theorem inp_ne_nm (lv : Lv) (w : IntWidth) (i j : Nat) : VR.inp j ≠ nm lv w i := by simp [nm]

theorem upd_inp (f : VR → BitVec 64) (lv : Lv) (w : IntWidth) (i j : Nat) (v : BitVec 64) :
    upd f (nm lv w i) v (.inp j) = f (.inp j) := upd_ne _ _ (inp_ne_nm lv w i j)

theorem upd_arg (f : VR → BitVec 64) (lv : Lv) (w : IntWidth) (i p : Nat) (v : BitVec 64) :
    upd f (nm lv w i) v (.arg p) = f (.arg p) := upd_ne _ _ (nm_ne_arg lv w i p).symm

theorem entry_runs {ps : List PTy} {xs : List Arg} {p : Nat} (h : Args rd wr A m p ps xs) :
    ∀ (j : Nat) (env : Env) (t : VSt), ps.all (fun | .word w => fits w | .bytes => true) = true →
      (∀ q, t.x (.arg q) = A q) → t.m = m → Rel (fun _ => 0) env t →
      ∃ t', Runs rd wr (block (entry j p ps)) t t' ∧ t'.m = m ∧ (∀ q, t'.x (.arg q) = A q) ∧
        Rel (fun _ => 0) (initVars j ps xs env).1 t' ∧
        (∀ i, i < j → t'.x (.inp i) = t.x (.inp i)) ∧
        ∀ i b, xs[i]? = some (.bytes b) → Holds m (t'.x (.inp (j + i))) b ∧
          Span (fun a => rd a ∧ ¬ wr a) (t'.x (.inp (j + i))) b.size := by
  induction h with
  | nil => intro j env t _ ha hm hr; exact ⟨t, .skip, hm, ha, hr, fun _ _ => rfl, by simp⟩
  | @word p w v ps xs hv h ih =>
    intro j env t hf ha hm hr
    simp only [List.all_cons, Bool.and_eq_true, fits, decide_eq_true_eq] at hf
    obtain ⟨t', r, hm', ha', hr', hi, hb⟩ := ih (j + 1) (env.set (.int w, j) v)
      { t with x := upd t.x (nm (fun _ => 0) w j) (v.setWidth 64) } hf.2
      (fun q => by simp only [upd_arg]; exact (ha q)) hm (hr.set w j v)
    refine ⟨t', .seq (.ins ?_) ?_, hm', ha', ?_, fun i hj => (hi i (by omega)).trans
      (upd_ne _ (v.setWidth 64) (inp_ne_nm (fun _ => 0) w j i)), fun i b hx => ?_⟩
    · simp only [Instr.Ok]; split <;> trivial
    · simp only [Instr.exec, entry_word hf.1, ha, hv]; exact r
    · rw [show initVars j (.word w :: ps) (.word w v :: xs) env =
        initVars (j + 1) ps xs (env.set (.int w, j) v) from dite_eq_left rfl]
      exact hr'
    · cases i with
      | zero => simp at hx
      | succ i =>
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact hb i b (by simpa using hx)
  | @bytes p b ps xs hs hh hsp h ih =>
    intro j env t hf ha hm hr
    simp only [List.all_cons, Bool.true_and] at hf
    have hr1 : Rel (fun _ => 0) env { t with x := upd t.x (.inp j) (A p) } :=
      ⟨fun w i hw => (upd_ne _ (A p) (inp_ne_nm (fun _ => 0) w i j).symm).trans (hr.x w i hw), hr.v⟩
    obtain ⟨t', r, hm', ha', hr', hi, hb⟩ := ih (j + 1)
      (env.set (.i64, j) (BitVec.ofNat 64 b.size))
      { t with x := upd (upd t.x (.inp j) (A p)) (nm (fun _ => 0) .i64 j)
                  ((BitVec.ofNat 64 b.size).setWidth 64) } hf
      (fun q => by simp only [upd_arg]; exact ((upd_ne _ (A p) (by simp : VR.arg q ≠ .inp j)).trans (ha q))) hm
      (hr1.set .i64 j (BitVec.ofNat 64 b.size))
    have hp : t'.x (.inp j) = A p := by
      rw [hi j (Nat.lt_succ_self j)]; simp only [upd_inp, upd_same]
    refine ⟨t', .seq (.ins trivial) (.seq (.ins trivial) ?_), hm', ha', hr', fun i hj => ?_,
      fun i b' hx => ?_⟩
    · simp only [Instr.exec, Rhs.eval, Opd.eval_reg, ha]
      rw [upd_ne _ _ (by simp : VR.arg (p + 1) ≠ .inp j), ha, hs]
      rw [BitVec.setWidth_eq] at r
      exact r
    · rw [hi i (by omega)]
      simp only [upd_inp]
      exact upd_ne _ _ (by simp only [ne_eq, VR.inp.injEq]; omega)
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Arg.bytes.injEq] at hx
        subst hx
        rw [Nat.add_zero, hp]; exact ⟨hh, hsp⟩
      | succ i =>
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact hb i b' (by simpa using hx)

theorem vec_zero (k : Nat) : vec k (fun _ => 0) = 0 :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [vec_bit]

theorem upd_self {R α : Type} [DecidableEq R] (f : R → α) (r : R) {v : α} (h : f r = v) : upd f r v = f := by
  funext c; simp only [upd]; split
  · next hc => rw [hc, h]
  · rfl

/-- Registers that hold 0 may be cleared. -/
theorem zero_runs : ∀ (zs : Live VR) (t : VSt),
    (∀ r ∈ zs, (r.1 = false → t.x r.2 = 0) ∧ (r.1 = true → t.v r.2 = 0)) → Runs rd wr (block (zs.map clean)) t t
  | [], _, _ => .skip
  | (f, r) :: zs, t, h => by
    have h0 := h (f, r) (by simp)
    have he : (clean (f, r)).Ok rd wr t ∧ (clean (f, r)).exec t = t := by
      cases f with
      | false => exact ⟨trivial, by simp only [clean, Instr.exec, Rhs.eval, Opd.eval, upd_self _ _ (h0.1 rfl)]⟩
      | true =>
        have hv : vec 64 (fun _ => (0 : BitVec 64).setWidth 64) = 0 := vec_zero 64
        exact ⟨trivial, by simp only [clean, Instr.exec, VRhs.eval, Opd.eval, hv, upd_self _ _ (h0.2 rfl)]⟩
    have h2 := Runs.ins he.1
    rw [he.2] at h2
    exact .seq h2 (zero_runs zs t fun r hr => h r (by simp [hr]))

/-! ## Clearing the buffer -/

theorem getB_write_zero (n : Nat) : ∀ (b : ByteArray) (o j : Nat), o + n ≤ b.size →
    (getB b j = 0 ∨ o ≤ j ∧ j < o + n) → getB (writeLE b o n 0) j = 0 := by
  induction n with
  | zero => intro b o j _ h; rcases h with h | h; exact h; omega
  | succ n ih =>
    intro b o j ho h
    rw [writeLE]
    refine ih _ _ _ (by rw [size_setB]; omega) ?_
    rw [getB_setB _ _ _ _ (by omega)]
    by_cases e : j = o
    · left; rw [ite_eq_left e]; rfl
    · rw [ite_eq_right e]
      rcases h with h | h
      · exact .inl h
      · right; omega

/-- State `s'` differs from `s` in the content of buffer 0 at most. -/
structure Part (x n : Nat) (s s' : St) : Prop where
  ok : s'.ok = true
  size : (s'.bufs.get 0).size = n
  vars : ∀ v, v ≠ (.i64, x) → s'.vars.get v = s.vars.get v

theorem store_exec {inp : Nat → ByteArray} {w : IntWidth} {b o v : Nat} {off : Exp .i64}
    {e : Exp w} {s : St} (ho : (off.eval s.vars).toNat = o) (hv : (e.eval s.vars).toNat = v)
    (hin : o + w.byteSize ≤ (s.bufs.get b).size) : (Stmt.store w b off e).exec inp s =
      { s with bufs := s.bufs.modify b fun a => writeLE a o w.byteSize v } := by
  subst ho hv
  simp only [Stmt.exec, hin, ite_true]

theorem clear_loop {inp : Nat → ByteArray} (x n : Nat) (w : IntWidth) (hn : n < 2 ^ 63) {s0 : St} (hw : 0 < w.byteSize)
    {H : Nat} (hH : H ≤ n) : ∀ k i s, trip i H w.byteSize = k → w.byteSize ∣ H - i →
      Part x n s0 s → (∀ j, j < i → getB (s.bufs.get 0) j = 0) →
      Part x n s0 (loop (fun i t => (Stmt.store w 0 (.var x) (.lit 0)).exec inp
        (t.setVar (.i64, x) (BitVec.ofNat 64 i))) w.byteSize k i s) ∧
      ∀ j, j < H → getB ((loop (fun i t => (Stmt.store w 0 (.var x) (.lit 0)).exec inp
        (t.setVar (.i64, x) (BitVec.ofNat 64 i))) w.byteSize k i s).bufs.get 0) j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i s hk _ hp hz
    refine ⟨hp, fun j hj => hz j ?_⟩
    by_cases h : i < H
    · rw [trip_lt (by omega) h] at hk; omega
    · omega
  | succ k ih =>
    intro i s hk hd hp hz
    have hi : i < H := Decidable.byContradiction fun h => by rw [trip_ge (by omega)] at hk; omega
    have hle := Nat.le_of_dvd (by omega) hd
    rw [trip_lt (by omega) hi] at hk
    have hg : (Exp.eval (s.setVar (.i64, x) (BitVec.ofNat 64 i)).vars (.var x : Exp .i64)) =
        BitVec.ofNat 64 i := setVar_same s (.i64, x) (BitVec.ofNat 64 i)
    have hi' : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
    have hx : (Stmt.store w 0 (.var x) (.lit 0)).exec inp (s.setVar (.i64, x) (BitVec.ofNat 64 i)) =
        { s.setVar (.i64, x) (BitVec.ofNat 64 i) with
          bufs := s.bufs.modify 0 fun a => writeLE a i w.byteSize 0 } := by
      exact store_exec ((congrArg BitVec.toNat hg).trans hi') rfl
        (show _ ≤ (s.bufs.get 0).size by rw [hp.size]; omega)
    have hb : Bufs.get (s.bufs.modify 0 fun a => writeLE a i w.byteSize 0) 0 =
        writeLE (s.bufs.get 0) i w.byteSize 0 := by
      rw [get_modify _ _ _ _ (lt_of_get_size (by rw [hp.size]; omega))]; simp
    simp only [loop]
    refine ih _ _ (by omega) ?_ ?_ ?_
    · rw [show H - (i + w.byteSize) = H - i - w.byteSize by omega]
      exact Nat.dvd_sub hd (Nat.dvd_refl _)
    · rw [hx]
      refine ⟨hp.ok, ?_, fun v hv => (setVar_ne s _ hv).trans (hp.vars v hv)⟩
      simp only [hb, size_writeLE, hp.size]
    · intro j hj
      rw [hx]
      simp only [hb]
      refine getB_write_zero _ _ _ _ (by rw [hp.size]; omega) ?_
      by_cases h : j < i
      · exact .inl (hz j h)
      · right; omega

theorem Exp.eval_congr {e1 e2 : Env} (h : ∀ v, e1.get v = e2.get v) : {w : IntWidth} → (e : Exp w) →
    e.eval e1 = e.eval e2
  | _, .lit _ => rfl
  | _, .var _ => h _
  | _, .bin _ a b => by simp only [Exp.eval, Exp.eval_congr h a, Exp.eval_congr h b]
  | _, .cmp _ a b => by simp only [Exp.eval, Exp.eval_congr h a, Exp.eval_congr h b]; rfl
  | _, .sel c a b => by
    simp only [Exp.eval, Exp.eval_congr h c, Exp.eval_congr h a, Exp.eval_congr h b]
  | _, .conv _ _ a => by simp only [Exp.eval, Exp.eval_congr h a]
  | _, .popcount a => by simp only [Exp.eval, Exp.eval_congr h a]; rfl

theorem clear_for {inp : Nat → ByteArray} (x n : Nat) (w : IntWidth) (hn : n < 2 ^ 63)
    (hw : 0 < w.byteSize) (hw' : w.byteSize ≤ 8) {lo hi step : Exp .i64} {s : St} {L H : Nat}
    (hL : (lo.eval s.vars).toNat = L) (hH : (hi.eval s.vars).toNat = H)
    (hs : (step.eval s.vars).toNat = w.byteSize) (hHn : H ≤ n) (hd : w.byteSize ∣ H - L)
    (hok : s.ok = true) (hz : (s.bufs.get 0).size = n) (h0 : ∀ j, j < L → getB (s.bufs.get 0) j = 0) :
    let s' := (Stmt.for_ x lo hi step (.store w 0 (.var x) (.lit 0))).exec inp s
    s'.ok = true ∧ (s'.bufs.get 0).size = n ∧ (∀ v, s'.vars.get v = s.vars.get v) ∧
      ∀ j, j < H → getB (s'.bufs.get 0) j = 0 := by
  simp only [Stmt.exec, hL, hH, hs]
  obtain ⟨p, z⟩ := clear_loop (inp := inp) x n w hn hw hHn _ L
    (s.need (decide (w.byteSize ≠ 0 ∧ H + w.byteSize ≤ 2 ^ 64))) rfl hd
    (s0 := s) ⟨by simp only [St.need, hok, Bool.true_and, decide_eq_true_eq]; omega, hz,
      fun _ _ => rfl⟩ h0
  refine ⟨p.ok, p.size, fun v => ?_, z⟩
  by_cases hv : v = (.i64, x)
  · subst hv; exact setVar_same _ _ _
  · exact (setVar_ne _ _ hv).trans (p.vars v hv)

theorem and_words (x : BitVec 64) : (x &&& BitVec.ofInt 64 (-8)).toNat = x.toNat / 8 * 8 := by
  have hc : ∀ i : Fin 64, (BitVec.ofInt 64 (-8)).getLsbD i = !decide (i.val < 3) := by decide
  have h : x &&& BitVec.ofInt 64 (-8) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hc ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h3 : i < 3
    · simp [h3]
    · simp [h3, hi, show 3 + (i - 3) = i by omega]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt
  omega

theorem clear_exec {inp : Nat → ByteArray} {size : Exp .i64} {s : St} {n : Nat}
    (hs : (size.eval s.vars).toNat = n) (hn : n < 2 ^ 63) (hok : s.ok = true)
    (hz : (s.bufs.get 0).size = n) (x : Nat) :
    ((clear x size).exec inp s).ok = true ∧ (((clear x size).exec inp s).bufs.get 0).size = n ∧
      (∀ v, ((clear x size).exec inp s).vars.get v = s.vars.get v) ∧
      ∀ j, j < n → getB (((clear x size).exec inp s).bufs.get 0) j = 0 := by
  have words : ∀ env, (size.eval env).toNat = n →
      (Exp.eval env (.bin .and_ size (.lit (BitVec.ofInt 64 (-8))) : Exp .i64)).toNat = n / 8 * 8 :=
    fun env h => (and_words (size.eval env)).trans (congrArg (· / 8 * 8) h)
  obtain ⟨o1, z1, v1, c1⟩ := clear_for (inp := inp) x n .i64 hn (by decide) (by decide)
    (lo := .lit 0) (hi := .bin .and_ size (.lit (BitVec.ofInt 64 (-8)))) (step := .lit 8) (s := s)
    (L := 0) rfl (words _ hs) rfl (Nat.div_mul_le_self n 8) (Nat.dvd_mul_left 8 (n / 8)) hok hz
    (by intro j hj; omega)
  have e1 := fun {w : IntWidth} (e : Exp w) => Exp.eval_congr v1 e
  obtain ⟨o2, z2, v2, c2⟩ := clear_for (inp := inp) x n .i8 hn (by decide) (by decide)
    (lo := .bin .and_ size (.lit (BitVec.ofInt 64 (-8)))) (hi := size) (step := .lit 1)
    (words _ ((congrArg BitVec.toNat (e1 size)).trans hs))
    ((congrArg BitVec.toNat (e1 size)).trans hs) rfl (Nat.le_refl n) (Nat.one_dvd _) o1 z1 c1
  exact ⟨o2, z2, fun v => (v2 v).trans (v1 v), c2⟩

/-! ## Programs -/

/-- The register `r` and the memory `m` give the result: a word, zero-extended, or a buffer at the
pointer `q` that the caller has passed. -/
def Result (q : BitVec 64) (r : BitVec 64) (m : FlatMem) : Res → Prop
  | .word _ v => r = v.setWidth 64
  | .buf b => r = q ∧ Holds m q b

theorem inputs_sim {xs : List Arg} {t : VSt} {bufs : Bufs}
    (hb : ∀ i b, xs[i]? = some (.bytes b) → Holds t.m (t.x (.inp (0 + i))) b ∧
      Span (fun a => rd a ∧ ¬ wr a) (t.x (.inp (0 + i))) b.size)
    (h1 : Holds t.m (t.x .out) (bufs.get 0)) (h2 : Span wr (t.x .out) (bufs.get 0).size)
    (h3 : (bufs.get 0).size ≤ 2 ^ 64) : MemSim rd wr (inputBuf xs) bufs t := by
  have key : ∀ i, Holds t.m (t.x (.inp i)) (inputBuf xs i) ∧
      Span (fun a => rd a ∧ ¬ wr a) (t.x (.inp i)) (inputBuf xs i).size := by
    intro i
    unfold inputBuf
    split
    · next b h => simpa using hb i b h
    · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2, h1, h2, h3⟩

/-- The bytes of memory from `p` on. -/
def bytesAt (m : FlatMem) (p : BitVec 64) (n : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => UInt8.ofBitVec (m (p + BitVec.ofNat 64 i))⟩

theorem size_bytesAt (m : FlatMem) (p : BitVec 64) (n : Nat) : (bytesAt m p n).size = n :=
  Array.size_ofFn

theorem holds_bytesAt (m : FlatMem) (p : BitVec 64) (n : Nat) : Holds m p (bytesAt m p n) := by
  intro i hi
  have h : getB (bytesAt m p n) i = UInt8.ofBitVec (m (p + BitVec.ofNat 64 i)) := by
    unfold getB; rw [dite_eq_left hi]; exact Array.getElem_ofFn _
  rw [h]

theorem rep_zero (n : Nat) (w : IntWidth) : rep (Vector.replicate n 0#w.bits) = 0 := by
  have h : ∀ i, ((Vector.replicate n 0#w.bits).toArray.getD i 0).signExtend (128 / n) = 0 := by
    intro i
    have h0 : (Vector.replicate n 0#w.bits).toArray.getD i 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?, Vector.toArray_replicate, Array.getElem?_replicate]
      split <;> rfl
    rw [h0]; simp [BitVec.signExtend]
  simp only [rep, h]
  exact vec_zero _

theorem comp_runs {k : K} (hk : sup k = true) {xs : List Arg} (zs : Live VR)
    (hz : ∀ r ∈ zs, ∀ p, r ≠ (false, .arg p)) (hb : k.inBounds xs = true)
    (ha : Args rd wr A m 0 k.params xs)
    (ho : Span wr (A (argCount k.params)) (k.outSize xs).toNat) :
    ∃ t', Runs rd wr (comp zs k) ⟨initX A, fun _ => 0, m⟩ t' ∧
      Result (A (argCount k.params)) (t'.x .res) t'.m (k.denote xs) := by
  simp only [sup, Bool.and_eq_true] at hk
  obtain ⟨⟨hp, hs⟩, hout⟩ := hk
  have r0 := zero_runs (rd := rd) (wr := wr) zs ⟨initX A, fun _ => 0, m⟩ fun r hr => by
    obtain ⟨f, r⟩ := r
    refine ⟨fun h => ?_, fun _ => rfl⟩
    cases h
    cases r with
    | arg p => exact absurd rfl (hz _ hr p)
    | _ => rfl
  obtain ⟨t, r1, hm, hA, hr, _, hi⟩ := entry_runs ha 0 [] ⟨initX A, fun _ => 0, m⟩ hp (fun _ => rfl) rfl
    ⟨fun w i _ => by simp [initX, nm, Env.get, Ty.zero], fun n w i => (rep_zero n w).symm⟩
  have hl : ∀ i, (fun _ => 0 : Lv) i ≤ 0 := fun _ => Nat.le_refl _
  have hb' := (exec_later (inputBuf xs) k.body (k.start xs)).1 hb
  subst hm
  cases ho' : k.out with
  | buf size => rw [ho'] at hout; simp at hout
  | word w e =>
    rw [ho'] at hout
    have hst : k.start xs = 
        { vars := (initVars 0 k.params xs []).1
          ok := (initVars 0 k.params xs []).2 } := by simp only [K.start, ho']
    obtain ⟨u, r2, hr2, hm2, _⟩ := compStmt_sound k.body hs (fun _ => 0) 0 hl (k.start xs) t
      (by rw [hst]; exact hr)
      (inputs_sim hi (by rw [hst]; exact fun _ h => absurd h (Nat.not_lt_zero _))
        (by rw [hst]; exact fun _ h => absurd h (Nat.not_lt_zero _)) (by rw [hst]; exact Nat.zero_le _)) hb
    obtain ⟨g, _⟩ := compExp_spec _ _ e hout 0 u hr2
    simp only [comp, ho', K.denote]
    refine ⟨_, .seq (Runs.block _ _ _ _ _ r0 r1) (.seq r2 (runs_append (pure_runs _ u g.pure)
      (runs_one (Val.rhs_ok _ _)))), ?_⟩
    simp only [Result, Instr.exec, upd_same, Val.rhs_eval, g.val]; rfl
  | into size =>
    rw [ho'] at hout
    have hsz : k.outSize xs = size.eval (initVars 0 k.params xs []).1 := by
      simp only [K.outSize, ho']; rfl
    have hst : k.start xs = St.lend 
        { vars := (initVars 0 k.params xs []).1
          ok := (initVars 0 k.params xs []).2 } 0 (k.outSize xs).toNat := by
      simp only [K.start, ho', hsz]; rfl
    generalize hn : (k.outSize xs).toNat = n at ho hst
    have hn' : n < 2 ^ 63 := by
      rw [hst] at hb'
      simp only [St.lend, Bool.and_eq_true, decide_eq_true_eq] at hb'; exact hb'.2
    -- the pointer of the buffer
    have r1' := runs_append r1 (runs_one (rd := rd) (wr := wr)
      (i := .set .out (.opd (.reg (.arg (argCount k.params))))) trivial)
    have hout' : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).x .out =
        A (argCount k.params) := by simp only [Instr.exec, upd_same, Rhs.eval, Opd.eval_reg, hA]
    have hfr : ∀ r, r ≠ VR.out →
        (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).x r = t.x r :=
      fun r h => upd_ne _ _ h
    have hmem : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).m = t.m := rfl
    have hvec : (Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params)))))).v = t.v := rfl
    generalize Instr.exec t (.set .out (.opd (.reg (.arg (argCount k.params))))) = t1 at *
    -- clearing it
    let s0 : St :=
      { vars := (initVars 0 k.params xs []).1
        bufs := Bufs.put #[] 0 (bytesAt t.m (A (argCount k.params)) n) }
    have hg0 : s0.bufs.get 0 = bytesAt t.m (A (argCount k.params)) n := Bufs.get_put_same _ _ _
    have hs0 : (s0.bufs.get 0).size = n := by rw [hg0]; exact size_bytesAt _ _ _
    obtain ⟨c1, c2, c3, c4⟩ := clear_exec (inp := inputBuf xs) (size := size) (s := s0)
      (by rw [← hn, hsz]; rfl) hn' rfl hs0 0
    have hsup : stmtSup (clear 0 size) = true := by
      have : expSup size = true := hout
      simp [clear, stmtSup, expSup, this, fits, IntWidth.bits]
    obtain ⟨u, r2, hr2, hm2, k2⟩ := compStmt_sound (clear 0 size) hsup (fun _ => 0) 0 hl s0 t1
      ⟨fun w i hw => (hfr _ (by simp [nm])).trans (hr.x w i hw), fun n w i => (congrFun hvec _).trans (hr.v n w i)⟩
      (inputs_sim (fun i b h => by rw [hmem, hfr _ (by simp)]; exact hi i b h)
        (by rw [hmem, hout', hg0]; exact holds_bytesAt _ _ _) (by rw [hout', hs0]; exact ho)
        (by rw [hs0]; omega)) c1
    -- the body
    have hz0 : (k.start xs).bufs.get 0 = zeros n := by rw [hst]; exact Bufs.get_put_same _ _ _
    obtain ⟨w, r3, _, hm3, k3⟩ := compStmt_sound k.body hs (fun _ => 0) 0 hl (k.start xs) u
      ⟨fun w i hw => (hr2.x w i hw).trans (congrArg (BitVec.setWidth 64) (by rw [c3, hst]; rfl)),
        fun n w i => (hr2.v n w i).trans (congrArg rep (by rw [c3, hst]; rfl))⟩
      ⟨hm2.bytes, hm2.readable, by
        rw [hz0]; intro i hi
        rw [size_zeros] at hi
        rw [getB_zeros, hm2.out i (by rw [c2]; exact hi), c4 i hi], by
        rw [hz0, size_zeros, ← c2]; exact hm2.outWr, by rw [hz0, size_zeros]; omega⟩ hb
    have hw : w.x .out = A (argCount k.params) :=
      ((k3 _ (not_own_out _ _)).trans (k2 _ (not_own_out _ _))).trans hout'
    simp only [comp, ho', K.denote]
    refine ⟨_, .seq (Runs.block _ _ _ _ _ r0 r1') (.seq (.seq r2 r3) (.ins trivial)), ?_⟩
    simp only [Result, Instr.exec, upd_same, Rhs.eval, Opd.eval_reg]
    exact ⟨hw, hw ▸ hm3.out⟩

end LeanNative.Loop.Mach
