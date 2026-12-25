import LeanNative.Roadmap.Loop.Mach.VecBytes

/-! # The code of a statement does what the statement does -/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

/-! ## Bytes -/

/-- The bytes of `b` are in memory at `p`. -/
def Holds (m : FlatMem) (p : BitVec 64) (b : ByteArray) : Prop :=
  ∀ i, i < b.size → m (p + BitVec.ofNat 64 i) = (getB b i).toBitVec

theorem add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem add_ofNat_inj {p : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b) : a = b := by
  have h2 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := BitVec.add_right_inj p |>.mp h
  have h3 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_ofNat] at h3
  omega

theorem Holds.read {m : FlatMem} {p : BitVec 64} {b : ByteArray} (h : Holds m p b) (n : Nat) :
    ∀ o, o + n ≤ b.size → rdN m (p + BitVec.ofNat 64 o) n = readLE b o n := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro o ho
    rw [rdN, readLE, h o (by omega), show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_ofNat,
      ih (o + 1) (by omega)]
    rfl

theorem Holds.write (n : Nat) : ∀ {m : FlatMem} {p : BitVec 64} {b : ByteArray} (o v : Nat),
    Holds m p b → b.size ≤ 2 ^ 64 → o + n ≤ b.size →
      Holds (wrN m (p + BitVec.ofNat 64 o) n v) p (writeLE b o n v) := by
  induction n with
  | zero => intro m p b o v h _ _; exact h
  | succ n ih =>
    intro m p b o v h hs ho
    rw [wrN, writeLE, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_ofNat]
    refine ih (o + 1) (v / 256) ?_ (by rwa [size_setB]) (by rw [size_setB]; omega)
    intro i hi
    rw [size_setB] at hi
    rw [getB_setB _ _ _ _ (by omega)]
    by_cases e : i = o
    · subst e
      rw [upd_same, ite_eq_left rfl]
      apply BitVec.eq_of_toNat_eq
      simp
    · rw [ite_eq_right e, upd_ne, h i hi]
      exact fun e' => e (add_ofNat_inj (by omega) (by omega) e')

/-! ## The relation -/

/-- Inputs and output buffer in memory. An input may lie anywhere outside the writable part. -/
structure MemSim (rd wr : BitVec 64 → Prop) (inp : Nat → ByteArray) (bufs : Bufs) (t : VSt) : Prop where
  bytes : ∀ j, Holds t.m (t.x (.inp j)) (inp j)
  readable : ∀ j, Span (fun a => rd a ∧ ¬ wr a) (t.x (.inp j)) (inp j).size
  out : Holds t.m (t.x .out) (bufs.get 0)
  outWr : Span wr (t.x .out) (bufs.get 0).size
  outSize : (bufs.get 0).size ≤ 2 ^ 64

/-- The names that code at level `l` may change. -/
inductive Own (lv : Lv) (l : Nat) : VR → Prop where
  | tmp (n : Nat) : Own lv l (.tmp n)
  | cur (w : IntWidth) (i : Nat) : Own lv l (nm lv w i)
  | var {l' : Nat} (w : IntWidth) (i : Nat) (h : l < l') : Own lv l (.var l' w i)
  | ctl {l' : Nat} (k : Nat) (h : l < l') : Own lv l (.ctl l' k)

def Keep (lv : Lv) (l : Nat) (t t' : VSt) : Prop := ∀ r, ¬ Own lv l r → t'.x r = t.x r

theorem Keep.trans {lv : Lv} {l : Nat} {t t' t'' : VSt} (h : Keep lv l t t') (h' : Keep lv l t' t'') :
    Keep lv l t t'' := fun r hr => (h' r hr).trans (h r hr)

theorem Keep.tmp {lv : Lv} {l n : Nat} {t t' : VSt} (h : Tmp n t t') : Keep lv l t t' :=
  fun r hr => h.x r fun k _ e => hr (e ▸ .tmp k)

theorem Keep.vtmp {lv : Lv} {l k : Nat} {t t' : VSt} (h : VTmp k t t') : Keep lv l t t' :=
  fun r hr => h.x r fun j e => hr (e ▸ .tmp j)

theorem Keep.set {lv : Lv} {l : Nat} {r : VR} (h : Own lv l r) (t : VSt) (v : BitVec 64) :
    Keep lv l t { t with x := upd t.x r v } := fun _ hr => upd_ne _ _ fun e => hr (e ▸ h)

theorem not_own_inp (lv : Lv) (l j : Nat) : ¬ Own lv l (.inp j) := by
  intro h; generalize e : VR.inp j = r at h; cases h <;> simp [nm] at e

theorem not_own_out (lv : Lv) (l : Nat) : ¬ Own lv l .out := by
  intro h; generalize e : VR.out = r at h; cases h <;> simp [nm] at e

variable {rd wr : BitVec 64 → Prop} {inp : Nat → ByteArray}

theorem MemSim.regs {bufs : Bufs} {t t' : VSt} (h : MemSim rd wr inp bufs t) (hm : t'.m = t.m)
    (hi : ∀ j, t'.x (.inp j) = t.x (.inp j)) (ho : t'.x .out = t.x .out) :
    MemSim rd wr inp bufs t' :=
  ⟨fun j => by rw [hm, hi]; exact h.bytes j, fun j => by rw [hi]; exact h.readable j,
    by rw [hm, ho]; exact h.out, by rw [ho]; exact h.outWr, h.outSize⟩

theorem MemSim.keep {bufs : Bufs} {t t' : VSt} {lv : Lv} {l : Nat} (h : MemSim rd wr inp bufs t)
    (hm : t'.m = t.m) (hk : Keep lv l t t') : MemSim rd wr inp bufs t' :=
  h.regs hm (fun j => hk _ (not_own_inp lv l j)) (hk _ (not_own_out lv l))

theorem nm_inj {lv : Lv} {w w' : IntWidth} {i i' : Nat} (h : nm lv w i = nm lv w' i') :
    w = w' ∧ i = i' := by
  simp only [nm, VR.var.injEq] at h; exact h.2

theorem Rel.set {lv : Lv} {env : Env} {t : VSt} (h : Rel lv env t) (w : IntWidth) (x : Nat)
    (v : BitVec w.bits) :
    Rel lv (env.set (.int w, x) v) { t with x := upd t.x (nm lv w x) (v.setWidth 64) } := by
  refine ⟨fun w' i hw => ?_, fun n w' i => (h.v n w' i).trans
    (congrArg rep (Env.get_set_ne env (v := (.int w, x)) v (by simp)).symm)⟩
  by_cases e : w' = w ∧ i = x
  · obtain ⟨rfl, rfl⟩ := e
    simp only [upd_same]
    exact congrArg (BitVec.setWidth 64) (Env.get_set_same env (.int w', i) v).symm
  · have h1 : nm lv w' i ≠ nm lv w x := fun h => e (nm_inj h)
    have h2 : ((Ty.int w', i) : Var) ≠ (.int w, x) := by
      intro h; simp only [Prod.mk.injEq, Ty.int.injEq] at h; exact e h
    simp only [upd_ne _ _ h1]
    rw [h.x w' i hw]
    exact congrArg (BitVec.setWidth 64) (Env.get_set_ne env (v := (.int w, x)) v h2).symm

theorem Rel.vset {lv : Lv} {env : Env} {t : VSt} (h : Rel lv env t) (n : Nat) (w : IntWidth) (x : Nat)
    (v : Vector (BitVec w.bits) n) :
    Rel lv (env.set (.vec n w, x) v) { t with v := upd t.v (.vec n w x) (rep v) } := by
  refine ⟨fun w' i hw => (h.x w' i hw).trans
    (congrArg (BitVec.setWidth 64) (Env.get_set_ne env (v := (.vec n w, x)) v (by simp)).symm),
    fun n' w' i => ?_⟩
  by_cases e : n' = n ∧ w' = w ∧ i = x
  · obtain ⟨rfl, rfl, rfl⟩ := e
    simp only [upd_same]
    exact congrArg rep (Env.get_set_same env (.vec n' w', i) v).symm
  · have h1 : VR.vec n' w' i ≠ .vec n w x := fun h => e (by simpa using h)
    have h2 : ((Ty.vec n' w', i) : Var) ≠ (.vec n w, x) := fun h => e (by simpa [and_assoc] using h)
    simp only [upd_ne _ _ h1]
    exact (h.v n' w' i).trans (congrArg rep (Env.get_set_ne env (v := (.vec n w, x)) v h2).symm)

/-- What is proved of a statement and its code. -/
def Sound (rd wr : BitVec 64 → Prop) (inp : Nat → ByteArray) (c : Stmt) : Prop :=
  ∀ (lv : Lv) (l : Nat), (∀ i, lv i ≤ l) → ∀ (s : St) (t : VSt), Rel lv s.vars t →
    MemSim rd wr inp s.bufs t → (c.exec inp s).ok = true →
      ∃ t', Runs rd wr (compStmt lv l c) t t' ∧ Rel lv (c.exec inp s).vars t' ∧
        MemSim rd wr inp (c.exec inp s).bufs t' ∧ Keep lv l t t'

theorem runs_append {is js : List VInstr} {s t u : VSt} (h : Runs rd wr (block is) s t)
    (h' : Runs rd wr (block js) t u) : Runs rd wr (block (is ++ js)) s u := Runs.block is js _ _ _ h h'

theorem runs_one {i : VInstr} {s : VSt} (h : i.Ok rd wr s) : Runs rd wr (block [i]) s (i.exec s) :=
  .seq (.ins h) .skip

theorem sound_set (w : IntWidth) (x : Nat) (e : Exp w) (h : expSup e = true) :
    Sound rd wr inp (.set w x e) := by
  intro lv l _ s t hr hm _
  obtain ⟨g, _⟩ := compExp_spec lv s.vars e h 0 t hr
  have ht := g.tmp
  have hw := (hr.tmp ht).set w x (e.eval s.vars)
  refine ⟨_, runs_append (pure_runs _ t g.pure) (runs_one (Val.rhs_ok _ _)), ?_, ?_, ?_⟩
  · show Rel lv (s.vars.set (.int w, x) (e.eval s.vars)) _
    simpa only [Instr.exec, Val.rhs_eval, g.val] using hw
  · exact (hm.keep ht.m (Keep.tmp (lv := lv) (l := l) ht)).keep rfl
      (Keep.set (l := l) (.cur w x) _ _)
  · exact (Keep.tmp ht).trans (Keep.set (.cur w x) _ _)

theorem bytes_bits {w : IntWidth} (h : w ≠ .i1) : w.bits = 8 * w.byteSize := by
  cases w <;> first | rfl | exact absurd rfl h

theorem Span.sub {p q : BitVec 64 → Prop} {a : BitVec 64} {n o k : Nat} (h : Span p a n)
    (hp : ∀ x, p x → q x) (hk : o + k ≤ n) : Span q (a + BitVec.ofNat 64 o) k := by
  intro i hi
  rw [add_ofNat]
  exact hp _ (h _ (by omega))

/-- What an offset is worth. -/
theorem off_eval {o : BitVec IntWidth.i64.bits} {x : BitVec 64} (h : x = o.setWidth 64) :
    x = BitVec.ofNat 64 o.toNat := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp

theorem MemSim.src {s : St} {t : VSt} (h : MemSim rd wr inp s.bufs t) {src : Src} (hs : srcSup src = true) :
    Holds t.m (t.x (ptr src)) (src.get inp s) ∧
      Span (fun a => rd a ∨ wr a) (t.x (ptr src)) (src.get inp s).size := by
  cases src with
  | inp j => exact ⟨h.bytes j, fun i hi => .inl (h.readable j i hi).1⟩
  | priv b =>
    obtain rfl : b = 0 := by simpa [srcSup] using hs
    exact ⟨h.out, fun i hi => .inr (h.outWr i hi)⟩

theorem sound_load (w : IntWidth) (x : Nat) (src : Src) (off : Exp .i64) (h1 : w ≠ .i1)
    (hf : w.bits ≤ 64) (hs : srcSup src = true) (h : expSup off = true) :
    Sound rd wr inp (.load w x src off) := by
  intro lv l _ s t hr hm hok
  obtain ⟨g, _⟩ := compOpd_spec lv s.vars off h 0 t hr
  have ht := g.tmp
  simp only [Stmt.exec, St.setVar, St.need, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hin := hok.2
  have hm' := hm.keep ht.m (Keep.tmp (lv := lv) (l := l) ht)
  have he := off_eval g.val
  have key := hm'.src hs
  have hv : (Rhs.load w (ptr src) (compOpd lv off 0).2).eval (execL t (compOpd lv off 0).1) =
      (BitVec.ofNat w.bits (readLE (src.get inp s) (off.eval s.vars).toNat w.byteSize)).setWidth 64 := by
    simp only [Rhs.eval]
    rw [he, key.1.read _ _ hin]
    have h2 := readLE_lt (src.get inp s) w.byteSize (off.eval s.vars).toNat
    rw [← bytes_bits h1] at h2
    apply BitVec.eq_of_toNat_eq
    rw [zext_toNat hf, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hf))]
  have hw := (hr.tmp ht).set w x
    (BitVec.ofNat w.bits (readLE (src.get inp s) (off.eval s.vars).toNat w.byteSize))
  have hc : compStmt lv l (.load w x src off) = block ((compOpd lv off 0).1 ++
      [.set (nm lv w x) (.load w (ptr src) (compOpd lv off 0).2)]) := rfl
  rw [hc]
  refine ⟨_, runs_append (pure_runs _ t g.pure) (runs_one ?_), ?_, ?_, ?_⟩
  · show Span (fun a => rd a ∨ wr a) (MSt.x _ (ptr src) + Opd.eval _ (compOpd lv off 0).2) _
    rw [he]
    exact key.2.sub (fun _ h => h) hin
  · show Rel lv (s.vars.set (.int w, x) _) _
    simpa only [Instr.exec, hv] using hw
  · exact hm'.keep rfl (Keep.set (l := l) (.cur w x) _ _)
  · exact (Keep.tmp ht).trans (Keep.set (.cur w x) _ _)

theorem MemSim.store {bufs : Bufs} {t : VSt} (h : MemSim rd wr inp bufs t) {o n : Nat} (v : Nat)
    (hn : 0 < n) (ho : o + n ≤ (bufs.get 0).size) :
    MemSim rd wr inp (bufs.modify 0 fun a => writeLE a o n v)
      { t with m := wrN t.m (t.x .out + BitVec.ofNat 64 o) n v } := by
  have hg : Bufs.get (bufs.modify 0 fun a => writeLE a o n v) 0 = writeLE (bufs.get 0) o n v := by
    rw [get_modify _ _ _ _ (lt_of_get_size (by omega))]; simp
  have hs := h.outWr.sub (q := wr) (fun _ h => h) ho
  refine ⟨fun j i hi => ?_, h.readable, ?_, ?_, ?_⟩
  · exact (wrN_other wr _ _ _ _ _ hs (h.readable j i hi).2).trans (h.bytes j i hi)
  · rw [hg]; exact h.out.write n o v h.outSize ho
  · rw [hg, size_writeLE]; exact h.outWr
  · rw [hg, size_writeLE]; exact h.outSize

theorem sound_store (w : IntWidth) (off : Exp .i64) (e : Exp w) (h : expSup off = true)
    (h' : expSup e = true) : Sound rd wr inp (.store w 0 off e) := by
  intro lv l _ s t hr hm hok
  obtain ⟨g, lo⟩ := compOpd_spec lv s.vars off h 0 t hr
  obtain ⟨g', _⟩ := compOpd_spec lv s.vars e h' 1 _ (hr.tmp g.tmp)
  obtain ⟨hp, eo, ee⟩ := g.pair lo (Nat.le_refl _) g'
  have ht := pure_tmp _ t hp
  have hm' := hm.keep ht.m (Keep.tmp (lv := lv) (l := l) ht)
  have he := off_eval eo
  by_cases hin : (off.eval s.vars).toNat + w.byteSize ≤ (s.bufs.get 0).size
  · have hx : (Stmt.store w 0 off e).exec inp s = { s with
        bufs := s.bufs.modify 0 fun a => writeLE a (off.eval s.vars).toNat w.byteSize (e.eval s.vars).toNat } := by
      simp only [Stmt.exec, hin, ite_true]
    have hst := hm'.store (e.eval s.vars).toNat (by cases w <;> decide) hin
    rw [hx]
    have hc : compStmt lv l (.store w 0 off e) = block (((compOpd lv off 0).1 ++ (compOpd lv e 1).1) ++
        [.store w .out (compOpd lv off 0).2 (compOpd lv e 1).2]) := by
      rw [List.append_assoc]; rfl
    rw [hc]
    have hi : Instr.Ok rd wr (execL t ((compOpd lv off 0).1 ++ (compOpd lv e 1).1))
        (.store w .out (compOpd lv off 0).2 (compOpd lv e 1).2) := by
      simp only [Instr.Ok]
      rw [he]
      exact hm'.outWr.sub (fun _ h => h) hin
    refine ⟨_, runs_append (pure_runs _ t hp) (runs_one hi), ?_⟩
    simp only [Instr.exec]
    rw [he, ee, zext_toNat (expSup_fits e h')]
    exact ⟨⟨(hr.tmp ht).x, (hr.tmp ht).v⟩, hst, fun r hr => Keep.tmp (lv := lv) ht r hr⟩
  · simp only [Stmt.exec, hin, ite_false, St.need, Bool.and_false, Bool.false_eq_true] at hok

/-! ## Vectors -/

theorem sound_vset (n : Nat) (w : IntWidth) (x : Nat) (e : VExp n w) (h : vexpSup e = true) :
    Sound rd wr inp (.vset n w x e) := by
  intro lv l _ s t hr hm _
  have g := compVExp_spec lv s.vars e h 0 t hr
  refine ⟨_, runs_append (vpure_runs _ t g.pure) (runs_one trivial), ?_, ?_, ?_⟩
  · show Rel lv (s.vars.set (.vec n w, x) (e.eval s.vars)) _
    simpa only [Instr.exec, VRhs.eval, g.val] using (hr.vtmp g.tmp).vset n w x (e.eval s.vars)
  · exact (hm.keep g.tmp.m (Keep.vtmp (lv := lv) (l := l) g.tmp)).keep (lv := lv) (l := l) rfl fun _ _ => rfl
  · exact (Keep.vtmp g.tmp).trans fun _ _ => rfl

theorem sound_lane (n : Nat) (w : IntWidth) (x : Nat) (e : VExp n w) (i : Nat) (h1 : wide n w = true)
    (hi : i < n) (h : vexpSup e = true) : Sound rd wr inp (.lane n w x e i) := by
  intro lv l _ s t hr hm _
  have g := compVExp_spec lv s.vars e h 0 t hr
  have hv : (Rhs.lane (128 / n) i (compVExp lv e 0).2).eval (execL t (compVExp lv e 0).1) =
      ((e.eval s.vars).toArray.getD i 0).setWidth 64 := by
    simp only [Rhs.eval, g.val]
    rw [rep, laneAt_vec _ (lane_fits (shape_lanes (vexpSup_shape e h)) hi)]
    rcases wide_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact congrArg _ (BitVec.signExtend_eq _)
  refine ⟨_, runs_append (vpure_runs _ t g.pure) (runs_one trivial), ?_, ?_, ?_⟩
  · show Rel lv (s.vars.set (.int w, x) _) _
    simpa only [Instr.exec, hv] using (hr.vtmp g.tmp).set w x ((e.eval s.vars).toArray.getD i 0)
  · exact (hm.keep g.tmp.m (Keep.vtmp (lv := lv) (l := l) g.tmp)).keep rfl (Keep.set (l := l) (.cur w x) _ _)
  · exact (Keep.vtmp g.tmp).trans (Keep.set (.cur w x) _ _)

theorem sound_vload (n : Nat) (w : IntWidth) (x : Nat) (src : Src) (off : Exp .i64) (h1 : wide n w = true)
    (hs : srcSup src = true) (h : expSup off = true) : Sound rd wr inp (.vload n w x src off) := by
  intro lv l _ s t hr hm hok
  obtain ⟨g, _⟩ := compOpd_spec lv s.vars off h 0 t hr
  have ht := g.tmp
  simp only [Stmt.exec, St.setVar, St.need, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hin := hok.2.1
  rw [wide_size h1] at hin
  have hm' := hm.keep ht.m (Keep.tmp (lv := lv) (l := l) ht)
  have he := off_eval g.val
  have key := hm'.src hs
  have hv : (VRhs.load (ptr src) (compOpd lv off 0).2).eval (execL t (compOpd lv off 0).1) =
      rep (Vector.ofFn fun i : Fin n => BitVec.ofNat w.bits
        (readLE (src.get inp s) ((off.eval s.vars).toNat + i * w.byteSize) w.byteSize)) := by
    simp only [VRhs.eval]
    rw [he, key.1.read _ _ hin, load_rep h1]
  have hc : compStmt lv l (.vload n w x src off) = block ((compOpd lv off 0).1 ++
      [.vset (.vec n w x) (.load (ptr src) (compOpd lv off 0).2)]) := rfl
  rw [hc]
  refine ⟨_, runs_append (pure_runs _ t g.pure) (runs_one ?_), ?_, ?_, ?_⟩
  · show Span (fun a => rd a ∨ wr a) (MSt.x _ (ptr src) + Opd.eval _ (compOpd lv off 0).2) _
    rw [he]
    exact key.2.sub (fun _ h => h) hin
  · show Rel lv (s.vars.set (.vec n w, x) _) _
    simpa only [Instr.exec, hv] using (hr.tmp ht).vset n w x _
  · exact hm'.keep (lv := lv) (l := l) rfl fun _ _ => rfl
  · exact (Keep.tmp ht).trans fun _ _ => rfl

theorem sound_vstore (n : Nat) (w : IntWidth) (off : Exp .i64) (e : VExp n w) (h1 : wide n w = true)
    (h : expSup off = true) (h' : vexpSup e = true) : Sound rd wr inp (.vstore n w 0 off e) := by
  intro lv l _ s t hr hm hok
  have g' := compVExp_spec lv s.vars e h' 0 t hr
  obtain ⟨g, _⟩ := compOpd_spec lv s.vars off h 0 _ (hr.vtmp g'.tmp)
  have hk := (Keep.vtmp (lv := lv) (l := l) g'.tmp).trans (Keep.tmp g.tmp)
  have hm' := hm.keep (g.tmp.m.trans g'.tmp.m) hk
  have hr' := (hr.vtmp g'.tmp).tmp g.tmp
  have he := off_eval g.val
  have hv := (congrFun g.tmp.v (compVExp lv e 0).2).trans g'.val
  by_cases hin : (decide ((off.eval s.vars).toNat + n * w.byteSize ≤ (s.bufs.get 0).size) && laneOk n w) = true
  · have hx : (Stmt.vstore n w 0 off e).exec inp s = { s with
        bufs := s.bufs.modify 0 fun a => writeLE a (off.eval s.vars).toNat 16 (rep (e.eval s.vars)).toNat } := by
      simp only [Stmt.exec, hin, ite_true, store_rep h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, wide_size h1] at hin
    have hc : compStmt lv l (.vstore n w 0 off e) = block ((compVExp lv e 0).1 ++ ((compOpd lv off 0).1 ++
        [.vstore .out (compOpd lv off 0).2 (compVExp lv e 0).2])) := rfl
    rw [hx, hc]
    refine ⟨_, runs_append (vpure_runs _ t g'.pure) (runs_append (pure_runs _ _ g.pure) (runs_one ?_)), ?_⟩
    · simp only [Instr.Ok]
      rw [he]
      exact hm'.outWr.sub (fun _ h => h) hin.1
    · simp only [Instr.exec]
      rw [he, hv]
      exact ⟨⟨hr'.x, hr'.v⟩, hm'.store _ (by decide) hin.1, hk⟩
  · simp only [Stmt.exec, hin, St.need, Bool.and_false, Bool.false_eq_true, ite_false] at hok

/-! ## Loops -/

theorem sound_while (fuel : Exp .i64) (c : Exp .i1) (body : Stmt) (h : expSup c = true)
    (ih : Sound rd wr inp body) : Sound rd wr inp (.while_ fuel c body) := by
  intro lv l hl s t hr hm hok
  have key : ∀ n (s : St) (t : VSt), Rel lv s.vars t → MemSim rd wr inp s.bufs t →
      (whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) n s).ok = true →
      ∃ t', Runs rd wr (compStmt lv l (.while_ fuel c body)) t t' ∧
        Rel lv (whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) n s).vars t' ∧
        MemSim rd wr inp (whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) n s).bufs t' ∧
        Keep lv l t t' := by
    intro n
    induction n with
    | zero =>
      intro s t hr hm hok
      obtain ⟨g, _⟩ := compExp_spec lv s.vars c h 0 t hr
      simp only [whileLoop, St.need, Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact ⟨_, .stop (pure_runs _ t g.pure) ((toCond_eval g.val).trans hok.2), hr.tmp g.tmp,
        hm.keep g.tmp.m (Keep.tmp (lv := lv) (l := l) g.tmp), Keep.tmp g.tmp⟩
    | succ n IH =>
      intro s t hr hm hok
      obtain ⟨g, _⟩ := compExp_spec lv s.vars c h 0 t hr
      have hm' := hm.keep g.tmp.m (Keep.tmp (lv := lv) (l := l) g.tmp)
      have hc := toCond_eval g.val
      simp only [whileLoop] at hok ⊢
      split at hok
      · next hb =>
        simp only [hb, ite_true]
        have h1 := (while_later (fun s => exec_later inp body s) n _).1 hok
        obtain ⟨u, r1, hr1, hm1, k1⟩ := ih lv l hl s _ (hr.tmp g.tmp) hm' h1
        obtain ⟨u', r2, hr2, hm2, k2⟩ := IH _ u hr1 hm1 hok
        exact ⟨u', .next (pure_runs _ t g.pure) (hc.trans hb) r1 r2, hr2, hm2,
          ((Keep.tmp g.tmp).trans k1).trans k2⟩
      · next hb =>
        simp only [hb]
        exact ⟨_, .stop (pure_runs _ t g.pure) (hc.trans (by simpa using hb)), hr.tmp g.tmp, hm',
          Keep.tmp g.tmp⟩
  exact key _ s t hr hm hok

theorem hold_spec (l k : Nat) (v : Val) (t : VSt) : ∃ t' : VSt,
    Runs rd wr (block (hold (.ctl l k) v).1) t t' ∧ t'.m = t.m ∧ t'.v = t.v ∧
      (∀ r, r ≠ .ctl l k → t'.x r = t.x r) ∧
      ∀ u : VSt, u.x (.ctl l k) = t'.x (.ctl l k) → (hold (.ctl l k) v).2.eval u = v.num t := by
  have one : ∀ v : Val, ∃ t' : VSt, Runs rd wr (block [.set (.ctl l k) v.rhs]) t t' ∧ t'.m = t.m ∧ t'.v = t.v ∧
      (∀ r, r ≠ .ctl l k → t'.x r = t.x r) ∧
      ∀ u : VSt, u.x (.ctl l k) = t'.x (.ctl l k) → (Opd.reg (VR.ctl l k)).eval u = v.num t :=
    fun v => ⟨_, runs_one (Val.rhs_ok _ _), rfl, rfl, fun r hr => upd_ne _ _ hr, fun u hu => by
      rw [Opd.eval_reg, hu]; simp only [Instr.exec, upd_same, Val.rhs_eval]⟩
  cases v with
  | cond c => exact one _
  | opd o =>
    cases o with
    | reg r => exact one _
    | imm v => exact ⟨t, .skip, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem nm_ne_ctl (lv : Lv) (w : IntWidth) (i l k : Nat) : nm lv w i ≠ .ctl l k := by simp [nm]

theorem nm_bind (lv : Lv) {x l : Nat} {w : IntWidth} {i : Nat} (h : ¬ (w = .i64 ∧ i = x)) :
    nm (lv.bind x l) w i = nm lv w i := by
  simp only [nm, Lv.bind]
  by_cases hw : w = .i64
  · simp [hw, show i ≠ x from fun e => h ⟨hw, e⟩]
  · simp [hw]

theorem Own.bind {lv : Lv} {l x : Nat} {r : VR} (h : Own (lv.bind x (l + 1)) (l + 1) r) :
    Own lv l r := by
  cases h with
  | tmp n => exact .tmp n
  | cur w i =>
    by_cases e : w = .i64 ∧ i = x
    · obtain ⟨rfl, rfl⟩ := e
      simp only [nm, Lv.bind, ite_true]
      exact .var _ _ (Nat.lt_succ_self l)
    · rw [nm_bind lv e]; exact .cur w i
  | var w i h => exact .var w i (by omega)
  | ctl k h => exact .ctl k (by omega)

theorem not_own_ctl {lv : Lv} {l k : Nat} : ¬ Own lv l (.ctl l k) := by
  intro h; generalize e : VR.ctl l k = r at h
  cases h with
  | ctl k h => simp only [VR.ctl.injEq] at e; omega
  | _ => simp [nm] at e

/-- The outer variable with the name of the counter is not touched by the body. -/
theorem not_own_shadow {lv : Lv} {l x : Nat} (h : lv x ≤ l) :
    ¬ Own (lv.bind x (l + 1)) (l + 1) (nm lv .i64 x) := by
  intro h'; generalize e : nm lv .i64 x = r at h'
  cases h' with
  | cur w i =>
    simp only [nm, ite_true, VR.var.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    simp only [ite_true, Lv.bind] at e1; omega
  | var w i h => simp only [nm, ite_true, VR.var.injEq] at e; omega
  | _ => simp [nm] at e

theorem var_ne {w : IntWidth} {j x : Nat} (h : ¬ (w = .i64 ∧ j = x)) :
    ((Ty.int w, j) : Var) ≠ (.i64, x) := by
  intro e
  simp only [Ty.i64, Prod.mk.injEq, Ty.int.injEq] at e
  exact h e

/-- The state at the test of a `for_`, with the counter at `i`. -/
structure ForInv (rd wr : BitVec 64 → Prop) (inp : Nat → ByteArray) (lv : Lv) (l x : Nat)
    (h d : VOpd) (H D : BitVec 64) (i : Nat) (s : St) (t : VSt) : Prop where
  rel : ∀ w j, w.bits ≤ 64 → ¬ (w = .i64 ∧ j = x) →
    t.x (nm lv w j) = (s.vars.get (.int w, j)).setWidth 64
  vec : ∀ n w j, t.v (.vec n w j) = rep (s.vars.get (.vec n w, j))
  mem : MemSim rd wr inp s.bufs t
  count : t.x (.ctl (l + 1) 0) = BitVec.ofNat 64 i
  bound : ∀ u : VSt, u.x (.ctl (l + 1) 1) = t.x (.ctl (l + 1) 1) → h.eval u = H
  step : ∀ u : VSt, u.x (.ctl (l + 1) 2) = t.x (.ctl (l + 1) 2) → d.eval u = D

theorem for_loop {lv : Lv} {l x : Nat} (hl : ∀ i, lv i ≤ l) {body : Stmt}
    (ih : Sound rd wr inp body) {h d : VOpd} {H D : BitVec 64} (hD : D.toNat ≠ 0)
    (hHD : H.toNat + D.toNat ≤ 2 ^ 64) : ∀ n i (s : St) (t : VSt), trip i H.toNat D.toNat = n →
      i < 2 ^ 64 → ForInv rd wr inp lv l x h d H D i s t →
      (loop (fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) D.toNat n i s).ok
        = true →
      ∃ t', Runs rd wr (.loop .skip ⟨.ult, .reg (.ctl (l + 1) 0), h⟩
          (.seq (.ins (.set (nm (lv.bind x (l + 1)) .i64 x) (.opd (.reg (.ctl (l + 1) 0)))))
            (.seq (compStmt (lv.bind x (l + 1)) (l + 1) body)
              (.ins (.set (.ctl (l + 1) 0) (.bin .add (.reg (.ctl (l + 1) 0)) d)))))) t t' ∧
        (∃ i', ForInv rd wr inp lv l x h d H D i' (loop (fun i t => body.exec inp
          (t.setVar (.i64, x) (BitVec.ofNat 64 i))) D.toNat n i s) t') ∧
        t'.x (nm lv .i64 x) = t.x (nm lv .i64 x) ∧ Keep lv l t t' := by
  intro n
  have hcond : ∀ {i : Nat} {s : St} {t : VSt}, i < 2 ^ 64 → ForInv rd wr inp lv l x h d H D i s t →
      Cond.eval t ⟨.ult, .reg (.ctl (l + 1) 0), h⟩ = decide (i < H.toNat) := by
    intro i s t hi hv
    simp only [Cond.eval, Opd.eval_reg, hv.count, hv.bound t rfl]
    exact ult_ofNat hi
  induction n with
  | zero =>
    intro i s t hn hi hv _
    refine ⟨t, .stop .skip ?_, ⟨i, hv⟩, rfl, fun _ _ => rfl⟩
    rw [hcond hi hv, decide_eq_false_iff_not]
    intro hlt; rw [trip_lt hD hlt] at hn; omega
  | succ n IH =>
    intro i s t hn hi hv hok
    have hlt : i < H.toNat := Decidable.byContradiction fun h => by
      rw [trip_ge (by omega)] at hn; omega
    rw [trip_lt hD hlt] at hn
    simp only [loop] at hok ⊢
    have hok1 := (loop_later (fun i t => Later.trans (t := t.setVar (.i64, x) (BitVec.ofNat 64 i))
      ⟨id, Nat.le_refl _⟩ (exec_later inp body _)) _ _ _ _).1 hok
    -- the counter goes to the variable
    have hown : Own (lv.bind x (l + 1)) (l + 1) (nm (lv.bind x (l + 1)) .i64 x) := .cur _ _
    have k1 : Keep (lv.bind x (l + 1)) (l + 1) t
        { t with x := upd t.x (nm (lv.bind x (l + 1)) .i64 x) (t.x (.ctl (l + 1) 0)) } :=
      Keep.set hown _ _
    have hr1 : Rel (lv.bind x (l + 1)) (s.setVar (.i64, x) (BitVec.ofNat 64 i)).vars
        { t with x := upd t.x (nm (lv.bind x (l + 1)) .i64 x) (t.x (.ctl (l + 1) 0)) } := by
      refine ⟨fun w j hw => ?_, fun n w j => (hv.vec n w j).trans
        (congrArg rep (setVar_ne s (v := (.i64, x)) (BitVec.ofNat 64 i) (by simp [Ty.i64])).symm)⟩
      by_cases e : w = .i64 ∧ j = x
      · obtain ⟨rfl, rfl⟩ := e
        refine Eq.trans ?_ (congrArg (BitVec.setWidth 64)
          (setVar_same s (.i64, j) (BitVec.ofNat 64 i))).symm
        simp only [upd_same, hv.count]
        exact (zext_i64 _).symm
      · refine Eq.trans ?_ (congrArg (BitVec.setWidth 64)
          (setVar_ne s (v := (.i64, x)) (BitVec.ofNat 64 i) (var_ne e))).symm
        rw [← hv.rel w j hw e, nm_bind lv e]
        refine upd_ne _ _ fun h => e ?_
        rw [← nm_bind lv e] at h
        exact nm_inj h
    have hm1 := hv.mem.keep (t' := { t with
      x := upd t.x (nm (lv.bind x (l + 1)) .i64 x) (t.x (.ctl (l + 1) 0)) }) rfl k1
    have hl1 : ∀ i, lv.bind x (l + 1) i ≤ l + 1 := by
      intro i; have := hl i; simp only [Lv.bind]; split <;> omega
    obtain ⟨u, r2, hr2, hm2, k2⟩ := ih _ (l + 1) hl1 _ _ hr1 hm1 hok1
    have k := k1.trans k2
    -- the counter moves on
    have hc : d.eval u = D := hv.step u (k _ not_own_ctl)
    have hu : ∀ r, r ≠ VR.ctl (l + 1) 0 → upd u.x (.ctl (l + 1) 0) (u.x (.ctl (l + 1) 0) + D) r = u.x r :=
      fun r hr => upd_ne _ _ hr
    have hv' : ForInv rd wr inp lv l x h d H D (i + D.toNat)
        (body.exec inp (s.setVar (.i64, x) (BitVec.ofNat 64 i)))
        { u with x := upd u.x (.ctl (l + 1) 0) (u.x (.ctl (l + 1) 0) + D) } := by
      refine ⟨fun w j hw e => ?_, hr2.v, hm2.regs rfl (fun j => hu (.inp j) (by simp)) (hu .out (by simp)), ?_,
        fun v h => hv.bound v (h.trans ((hu (.ctl (l + 1) 1) (by simp)).trans (k _ not_own_ctl))),
        fun v h => hv.step v (h.trans ((hu (.ctl (l + 1) 2) (by simp)).trans (k _ not_own_ctl)))⟩
      · rw [← hr2.x w j hw, nm_bind lv e]; exact hu _ (nm_ne_ctl _ _ _ _ _)
      · simp only [upd_same]
        rw [k _ not_own_ctl, hv.count, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨t', r3, hv3, ho3, k3⟩ := IH _ _ _ (Nat.succ.inj hn) (by omega) hv' hok
    refine ⟨t', .next .skip ((hcond hi hv).trans (by simpa using hlt))
      (.seq (.ins trivial) (.seq r2 (.ins trivial))) (by
        simp only [Instr.exec, Rhs.eval, hc]; exact r3),
      hv3, ?_, ?_⟩
    · exact ho3.trans ((hu _ (nm_ne_ctl _ _ _ _ _)).trans (k _ (not_own_shadow (hl x))))
    · refine Keep.trans (fun r hr => k r fun h => hr h.bind) (Keep.trans ?_ k3)
      exact Keep.set (.ctl 0 (Nat.lt_succ_self l)) _ _

theorem sound_for (x : Nat) (lo hi step : Exp .i64) (body : Stmt) (h1 : expSup lo = true)
    (h2 : expSup hi = true) (h3 : expSup step = true) (ih : Sound rd wr inp body) :
    Sound rd wr inp (.for_ x lo hi step body) := by
  intro lv l hl s t hr hm hok
  have adv : ∀ {t t' : VSt}, Rel lv s.vars t → t'.v = t.v →
      (∀ r, (∀ l' k, r ≠ .ctl l' k) → t'.x r = t.x r) → Rel lv s.vars t' := fun hr e h =>
    ⟨fun w i hw => (h _ (nm_ne_ctl lv w i)).trans (hr.x w i hw), fun n w i => (congrFun e _).trans (hr.v n w i)⟩
  have own : ∀ k, Own lv l (.ctl (l + 1) k) := fun k => .ctl k (Nat.lt_succ_self l)
  -- the start of the counter
  obtain ⟨g1, _⟩ := compExp_spec lv s.vars lo h1 0 t hr
  have k1 := (Keep.tmp (lv := lv) (l := l) g1.tmp).trans (Keep.set (own 0) (execL t (compExp lv lo 0).1)
    ((compExp lv lo 0).2.rhs.eval (execL t (compExp lv lo 0).1)))
  have r1 : Runs rd wr (block _) t _ := runs_append (pure_runs _ t g1.pure)
    (runs_one (i := .set (.ctl (l + 1) 0) (compExp lv lo 0).2.rhs) (Val.rhs_ok _ _))
  have hr1 := adv (t' := Instr.exec (execL t (compExp lv lo 0).1) (.set (.ctl (l + 1) 0) (compExp lv lo 0).2.rhs))
    (hr.tmp g1.tmp) rfl fun r h => upd_ne _ _ (h _ _)
  have c1 : (Instr.exec (execL t (compExp lv lo 0).1) (.set (.ctl (l + 1) 0) (compExp lv lo 0).2.rhs)).x
      (.ctl (l + 1) 0) = (lo.eval s.vars).setWidth 64 := by
    simp only [Instr.exec, upd_same, Val.rhs_eval, g1.val]
  have m1 : (Instr.exec (execL t (compExp lv lo 0).1)
      (.set (.ctl (l + 1) 0) (compExp lv lo 0).2.rhs)).m = t.m := g1.tmp.m
  change Keep lv l t (Instr.exec (execL t (compExp lv lo 0).1)
    (.set (.ctl (l + 1) 0) (compExp lv lo 0).2.rhs)) at k1
  generalize Instr.exec (execL t (compExp lv lo 0).1)
    (.set (.ctl (l + 1) 0) (compExp lv lo 0).2.rhs) = t1 at r1 hr1 c1 m1 k1
  -- the bound
  obtain ⟨g2, _⟩ := compExp_spec lv s.vars hi h2 0 t1 hr1
  obtain ⟨t2, r2, m2, v2, k2, e2⟩ := hold_spec (rd := rd) (wr := wr) (l + 1) 1 (compExp lv hi 0).2
    (execL t1 (compExp lv hi 0).1)
  rw [g2.val] at e2
  have hr2 := adv (hr1.tmp g2.tmp) v2 fun r h => k2 r (h _ _)
  have c2 : t2.x (.ctl (l + 1) 0) = t1.x (.ctl (l + 1) 0) :=
    (k2 _ (by simp)).trans (g2.tmp.x _ (by simp))
  -- the step
  obtain ⟨g3, _⟩ := compExp_spec lv s.vars step h3 0 t2 hr2
  obtain ⟨t3, r3, m3, v3, k3, e3⟩ := hold_spec (rd := rd) (wr := wr) (l + 1) 2 (compExp lv step 0).2
    (execL t2 (compExp lv step 0).1)
  rw [g3.val] at e3
  have hr3 := adv (hr2.tmp g3.tmp) v3 fun r h => k3 r (h _ _)
  have c3 : ∀ k, k ≠ 2 → t3.x (.ctl (l + 1) k) = t2.x (.ctl (l + 1) k) := fun k hk =>
    (k3 _ (by simpa using hk)).trans (g3.tmp.x _ (by simp))
  have kh : ∀ {u u' : VSt} {k : Nat}, (∀ r, r ≠ VR.ctl (l + 1) k → u'.x r = u.x r) → Keep lv l u u' :=
    fun h r hr => h r fun e => hr (e ▸ own _)
  have kk : Keep lv l t t3 := k1.trans ((Keep.tmp g2.tmp).trans ((kh k2).trans
    ((Keep.tmp g3.tmp).trans (kh k3))))
  have hm3 := hm.keep (m3.trans (g3.tmp.m.trans (m2.trans (g2.tmp.m.trans m1)))) kk
  -- the loop
  simp only [Stmt.exec] at hok ⊢
  have hneed := (loop_later (fun i t => Later.trans (t := t.setVar (.i64, x) (BitVec.ofNat 64 i))
      ⟨id, Nat.le_refl _⟩ (exec_later inp body _)) _ _ _ _).1 hok
  simp only [St.need, Bool.and_eq_true, decide_eq_true_eq] at hneed
  have hv : ForInv rd wr inp lv l x (hold (.ctl (l + 1) 1) (compExp lv hi 0).2).2
      (hold (.ctl (l + 1) 2) (compExp lv step 0).2).2 (hi.eval s.vars) (step.eval s.vars)
      (lo.eval s.vars).toNat
      (s.need (decide ((step.eval s.vars).toNat ≠ 0 ∧
        (hi.eval s.vars).toNat + (step.eval s.vars).toNat ≤ 2 ^ 64))) t3 :=
    ⟨fun w j hw _ => hr3.x w j hw, hr3.v, hm3, (c3 0 (by simp)).trans (c2.trans (off_eval c1)),
      fun u hu => (e2 u (hu.trans (c3 1 (by simp)))).trans (zext_i64 _),
      fun u hu => (e3 u hu).trans (zext_i64 _)⟩
  obtain ⟨t', r4, ⟨_, hv4⟩, ho, k4⟩ := for_loop hl ih hneed.2.1 hneed.2.2 _ _ _ t3 rfl
    (lo.eval s.vars).isLt hv hok
  refine ⟨t', .seq ?_ r4, ⟨fun w j hw => ?_, fun n w j => (hv4.vec n w j).trans
    (congrArg rep (setVar_ne _ _ (by simp [Ty.i64])).symm)⟩, hv4.mem, kk.trans k4⟩
  · have := runs_append r1 (runs_append (pure_runs _ t1 g2.pure) (runs_append r2
      (runs_append (pure_runs _ t2 g3.pure) r3)))
    simp only [List.append_assoc, List.singleton_append] at this
    exact this
  · by_cases e : w = .i64 ∧ j = x
    · obtain ⟨rfl, rfl⟩ := e
      exact (ho.trans (hr3.x _ _ hw)).trans (congrArg (BitVec.setWidth 64) (setVar_same _ (.i64, j) _)).symm
    · exact (hv4.rel w j hw e).trans (congrArg (BitVec.setWidth 64) (setVar_ne _ _ (var_ne e))).symm

/-! ## All statements -/

theorem compStmt_sound (c : Stmt) (h : stmtSup c = true) : Sound rd wr inp c := by
  induction c with
  | skip => intro lv l _ s t hr hm _; exact ⟨t, .skip, hr, hm, fun _ _ => rfl⟩
  | seq a b iha ihb =>
    simp only [stmtSup, Bool.and_eq_true] at h
    intro lv l hl s t hr hm hok
    obtain ⟨u, r1, hr1, hm1, k1⟩ := iha h.1 lv l hl s t hr hm ((exec_later inp b _).1 hok)
    obtain ⟨u', r2, hr2, hm2, k2⟩ := ihb h.2 lv l hl _ u hr1 hm1 hok
    exact ⟨u', .seq r1 r2, hr2, hm2, k1.trans k2⟩
  | set w x e => exact sound_set w x e h
  | load w x src off =>
    simp only [stmtSup, Bool.and_eq_true, bne_iff_ne, ne_eq, fits, decide_eq_true_eq] at h
    exact sound_load w x src off h.1.1.1 h.1.1.2 h.1.2 h.2
  | store w b off e =>
    simp only [stmtSup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨_, rfl⟩, h1⟩, h2⟩ := h
    exact sound_store w off e h1 h2
  | ite c a b iha ihb =>
    simp only [stmtSup, Bool.and_eq_true] at h
    intro lv l hl s t hr hm hok
    obtain ⟨g, _⟩ := compExp_spec lv s.vars c h.1.1 0 t hr
    have hm' := hm.keep g.tmp.m (Keep.tmp (lv := lv) (l := l) g.tmp)
    have hc := toCond_eval g.val
    simp only [Stmt.exec] at hok ⊢
    split at hok
    · next hb =>
      simp only [hb, ite_true]
      obtain ⟨u, r1, hr1, hm1, k1⟩ := iha h.1.2 lv l hl s _ (hr.tmp g.tmp) hm' hok
      exact ⟨u, .seq (pure_runs _ t g.pure) (.iteT (hc.trans hb) r1), hr1, hm1, (Keep.tmp g.tmp).trans k1⟩
    · next hb =>
      simp only [hb]
      obtain ⟨u, r1, hr1, hm1, k1⟩ := ihb h.2 lv l hl s _ (hr.tmp g.tmp) hm' hok
      exact ⟨u, .seq (pure_runs _ t g.pure) (.iteF (hc.trans (by simpa using hb)) r1), hr1, hm1,
        (Keep.tmp g.tmp).trans k1⟩
  | for_ x lo hi step body ih =>
    simp only [stmtSup, Bool.and_eq_true] at h
    exact sound_for x lo hi step body h.1.1.1 h.1.1.2 h.1.2 (ih h.2)
  | while_ fuel c body ih =>
    simp only [stmtSup, Bool.and_eq_true] at h
    exact sound_while fuel c body h.1 (ih h.2)
  | vset n w x e => exact sound_vset n w x e h
  | vload n w x src off =>
    simp only [stmtSup, Bool.and_eq_true] at h
    exact sound_vload n w x src off h.1.1 h.1.2 h.2
  | vstore n w b off e =>
    simp only [stmtSup, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩ := h
    exact sound_vstore n w off e h1 h2 h3
  | lane n w x e i =>
    simp only [stmtSup, Bool.and_eq_true, decide_eq_true_eq] at h
    exact sound_lane n w x e i h.1.1 h.1.2 h.2
  | alloc => simp [stmtSup] at h

end LeanNative.Loop.Mach
