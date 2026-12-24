import LeanNative.Roadmap.Loop.ParThreads

/-! # Arguments of a chunk in memory: `putArgs` and `getArgs` -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (ptrTy)

/-- Values that `argTys` can describe. -/
inductive Fit : LLVMType → LLVMVal → Prop where
  | int (w : IntWidth) (v : BitVec w.bits) : Fit (.int w) (.bits w v)
  | ptr (p : BitVec 64) : Fit ptrTy (.ptr p)

inductive Fits : List LLVMType → List LLVMVal → Prop where
  | nil : Fits [] []
  | cons {t v ts vs} (h : Fit t v) (r : Fits ts vs) : Fits (t :: ts) (v :: vs)

theorem Fits.append {ts us : List LLVMType} {vs ws : List LLVMVal} (h : Fits ts vs)
    (h' : Fits us ws) : Fits (ts ++ us) (vs ++ ws) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem Fits.length {ts : List LLVMType} {vs : List LLVMVal} (h : Fits ts vs) :
    vs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem Fit.size {t : LLVMType} {v : LLVMVal} (h : Fit t v) : 0 < t.byteSize ∧ t.byteSize ≤ slot64 := by
  cases h with
  | int w v => cases w <;> exact ⟨by decide, by decide⟩
  | ptr p => exact ⟨by decide, by decide⟩

theorem readBytes_congr {m m' : ByteMem} {n : Nat} : ∀ {p : Nat},
    (∀ a, p ≤ a → a < p + n → m'.readByte a = m.readByte a) →
    m'.readBytesAt p n = m.readBytesAt p n := by
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p h
    simp only [ByteMem.readBytesAt]
    rw [h p (Nat.le_refl _) (by omega), ih fun a h1 h2 => h a (by omega) (by omega)]

theorem loadVal_congr {m m' : ByteMem} {p : BitVec 64} {t : LLVMType}
    (h : ∀ a, p.toNat ≤ a → a < p.toNat + t.byteSize → m'.readByte a = m.readByte a) :
    loadVal m' p t = loadVal m p t := by unfold loadVal; rw [readBytes_congr h]

theorem loadVal_store {t : LLVMType} {v : LLVMVal} (h : Fit t v) (m : ByteMem) (p : BitVec 64) :
    loadVal (storeTypedVal m p t v) p t = v := by
  cases h with
  | int w v =>
    have hs : serializeTypedVal (.int w) (.bits w v) =
        ByteMem.initBytes (ByteMem.bvToLEBytes w.byteSize v) := by
      simp only [serializeTypedVal, serializeTypedValAux, ↓reduceDIte]
    have hl : (ByteMem.initBytes (ByteMem.bvToLEBytes w.byteSize v)).length = w.byteSize := by
      rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _
    unfold loadVal storeTypedVal
    rw [hs]
    have := ByteMem.readBytesAt_writeBytesAt_same m p.toNat
      (ByteMem.initBytes (ByteMem.bvToLEBytes w.byteSize v))
    rw [hl] at this
    simp only [LLVMType.byteSize, this, deserializeVal, deserializeValAux]
    rw [List.take_of_length_le (by omega), ByteMem.bytesToBv?_initBytes,
      ByteMem.bvFromLEBytes_bvToLEBytes _ _ (ByteMem.bits_le_eight_mul_byteSize w)]
  | ptr q =>
    have hs : serializeTypedVal ptrTy (.ptr q) = ByteMem.initBytes (ByteMem.bvToLEBytes 8 q) := rfl
    have hl : (ByteMem.initBytes (ByteMem.bvToLEBytes 8 q)).length = 8 := by
      rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _
    unfold loadVal storeTypedVal
    rw [hs]
    have := ByteMem.readBytesAt_writeBytesAt_same m p.toNat
      (ByteMem.initBytes (ByteMem.bvToLEBytes 8 q))
    rw [hl] at this
    show deserializeVal ptrTy ((m.writeBytesAt p.toNat _).readBytesAt p.toNat 8) = _
    rw [this]
    show deserializeVal (.ptr 0) _ = _
    simp only [deserializeVal, deserializeValAux]
    rw [List.take_of_length_le (by omega), ByteMem.bytesToBv?_initBytes,
      ByteMem.bvFromLEBytes_bvToLEBytes _ _ (by decide)]

theorem store_length {t : LLVMType} {v : LLVMVal} (h : Fit t v) :
    (serializeTypedVal t v).length = t.byteSize := by
  cases h with
  | int w v =>
    simp only [serializeTypedVal, serializeTypedValAux, ↓reduceDIte, LLVMType.byteSize]
    rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _
  | ptr q =>
    show (ByteMem.initBytes (ByteMem.bvToLEBytes 8 q)).length = 8
    rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _

/-- The values `vs` of types `ts` lie from `p` on, one every `slot64` bytes. -/
def Slots (m : ByteMem) : Nat → List LLVMType → List LLVMVal → Prop
  | _, [], [] => True
  | p, t :: ts, v :: vs => loadVal m (BitVec.ofNat 64 p) t = v ∧ Slots m (p + slot64) ts vs
  | _, _, _ => False

theorem Slots.congr {m m' : ByteMem} {ts : List LLVMType} {vs : List LLVMVal} (hf : Fits ts vs) :
    ∀ {p : Nat}, p + slot64 * ts.length ≤ 2 ^ 64 → Slots m p ts vs →
    (∀ a, p ≤ a → a < p + slot64 * ts.length → m'.readByte a = m.readByte a) → Slots m' p ts vs := by
  induction hf with
  | nil => intro p _ _ _; trivial
  | @cons t v ts vs h _ ih =>
    intro p hp hs he
    have := h.size
    simp only [List.length_cons, slot64] at hp he this
    refine ⟨(loadVal_congr fun a h1 h2 => ?_).trans hs.1, ih (by simp only [slot64]; omega) hs.2
      fun a h1 h2 => he a (by simp only [slot64] at h1; omega) (by simp only [slot64] at h1 h2; omega)⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2
    exact he a h1 (by omega)

theorem step_loadT (rc : RunCall) (st : ExecState) (d : RegName) (t : LLVMType) {p : Operand}
    {a : BitVec 64} (hp : evalOperand st p = .ptr a)
    (hc : accessCheck st.mem a t.byteSize 1 false = none) :
    stepInstrBy rc st (.load d false t p 1) = .inr (bindReg st d (loadVal st.mem a t)) := by
  have he : effectiveAlign t 1 = 1 := rfl
  simp only [stepInstrBy, hp, he, hc]

theorem step_storeT (rc : RunCall) (st : ExecState) (t : LLVMType) {p e : Operand}
    {a : BitVec 64} (hp : evalOperand st p = .ptr a)
    (hc : accessCheck st.mem a t.byteSize 1 true = none) :
    stepInstrBy rc st (.store false t e p 1) =
      .inr { st with mem := storeTypedVal st.mem a t (evalTypedOperand st t e) } := by
  have he : effectiveAlign t 1 = 1 := rfl
  simp only [stepInstrBy, hp, he, hc]

/-- An area of a live block. -/
def Within (m : ByteMem) (p n : Nat) : Prop :=
  ∃ k ∈ m.allocs, k.writable = true ∧ k.base ≤ p ∧ p + n ≤ k.base + k.size

/-- An area of a live block that need not be writable. -/
def Readable (m : ByteMem) (p n : Nat) : Prop := ∃ k ∈ m.allocs, k.base ≤ p ∧ p + n ≤ k.base + k.size

theorem Within.area {m : ByteMem} {p n : Nat} (h : Within m p n) : Readable m p n := by
  obtain ⟨k, hk, _, h⟩ := h; exact ⟨k, hk, h⟩

theorem Readable.sub {m : ByteMem} {p n q l : Nat} (h : Readable m p n) (h1 : p ≤ q)
    (h2 : q + l ≤ p + n) : Readable m q l := by
  obtain ⟨k, hk, h3, h4⟩ := h
  exact ⟨k, hk, by omega, by omega⟩

theorem Readable.lt {m : ByteMem} (hm : WF m) {p n : Nat} (h : Readable m p n) : p + n ≤ 2 ^ 64 := by
  obtain ⟨k, hk, h3, h4⟩ := h
  have := (hm.sane k hk).2.2
  omega

theorem Readable.access {m : ByteMem} (hm : WF m) {p n : Nat} (h : Readable m p n) (hn : 0 < n) :
    accessCheck m (BitVec.ofNat 64 p) n 1 false = none := by
  have h64 := h.lt hm
  obtain ⟨k, hk, h3, h4⟩ := h
  have e : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact access_ok hm hk hn (by omega) (by omega) false fun h => nomatch h

theorem Within.sub {m : ByteMem} {p n q l : Nat} (h : Within m p n) (h1 : p ≤ q)
    (h2 : q + l ≤ p + n) : Within m q l := by
  obtain ⟨k, hk, hw, h3, h4⟩ := h
  exact ⟨k, hk, hw, by omega, by omega⟩

theorem Within.lt {m : ByteMem} (hm : WF m) {p n : Nat} (h : Within m p n) : p + n ≤ 2 ^ 64 := by
  obtain ⟨k, hk, _, h3, h4⟩ := h
  have := (hm.sane k hk).2.2
  omega

theorem Within.access {m : ByteMem} (hm : WF m) {p n : Nat} (h : Within m p n) (hn : 0 < n)
    (wr : Bool) : accessCheck m (BitVec.ofNat 64 p) n 1 wr = none := by
  have h64 := h.lt hm
  obtain ⟨k, hk, hw, h3, h4⟩ := h
  have e : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact access_ok hm hk hn (by omega) (by omega) wr fun _ => hw

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem gep_k64 (rc : RunCall) (st : ExecState) (d : Nat) {p : Operand} {b o : Nat}
    (hp : evalOperand st p = .ptr (BitVec.ofNat 64 b)) (ho : o < 2 ^ 63) (hb : b < 2 ^ 64) :
    stepInstrBy rc st (gep d p (k64 o)) = .inr (bindReg st (rn d) (.ptr (BitVec.ofNat 64 (b + o)))) := by
  have := step_gep rc st d hp (eval_const st .i64 (BitVec.ofNat 64 o))
    (by rw [ofNat_toNat (by omega)]; exact ho)
  rw [ofNat_toNat hb, ofNat_toNat (by omega)] at this
  exact this

theorem getArgs_ok {p : Operand} {b : Nat} {ts : List LLVMType} {vs : List LLVMVal}
    (hf : Fits ts vs) : ∀ {a n : Nat} {st : ExecState}, WF st.mem → Op n p →
    evalOperand st p = .ptr (BitVec.ofNat 64 b) → Readable st.mem (b + a) (slot64 * ts.length) →
    a + slot64 * ts.length < 2 ^ 63 → Slots st.mem (b + a) ts vs →
    ∃ st', (∀ rc, execInstrsBy rc st (getArgs p a n ts) = .inr st') ∧ Frame n st st' ∧
      st'.mem = st.mem ∧ st'.globals = st.globals ∧
      (getOps n ts).map (fun o => evalTypedOperand st' o.1 o.2) = vs := by
  induction hf with
  | nil => intro a n st _ _ _ _ _ _; exact ⟨st, fun _ => rfl, .refl _ _, rfl, rfl, rfl⟩
  | @cons t v ts vs h _ ih =>
    intro a n st hm op hp hw ha hs
    have h1 := h.size
    have h2 := hw.lt hm
    simp only [List.length_cons, slot64] at hw ha h1 h2
    let s1 := bindReg st (rn n) (.ptr (BitVec.ofNat 64 (b + a)))
    let s2 := bindReg s1 (rn (n + 1)) (loadVal st.mem (BitVec.ofNat 64 (b + a)) t)
    have f1 : Frame n st s1 := .bind _ _ (Nat.le_refl _)
    have f2 : Frame n st s2 := f1.trans (.bind s1 _ (Nat.le_succ _)) (Nat.le_refl _)
    obtain ⟨st', e, f, hm', hg, ho⟩ := ih (a := a + slot64) (n := n + 2) (st := s2) hm
      (op.mono (by omega)) ((op.eval f2).trans hp)
      (hw.sub (by simp only [slot64]; omega) (by simp only [slot64]; omega))
      (by simp only [slot64]; omega)
      (by rw [← Nat.add_assoc]; exact hs.2)
    refine ⟨st', fun rc => ?_, f2.trans f (by omega), hm', hg, ?_⟩
    · simp only [getArgs, execInstrsBy, gep_k64 rc st n hp (show a < 2 ^ 63 by omega) (by omega)]
      have hl := step_loadT rc s1 (rn (n + 1)) t (p := reg n) (eval_reg_bind _ _ _)
        ((hw.sub (Nat.le_refl _) (l := t.byteSize) (by omega)).access hm h1.1)
      simp only [s1, bind_mem] at hl
      rw [hl]
      exact e rc
    · simp only [getOps, List.map_cons, ho]
      congr 1
      show evalOperand st' (reg (n + 1)) = v
      rw [(Op.reg (n := n + 2) (n + 1) (by omega)).eval f]
      exact (eval_reg_bind _ _ _).trans hs.1

theorem putArgs_ok {p : Operand} {b : Nat} {ts : List LLVMType} {vs : List LLVMVal}
    (hf : Fits ts vs) : ∀ {a n : Nat} {st : ExecState} {os : List Operand}, WF st.mem → Op n p →
    evalOperand st p = .ptr (BitVec.ofNat 64 b) → Within st.mem (b + a) (slot64 * ts.length) →
    a + slot64 * ts.length < 2 ^ 63 →
    (∀ o ∈ os, Op n o) → os.map (evalOperand st) = vs →
    ∃ st', (∀ rc, execInstrsBy rc st (putArgs p a n (ts.zip os)) = .inr st') ∧ Frame n st st' ∧
      st'.globals = st.globals ∧ st'.mem.allocs = st.mem.allocs ∧
      st'.mem.nextAlloc = st.mem.nextAlloc ∧ Slots st'.mem (b + a) ts vs ∧
      ∀ q, q < b + a ∨ b + a + slot64 * ts.length ≤ q → st'.mem.readByte q = st.mem.readByte q := by
  induction hf with
  | nil =>
    intro a n st os _ _ _ _ _ _ _
    exact ⟨st, fun _ => by simp only [List.zip_nil_left, putArgs, execInstrsBy], .refl _ _, rfl, rfl,
      rfl, trivial, fun _ _ => rfl⟩
  | @cons t v ts vs h hf ih =>
    intro a n st os hm op hp hw ha hops hos
    cases os with
    | nil => cases hos
    | cons o os =>
    simp only [List.map_cons, List.cons.injEq] at hos
    have h1 := h.size
    have h2 := hw.lt hm
    simp only [List.length_cons, slot64] at hw ha h1 h2
    let s1 := bindReg st (rn n) (.ptr (BitVec.ofNat 64 (b + a)))
    have hot : evalTypedOperand s1 t o = v := by
      have o1 : Op n o := hops o (List.mem_cons_self ..)
      have : evalTypedOperand s1 t o = evalOperand s1 o := by
        cases h with
        | int w _ => exact o1.typed _ w
        | ptr _ => exact o1.typedPtr _
      rw [this, o1.eval (.bind _ _ (Nat.le_refl _))]; exact hos.1
    let s2 : ExecState := { s1 with mem := storeTypedVal st.mem (BitVec.ofNat 64 (b + a)) t v }
    have hal := writeBytes_allocs st.mem (BitVec.ofNat 64 (b + a)).toNat (serializeTypedVal t v)
    have hal1 : s2.mem.allocs = st.mem.allocs := hal.1
    have f1 : Frame n st s1 := .bind _ _ (Nat.le_refl _)
    have f2 : Frame n st s2 := f1
    have eo : ∀ {x}, Op n x → evalOperand s2 x = evalOperand st x := fun h => h.eval f2
    have hout : ∀ q, q < b + a ∨ b + a + t.byteSize ≤ q → s2.mem.readByte q = st.mem.readByte q :=
      fun q hq => readByte_writeBytes_outside _ _ _ _ (by
        rw [ofNat_toNat (by omega), store_length h]; exact hq)
    obtain ⟨st', e, f, hg, h3, h4, h5, h6⟩ := ih (a := a + slot64) (n := n + 1) (st := s2) (os := os)
      ⟨fun k hk => hm.sane k (hal1 ▸ hk), hal1 ▸ hm.apart⟩
      (op.mono (by omega)) ((eo op).trans hp)
      (by obtain ⟨k, hk, g1, g2, g3⟩ := hw
          exact ⟨k, hal1 ▸ hk, g1, by simp only [slot64]; omega, by simp only [slot64]; omega⟩)
      (by simp only [slot64]; omega)
      (fun x hx => (hops x (List.mem_cons_of_mem _ hx)).mono (by omega))
      ((List.map_congr_left fun x hx => eo (hops x (List.mem_cons_of_mem _ hx))).trans hos.2)
    refine ⟨st', fun rc => ?_, f2.trans f (by omega), hg, h3.trans hal1, h4.trans hal.2, ⟨?_, ?_⟩, ?_⟩
    · simp only [List.zip_cons_cons, putArgs, execInstrsBy,
        gep_k64 rc st n hp (show a < 2 ^ 63 by omega) (by omega)]
      have hl := step_storeT rc s1 t (p := reg n) (e := o) (eval_reg_bind _ _ _)
        ((hw.sub (Nat.le_refl _) (l := t.byteSize) (by omega)).access hm h1.1 true)
      rw [hot] at hl
      rw [hl]
      exact e rc
    · refine (loadVal_congr (m := s2.mem) fun q h7 h8 => h6 q (.inl ?_)).trans (loadVal_store h _ _)
      rw [ofNat_toNat (by omega)] at h8
      simp only [slot64]; omega
    · rw [Nat.add_assoc]; exact h5
    · intro q hq
      simp only [List.length_cons, slot64] at hq
      rw [h6 q (by simp only [slot64]; omega)]
      exact hout q (by omega)

end LeanNative.Loop
