import LeanNative.Roadmap.Loop.ParRound

/-!
# Source theorem for writes into disjoint slices

`slices_par`: for every number `W ≥ 1` of chunks, the buffers of the chunks put together are the
buffer of the sequential kernel. There is no condition on `n`: `n = 0`, `n < W` and uneven cuts are
covered. The only size condition is that the whole buffer is below `2^63` bytes.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

namespace Par

variable {P : Par}

/-- Before round `i` of a run over `[l, h)` whose buffer starts with the slice of round `l`. -/
structure SInv (P : Par) (s : Nat) (xs : List Arg) (l h : Nat) (L : BitVec 64) (o : Bool) (i : Nat)
    (t : St) : Prop where
  vars : ∀ v ∈ shared 0 P.params, t.vars.get v = (P.vars0 xs).get v
  lo : t.vars.get (.i64, P.lo) = L
  size : (t.bufs.get 0).size = (h - l) * s
  done : ∀ j, l ≤ j → j < i → ∀ e, e < s →
    getB (t.bufs.get 0) ((j - l) * s + e) = getB ((P.after s xs j).bufs.get 0) (j * s + e)
  todo : ∀ p, (i - l) * s ≤ p → getB (t.bufs.get 0) p = 0
  ok : t.ok = true ↔ o = true ∧ ∀ j, l ≤ j → j < i → (P.after s xs j).ok = true

/-- `f` moves offsets down by `d`, if variable `lo` holds `L`. -/
def Moves (P : Par) (L : BitVec 64) (d : Nat) (f : Exp .i64 → Exp .i64) : Prop :=
  ∀ (env : Env) (off : Exp .i64), env.get (.i64, P.lo) = L →
    ((f off).eval env).toNat = ((off.eval env).toNat + (2 ^ 64 - d)) % 2 ^ 64

theorem slices_step {s l h i : Nat} {xs : List Arg} {L : BitVec 64} {o : Bool}
    {f : Exp .i64 → Exp .i64} (hD : (P.elem.flow P.idx s P.known).isSome = true)
    (hf : Moves P L (l * s) f) (hh : h < 2 ^ 64) (hs : h * s < 2 ^ 63) (hl : l ≤ i) (hi : i < h)
    {t : St} (hI : SInv P s xs l h L o i t) :
    SInv P s xs l h L o (i + 1) ((P.elem.shift f).exec (inputBuf xs)
      (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))) := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hD
  have e1 : l * s ≤ i * s := Nat.mul_le_mul_right _ hl
  have e2 : i * s + s ≤ h * s := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have e3 : (i - l) * s = i * s - l * s := Nat.sub_mul _ _ _
  have e4 : (h - l) * s = h * s - l * s := Nat.sub_mul _ _ _
  have e5 : (i + 1 - l) * s = i * s - l * s + s := by
    rw [show i + 1 - l = (i - l) + 1 by omega, Nat.succ_mul, e3]
  have A := elem_step (P := P) (c := ⟨P.idx, s, i, l * s, P.lo, L, f⟩)
    ⟨by simp only []; omega, by simp only []; omega, e1, hf⟩ rfl rfl (xs := xs) hD hI.vars hI.lo
    (by rw [hI.size]; simp only []; omega) (fun e he => hI.todo _ (by simp only []; omega))
  simp only [] at A
  have low : ∀ v, v ∈ P.known.F → v ≠ (.i64, P.idx) → ((P.elem.shift f).exec (inputBuf xs)
      (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))).vars.get v = t.vars.get v := fun v hv hne =>
    (A.sb.vars v hv).trans (setVar_ne _ _ hne)
  refine ⟨fun v hv => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := shared_lt hv
    exact (low v (List.mem_append_right _ hv) fun e => by
      subst e; simp only [idx, Par.lo] at this; omega).trans (hI.vars v hv)
  · refine (low _ (List.mem_append_left _ (mem_i64s.mpr ⟨rfl, by simp only []; omega⟩)) fun e => ?_).trans hI.lo
    have := congrArg Prod.snd e; simp only [idx, Par.lo] at this; omega
  · exact (exec_size _ _ _ _).trans hI.size
  · intro j h1 h2 e he
    by_cases hj : j = i
    · subst hj
      rw [e3]; exact (A.sim.win e he).symm
    · have e6 : (j - l) * s + s ≤ (i - l) * s := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      rw [A.sb.out _ (by simp only []; omega)]
      exact hI.done j h1 (by omega) e he
  · intro p hp
    rw [A.sb.out _ (by simp only []; omega)]
    exact hI.todo p (by omega)
  · rw [A.sim.ok, Bool.and_eq_true, hI.ok]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j h4 h5 => ?_⟩
      by_cases hj : j = i
      · subst hj; exact h3
      · exact h2 j h4 (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j h4 h5 => h2 j h4 (by omega)⟩, h2 i hl (by omega)⟩

theorem slices_loop {s l h : Nat} {xs : List Arg} {L : BitVec 64} {o : Bool}
    {f : Exp .i64 → Exp .i64} (hD : (P.elem.flow P.idx s P.known).isSome = true)
    (hf : Moves P L (l * s) f) (hh : h < 2 ^ 64) (hs : h * s < 2 ^ 63) :
    ∀ (m i : Nat) (t : St), l ≤ i → i + m = h → SInv P s xs l h L o i t →
      SInv P s xs l h L o h (loop (fun i t => (P.elem.shift f).exec (inputBuf xs)
        (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))) 1 m i t) := by
  intro m
  induction m with
  | zero => intro i t _ hi hI; rw [Nat.add_zero] at hi; subst hi; exact hI
  | succ m ih =>
    intro i t hl hi hI
    exact ih (i + 1) _ (by omega) (by omega) (slices_step hD hf hh hs hl (by omega) hI)

theorem par_trip_one (l h : Nat) : trip l h 1 = h - l := by simp [trip]

/-- What a run over `[l, h)` leaves: its slice of the sequential buffer, and the same `ok`. -/
theorem slices_run {s l h : Nat} {xs : List Arg} {L : BitVec 64}
    {f : Exp .i64 → Exp .i64} (hD : (P.elem.flow P.idx s P.known).isSome = true)
    (hf : Moves P L (l * s) f) (hh : h < 2 ^ 64) (hs : h * s < 2 ^ 63) (hlh : l ≤ h)
    {lo hi : Exp .i64} {t : St} (h1 : (lo.eval t.vars).toNat = l) (h2 : (hi.eval t.vars).toNat = h)
    (hV : ∀ v ∈ shared 0 P.params, t.vars.get v = (P.vars0 xs).get v)
    (hL : t.vars.get (.i64, P.lo) = L) (hb : t.bufs.get 0 = zeros ((h - l) * s)) :
    let r := Stmt.exec (inputBuf xs) (.for_ P.idx lo hi (lit64 1) (P.elem.shift f)) t
    (r.bufs.get 0).size = (h - l) * s ∧
    (∀ j, l ≤ j → j < h → ∀ e, e < s →
      getB (r.bufs.get 0) ((j - l) * s + e) = getB ((P.after s xs j).bufs.get 0) (j * s + e)) ∧
    (r.ok = true ↔ t.ok = true ∧ ∀ j, l ≤ j → j < h → (P.after s xs j).ok = true) := by
  have e1 : ((lit64 1).eval t.vars).toNat = 1 := rfl
  have I0 : SInv P s xs l h L t.ok l t := by
    refine ⟨hV, hL, by rw [hb, size_zeros], fun j _ _ => by omega, fun p _ => by rw [hb, getB_zeros],
      ⟨fun h => ⟨h, fun j _ _ => by omega⟩, fun h => h.1⟩⟩
  have hn : t.need (decide (1 ≠ 0 ∧ h + 1 ≤ 2 ^ 64)) = t := by
    rw [decide_eq_true ⟨by omega, by omega⟩]; exact par_need_true t
  have R := slices_loop hD hf hh hs (h - l) l t (Nat.le_refl _) (by omega) I0
  intro r
  have hr : r = St.setVar (loop (fun i t => (P.elem.shift f).exec (inputBuf xs)
        (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))) 1 (h - l) l t) (.i64, P.idx)
        (t.vars.get (.i64, P.idx)) := by
    show Stmt.exec _ _ _ = _
    simp only [Stmt.exec, h1, h2, e1, par_trip_one, hn]
  rw [hr]
  exact ⟨R.size, R.done, R.ok⟩

/-- The arguments of a chunk, as variables. -/
theorem chunk_vars {xs : List Arg} (hx : P.shaped xs = true) (a b : Nat) :
    initVars 0 (P.params ++ [.word .i64, .word .i64]) (chunkArgs xs a b) [] =
      (((P.vars0 xs).set (.i64, P.lo) (BitVec.ofNat 64 a)).set (.i64, P.hi) (BitVec.ofNat 64 b), true) := by
  rw [chunkArgs, initVars_append hx, Nat.zero_add]
  rfl

theorem chunk_get {xs : List Arg} {a b : Nat} {v : Var} (hv : v.2 < P.lo) :
    (((P.vars0 xs).set (.i64, P.lo) (BitVec.ofNat 64 a)).set (.i64, P.hi) (BitVec.ofNat 64 b)).get v =
      (P.vars0 xs).get v := by
  have h1 : v ≠ (.i64, P.hi) := fun e => by subst e; simp only [hi, lo] at hv; omega
  have h2 : v ≠ (.i64, P.lo) := fun e => by subst e; simp only [] at hv; omega
  exact (Env.get_set_ne _ _ h1).trans (Env.get_set_ne _ _ h2)

theorem chunk_lo (V : Env) (a b : Nat) : ((V.set (.i64, P.lo) (BitVec.ofNat 64 a)).set (.i64, P.hi)
    (BitVec.ofNat 64 b)).get (.i64, P.lo) = BitVec.ofNat 64 a := by
  have h1 : ((.i64, P.lo) : Var) ≠ (.i64, P.hi) := fun e => by
    have := congrArg Prod.snd e; simp only [hi, lo] at this; omega
  exact (Env.get_set_ne _ _ h1).trans (Env.get_set_same _ (Ty.i64, P.lo) _)

theorem chunk_hi (V : Env) (a b : Nat) : ((V.set (.i64, P.lo) (BitVec.ofNat 64 a)).set (.i64, P.hi)
    (BitVec.ofNat 64 b)).get (.i64, P.hi) = BitVec.ofNat 64 b :=
  Env.get_set_same _ (Ty.i64, P.hi) _

theorem shift_id (t : Stmt) : t.shift id = t := by
  induction t <;> simp_all [Stmt.shift]

/-- A run of rounds `[a, b)` as a kernel: its buffer and its `ok`. -/
structure Window (P : Par) (s : Nat) (xs : List Arg) (a b : Nat) (k : K) (ys : List Arg) : Prop where
  res : k.denote ys = .buf ((k.run ys).bufs.get 0)
  size : ((k.run ys).bufs.get 0).size = (b - a) * s
  bytes : ∀ j, a ≤ j → j < b → ∀ e, e < s →
    getB ((k.run ys).bufs.get 0) ((j - a) * s + e) = getB ((P.after s xs j).bufs.get 0) (j * s + e)
  ok : k.inBounds ys = true ↔ ∀ j, a ≤ j → j < b → (P.after s xs j).ok = true

theorem seq_window {s : Nat} {xs : List Arg} (hk : P.kind = .slices s) (hI : P.indep = true)
    (hx : P.shaped xs = true) (hs : P.rounds xs * s < 2 ^ 63) :
    Window P s xs 0 (P.rounds xs) P.seq xs := by
  simp only [indep, hk, Bool.and_eq_true] at hI
  have hn : P.rounds xs < 2 ^ 64 := BitVec.isLt (P.count.eval (P.vars0 xs))
  have hsz : ((Exp.bin .mul P.count (lit64 s)).eval (P.vars0 xs)).toNat = P.rounds xs * s := by
    simp only [Exp.eval, BinOp.eval, BitVec.toNat_mul]
    show P.rounds xs * (s % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mul_mod_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hsq : P.seq = ⟨P.name ++ "__seq", P.params, .for_ P.idx (lit64 0) P.count (lit64 1) P.elem,
      .into (.bin .mul P.count (lit64 s))⟩ := by simp only [seq, hk]
  rw [hsq]
  have hst : K.start ⟨P.name ++ "__seq", P.params, .for_ P.idx (lit64 0) P.count (lit64 1) P.elem,
      .into (.bin .mul P.count (lit64 s))⟩ xs = St.lend ⟨P.vars0 xs, #[], true, 0⟩ 0 (P.rounds xs * s) := by
    simp only [K.start]; rw [← hsz]; congr 1
    show St.mk _ _ (P.shaped xs) _ = _
    rw [hx]; rfl
  have R := slices_run (P := P) (L := (P.vars0 xs).get (.i64, P.lo)) (f := id) (l := 0) (s := s)
    (xs := xs) (h := P.rounds xs) hI.2
    (fun env off _ => by simp only [id, Nat.zero_mul, Nat.sub_zero, Nat.add_mod_right]
                         exact (Nat.mod_eq_of_lt (BitVec.isLt (off.eval env))).symm)
    hn hs (Nat.zero_le _) (lo := lit64 0) (hi := P.count)
    (t := St.lend ⟨P.vars0 xs, #[], true, 0⟩ 0 (P.rounds xs * s)) rfl rfl (fun _ _ => rfl) rfl
    (Bufs.get_put_same _ _ _)
  rw [shift_id] at R
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold K.run; rw [hst]; exact R.1
  · unfold K.run; rw [hst]; exact R.2.1
  · unfold K.inBounds K.run; rw [hst]
    exact R.2.2.trans ⟨fun h => h.2, fun h => ⟨by simp only [St.lend, Bool.true_and, decide_eq_true hs], h⟩⟩

theorem chunk_window {s : Nat} {xs : List Arg} (hk : P.kind = .slices s) (hI : P.indep = true)
    (hx : P.shaped xs = true) (hs : P.rounds xs * s < 2 ^ 63) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ P.rounds xs) : Window P s xs a b P.chunk (chunkArgs xs a b) := by
  simp only [indep, hk, Bool.and_eq_true] at hI
  have hn : P.rounds xs < 2 ^ 64 := BitVec.isLt (P.count.eval (P.vars0 xs))
  have hbs : b * s ≤ P.rounds xs * s := Nat.mul_le_mul_right _ hb
  have hab' : a * s ≤ b * s := Nat.mul_le_mul_right _ hab
  have hsub : (b - a) * s ≤ b * s := Nat.mul_le_mul_right _ (by omega)
  generalize hV : ((P.vars0 xs).set (.i64, P.lo) (BitVec.ofNat 64 a)).set (.i64, P.hi)
    (BitVec.ofNat 64 b) = V
  have ha : V.get (.i64, P.lo) = BitVec.ofNat 64 a := by rw [← hV]; exact chunk_lo _ _ _
  have hb' : V.get (.i64, P.hi) = BitVec.ofNat 64 b := by rw [← hV]; exact chunk_hi _ _ _
  have ea : ((Exp.var P.lo : Exp .i64).eval V).toNat = a := by
    simp only [Exp.eval]; rw [ha]; exact Nat.mod_eq_of_lt (by omega)
  have eb : ((Exp.var P.hi : Exp .i64).eval V).toNat = b := by
    simp only [Exp.eval]; rw [hb']; exact Nat.mod_eq_of_lt (by omega)
  have hsz : ((Exp.bin .mul (.bin .sub (.var P.hi) (.var P.lo)) (lit64 s)).eval V).toNat =
      (b - a) * s := by
    have : ((Exp.bin .sub (.var P.hi) (.var P.lo) : Exp .i64).eval V).toNat = b - a := by
      have : ((Exp.bin .sub (.var P.hi) (.var P.lo) : Exp .i64).eval V).toNat =
        (2 ^ 64 - ((Exp.var P.lo : Exp .i64).eval V).toNat + ((Exp.var P.hi : Exp .i64).eval V).toNat)
          % 2 ^ 64 := BitVec.toNat_sub _ _
      rw [this, ea, eb]
      rw [show 2 ^ 64 - a + b = (b - a) + 2 ^ 64 by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have e : ((Exp.bin .mul (.bin .sub (.var P.hi) (.var P.lo)) (lit64 s)).eval V).toNat =
      ((Exp.bin .sub (.var P.hi) (.var P.lo) : Exp .i64).eval V).toNat * (s % 2 ^ 64) % 2 ^ 64 :=
      BitVec.toNat_mul _ _
    rw [e, this, Nat.mul_mod_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hsq : P.chunk = ⟨P.name ++ "__chunk", P.params ++ [.word .i64, .word .i64],
      .for_ P.idx (.var P.lo) (.var P.hi) (lit64 1) (P.elem.rebase (.bin .mul (.var P.lo) (lit64 s))),
      .into (.bin .mul (.bin .sub (.var P.hi) (.var P.lo)) (lit64 s))⟩ := by simp only [chunk, hk]
  rw [hsq]
  have hst : K.start ⟨P.name ++ "__chunk", P.params ++ [.word .i64, .word .i64],
      .for_ P.idx (.var P.lo) (.var P.hi) (lit64 1) (P.elem.rebase (.bin .mul (.var P.lo) (lit64 s))),
      .into (.bin .mul (.bin .sub (.var P.hi) (.var P.lo)) (lit64 s))⟩ (chunkArgs xs a b) =
      St.lend ⟨V, #[], true, 0⟩ 0 ((b - a) * s) := by
    simp only [K.start, chunk_vars hx, hV]; rw [hsz]
  have R := slices_run (P := P) (L := BitVec.ofNat 64 a) (l := a) (s := s) (xs := xs) (h := b) hI.2
    (f := fun off => .bin .sub off (.bin .mul (.var P.lo) (lit64 s)))
    (fun env off hL => by
      have e1 : ((Exp.bin .mul (.var P.lo) (lit64 s)).eval env).toNat = a * s := by
        have : ((Exp.bin .mul (.var P.lo) (lit64 s)).eval env).toNat =
          (env.get (.i64, P.lo)).toNat * (s % 2 ^ 64) % 2 ^ 64 := BitVec.toNat_mul _ _
        rw [this, hL, Nat.mul_mod_mod]
        show a % 2 ^ 64 * s % 2 ^ 64 = _
        rw [Nat.mod_mul_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have e2 : ((Exp.bin .sub off (.bin .mul (.var P.lo) (lit64 s))).eval env).toNat =
        (2 ^ 64 - ((Exp.bin .mul (.var P.lo) (lit64 s)).eval env).toNat + (off.eval env).toNat) % 2 ^ 64 :=
        BitVec.toNat_sub _ _
      rw [e2, e1, Nat.add_comm])
    (by omega) (by omega) hab (lo := .var P.lo) (hi := .var P.hi)
    (t := St.lend ⟨V, #[], true, 0⟩ 0 ((b - a) * s)) ea eb
    (fun v hv => by rw [← hV]; exact chunk_get (shared_lt hv)) ha (Bufs.get_put_same _ _ _)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold K.run; rw [hst, inputBuf_chunkArgs]; exact R.1
  · unfold K.run; rw [hst, inputBuf_chunkArgs]; exact R.2.1
  · unfold K.inBounds K.run; rw [hst, inputBuf_chunkArgs]
    exact R.2.2.trans ⟨fun h => h.2, fun h => ⟨by
      simp only [St.lend, Bool.true_and]; exact decide_eq_true (by omega), h⟩⟩

/-- The buffer of a chunk is a window of the sequential buffer. -/
theorem window_eq {s a b n : Nat} {xs ys zs : List Arg} {k k' : K} (h : Window P s xs a b k ys)
    (h' : Window P s xs 0 n k' zs) (hb : b ≤ n) (p : Nat) (hp : p < (b - a) * s) :
    getB ((k.run ys).bufs.get 0) p = getB ((k'.run zs).bufs.get 0) (a * s + p) := by
  have hs : 0 < s := by
    refine Nat.pos_of_ne_zero fun e => ?_
    subst e; simp at hp
  have hj : p / s < b - a := (Nat.div_lt_iff_lt_mul hs).mpr hp
  have hm := Nat.mod_lt p hs
  have e := Nat.div_add_mod p s
  rw [Nat.mul_comm] at e
  generalize p / s = q at *
  generalize p % s = r at *
  have h1 := h.bytes (a + q) (by omega) (by omega) _ hm
  have h2 := h'.bytes (a + q) (by omega) (by omega) _ hm
  rw [show a + q - a = q by omega, e] at h1
  rw [Nat.sub_zero] at h2
  rw [h1, ← h2, Nat.add_mul, Nat.add_assoc, e]

/-- **Source theorem, slices**: `W` chunks give the sequential result. -/
theorem slices_par {s W : Nat} {xs : List Arg} (hk : P.kind = .slices s) (hI : P.indep = true)
    (hx : P.shaped xs = true) (hs : P.rounds xs * s < 2 ^ 63) (hW : 0 < W) :
    P.parDenote W xs = P.seq.denote xs := by
  have S := seq_window hk hI hx hs
  have C : ∀ k, k < W → Window P s xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1)) P.chunk
      (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) := fun k h =>
    chunk_window hk hI hx hs (cut_succ _ _ _) (cut_le (by omega) hW)
  rw [S.res]
  simp only [parDenote, hk]
  congr 1
  refine glue (off := fun k => cut (P.rounds xs) W k * s) (by simp only [cut_zero, Nat.zero_mul])
    (fun k h => ?_) (fun k h p hp => ?_) ?_
  · simp only [part, (C k h).res, Res.bytes, (C k h).size, Nat.sub_mul]
    have := Nat.mul_le_mul_right s (cut_succ (P.rounds xs) W k); omega
  · simp only [part, (C k h).res, Res.bytes] at hp ⊢
    rw [(C k h).size] at hp
    exact window_eq (C k h) S (cut_le (by omega) hW) p hp
  · rw [S.size]; simp only [cut_all hW, Nat.sub_zero]

/-- If the sequential run is in contract, so is every chunk. -/
theorem slices_ok {s W : Nat} {xs : List Arg} (hk : P.kind = .slices s) (hI : P.indep = true)
    (hx : P.shaped xs = true) (hs : P.rounds xs * s < 2 ^ 63) (hW : 0 < W) :
    P.seq.inBounds xs = true ↔ ∀ k, k < W →
      P.chunk.inBounds (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1))) = true := by
  have S := seq_window hk hI hx hs
  rw [S.ok]
  constructor
  · intro h k hk'
    rw [(chunk_window hk hI hx hs (cut_succ _ _ _) (cut_le (by omega) hW)).ok]
    exact fun j h1 h2 => h j (Nat.zero_le _) (Nat.lt_of_lt_of_le h2 (cut_le (by omega) hW))
  · intro h j _ hj
    have key : ∀ m, m ≤ W → j < cut (P.rounds xs) W m → (P.after s xs j).ok = true := by
      intro m
      induction m with
      | zero => intro _ h0; rw [cut_zero] at h0; omega
      | succ m ih =>
        intro hm hj'
        by_cases hc : j < cut (P.rounds xs) W m
        · exact ih (by omega) hc
        · have := h m (by omega)
          rw [(chunk_window hk hI hx hs (cut_succ _ _ _) (cut_le (by omega) hW)).ok] at this
          exact this j (by omega) hj'
    exact key W (Nat.le_refl _) (by rw [cut_all hW]; exact hj)

end Par

end LeanNative.Loop
