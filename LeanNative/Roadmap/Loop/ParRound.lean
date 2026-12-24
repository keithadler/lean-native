import LeanNative.Roadmap.Loop.ParSim

/-!
# One round, wherever it runs

`Par.after i` is the state after round `i` started from the arguments alone, with a zeroed buffer.
Every run of round `i`, in the sequential kernel or in any chunk, gives the same bytes in its slice,
the same readable variables and the same `ok` (`elem_step`).
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

/-! ## Byte arrays -/

theorem bytes_ext {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → getB a i = getB b i) : a = b := by
  refine ByteArray.ext (Array.ext hs fun i h1 h2 => ?_)
  have := h i h1
  rw [getB_eq, getB_eq, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  exact this

theorem getB_append (a b : ByteArray) (i : Nat) :
    getB (a ++ b) i = if i < a.size then getB a i else getB b (i - a.size) := by
  have : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  rw [getB_eq, getB_eq, getB_eq, this, Array.getElem?_append]
  split
  · rename_i h; rw [ite_eq_left (show i < a.size from h)]
  · rename_i h; rw [ite_eq_right (show ¬ i < a.size from h)]; rfl

theorem getB_out {a : ByteArray} {i : Nat} (h : a.size ≤ i) : getB a i = 0 := by
  unfold getB; rw [dite_eq_right (by omega)]

theorem size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := ByteArray.size_append

theorem joinBytes_append (a b : List ByteArray) : joinBytes (a ++ b) = joinBytes a ++ joinBytes b := by
  induction a with
  | nil => simp [joinBytes]
  | cons x r ih => simp only [List.cons_append, joinBytes, ih, ByteArray.append_assoc]

/-- Parts that lie one after the other from `off k` on are, put together, the whole. -/
theorem glue_bytes {B : ByteArray} {off : Nat → Nat} {part : Nat → ByteArray} (h0 : off 0 = 0) :
    ∀ W, (∀ k, k < W → off k + (part k).size = off (k + 1)) →
    (∀ k, k < W → ∀ p, p < (part k).size → getB (part k) p = getB B (off k + p)) →
    (joinBytes ((List.range W).map part)).size = off W ∧
    ∀ p, p < off W → getB (joinBytes ((List.range W).map part)) p = getB B p := by
  intro W
  induction W with
  | zero => intro _ _; exact ⟨h0.symm, fun p hp => by omega⟩
  | succ W ih =>
    intro hs hb
    obtain ⟨i1, i2⟩ := ih (fun k hk => hs k (by omega)) (fun k hk => hb k (by omega))
    have hW := hs W (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, joinBytes_append,
      joinBytes, ByteArray.append_empty]
    refine ⟨by rw [size_append, i1, hW], fun p hp => ?_⟩
    rw [getB_append, i1]
    split
    · rename_i h; exact i2 p h
    · rw [hb W (by omega) _ (by omega)]; congr 1; omega

theorem glue {B : ByteArray} {off : Nat → Nat} {part : Nat → ByteArray} (h0 : off 0 = 0) {W : Nat}
    (hs : ∀ k, k < W → off k + (part k).size = off (k + 1))
    (hb : ∀ k, k < W → ∀ p, p < (part k).size → getB (part k) p = getB B (off k + p))
    (hB : B.size = off W) : joinBytes ((List.range W).map part) = B := by
  obtain ⟨h1, h2⟩ := glue_bytes h0 W hs hb
  exact bytes_ext (h1.trans hB.symm) fun p hp => h2 p (h1 ▸ hp)

/-- Parts of `w` bytes each, one after the other. -/
theorem glue_get {part : Nat → ByteArray} {w : Nat} : ∀ W, (∀ k, k < W → (part k).size = w) →
    (joinBytes ((List.range W).map part)).size = W * w ∧
    ∀ k, k < W → ∀ p, p < w →
      getB (joinBytes ((List.range W).map part)) (k * w + p) = getB (part k) p := by
  intro W
  induction W with
  | zero => intro _; exact ⟨by simp [joinBytes], fun k hk => by omega⟩
  | succ W ih =>
    intro hs
    obtain ⟨i1, i2⟩ := ih fun k hk => hs k (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, joinBytes_append,
      joinBytes, ByteArray.append_empty]
    refine ⟨by rw [size_append, i1, hs W (by omega), Nat.succ_mul], fun k hk p hp => ?_⟩
    rw [getB_append, i1]
    by_cases h : k < W
    · have : k * w + w ≤ W * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      rw [ite_eq_left (by omega), i2 k h p hp]
    · have : k = W := by omega
      subst this
      rw [ite_eq_right (by omega)]; congr 1; omega

/-! ## The cuts -/

theorem cut_zero (n W : Nat) : cut n W 0 = 0 := by simp [cut]

theorem cut_all {n W : Nat} (h : 0 < W) : cut n W W = n := by
  have := Nat.mod_lt n h
  rw [cut, Nat.min_eq_right (by omega)]; exact Nat.div_add_mod n W

theorem cut_succ (n W k : Nat) : cut n W k ≤ cut n W (k + 1) := by
  unfold cut; rw [Nat.succ_mul]
  generalize n / W = a; generalize n % W = b; omega

theorem cut_mono (n W : Nat) {j k : Nat} (h : j ≤ k) : cut n W j ≤ cut n W k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (cut_succ _ _ _)

theorem cut_le {n W k : Nat} (h : k ≤ W) (hW : 0 < W) : cut n W k ≤ n :=
  Nat.le_trans (cut_mono n W h) (Nat.le_of_eq (cut_all hW))

/-! ## Arguments -/

theorem initVars_append {ps qs : List PTy} {ys : List Arg} : ∀ {j : Nat} {xs : List Arg} {e : Env},
    (initVars j ps xs e).2 = true →
    initVars j (ps ++ qs) (xs ++ ys) e = initVars (j + ps.length) qs ys (initVars j ps xs e).1 := by
  induction ps with
  | nil =>
    intro j xs e h
    cases xs with
    | nil => rfl
    | cons x xs => simp [initVars] at h
  | cons p ps ih =>
    intro j xs e h
    cases xs with
    | nil => cases p <;> simp [initVars] at h
    | cons x xs =>
      cases p with
      | word w =>
        cases x with
        | bytes b => simp [initVars] at h
        | word w' v =>
          by_cases hw : w' = w
          · subst hw
            simp only [initVars, dite_true] at h
            simp only [List.cons_append, initVars, dite_true, List.length_cons]
            rw [ih h]; congr 1; omega
          · simp [initVars, hw] at h
      | bytes =>
        cases x with
        | word w v => simp [initVars] at h
        | bytes b =>
          simp only [initVars] at h
          simp only [List.cons_append, initVars, List.length_cons]
          rw [ih h]; congr 1; omega

theorem inputBuf_chunkArgs (xs : List Arg) (a b : Nat) : inputBuf (Par.chunkArgs xs a b) = inputBuf xs := by
  funext j
  unfold inputBuf Par.chunkArgs
  rw [List.getElem?_append]
  by_cases h : j < xs.length
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, List.getElem?_eq_none (l := xs) (by omega)]
    match j - xs.length with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

theorem shared_lt {v : Var} : ∀ {ps : List PTy} {j : Nat}, v ∈ shared j ps → v.2 < j + ps.length := by
  intro ps
  induction ps with
  | nil => intro j h; cases h
  | cons p ps ih =>
    intro j h
    have : v.2 = j ∨ v ∈ shared (j + 1) ps := by
      cases p <;> exact (List.mem_cons.mp h).imp_left fun e => by rw [e]
    rw [List.length_cons]
    rcases this with h | h
    · omega
    · have := ih h; omega

theorem mem_i64s {a r : Nat} {v : Var} : v ∈ i64s a r ↔ v.1 = .i64 ∧ a ≤ v.2 ∧ v.2 < a + r := by
  unfold i64s
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨v.2, h2, by rw [← h1]⟩

theorem lit64_eval (env : Env) (n : Nat) : ((lit64 n).eval env).toNat = n % 2 ^ 64 := rfl

/-! ## A round -/

namespace Par

variable (P : Par)

/-- The variables as the arguments leave them. -/
def vars0 (xs : List Arg) : Env := (initVars 0 P.params xs []).1

/-- Do the arguments have the declared shape? -/
def shaped (xs : List Arg) : Bool := (initVars 0 P.params xs []).2

/-- Before round `i`: nothing but the arguments, the index and zeros. -/
def before (s : Nat) (xs : List Arg) (i : Nat) : St :=
  St.setVar { vars := P.vars0 xs, bufs := #[zeros (i * s + s)] } (.i64, P.idx) (BitVec.ofNat 64 i)

/-- After round `i`, started from the arguments alone. -/
def after (s : Nat) (xs : List Arg) (i : Nat) : St := P.elem.exec (inputBuf xs) (P.before s xs i)

variable {P}

theorem shared_lt {v : Var} (h : v ∈ shared 0 P.params) : v.2 < P.lo := by
  have := Loop.shared_lt h; unfold lo; omega

theorem known_ok {c : Ctx} (hx : c.x = P.idx) (hq : c.q = P.lo ∨ c.q = P.hi ∨ c.q = P.idx) :
    KOk c P.known where
  x := List.mem_append_left _ (mem_i64s.mpr ⟨rfl, by rw [hx]; simp only [idx, lo]; omega⟩)
  q := List.mem_append_left _ (mem_i64s.mpr ⟨rfl, by simp only [idx, lo, hi] at *; omega⟩)
  u y k h := by cases h

theorem elem_step {c : Ctx} (hc : c.OK) (hx : c.x = P.idx) (hq : c.q = P.lo) {xs : List Arg}
    {D : List Var} (hD : P.elem.flow P.idx c.s P.known = some D) {t : St}
    (hV : ∀ v ∈ shared 0 P.params, t.vars.get v = (P.vars0 xs).get v)
    (hL : t.vars.get (.i64, P.lo) = c.L)
    (hsz : c.i * c.s - c.d + c.s ≤ (t.bufs.get 0).size)
    (hz : ∀ e, e < c.s → getB (t.bufs.get 0) (c.i * c.s - c.d + e) = 0) :
    After c t.ok P.known D (P.before c.s xs c.i) (t.setVar (.i64, P.idx) (BitVec.ofNat 64 c.i))
      (P.after c.s xs c.i) ((P.elem.shift c.f).exec (inputBuf xs)
        (t.setVar (.i64, P.idx) (BitVec.ofNat 64 c.i))) := by
  have hb : Bufs.get (P.before c.s xs c.i).bufs 0 = zeros (c.i * c.s + c.s) := rfl
  refine flow_sim hc (inputBuf xs) P.elem (by rw [hx]; exact hD) (known_ok hx (.inl hq)) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsz, ?_, ?_⟩
  · rw [hx]; exact Env.get_set_same _ _ _
  · rw [hq]; exact (setVar_ne _ _ (fun h => by
      have := congrArg Prod.snd h; simp only [idx, lo] at this; omega)).trans hL
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (Env.get_set_same _ (Ty.i64, P.idx) _).trans
        (Env.get_set_same t.vars (Ty.i64, P.idx) (BitVec.ofNat 64 c.i)).symm
    · have := shared_lt hv
      have hne : v ≠ (.i64, P.idx) := fun e => by subst e; simp only [idx, lo] at this; omega
      exact (setVar_ne _ _ hne).trans ((hV v hv).symm.trans (setVar_ne _ _ hne).symm)
  · intro y k h; cases h
  · intro n h; cases h
  · rw [hb, size_zeros]; exact Nat.le_refl _
  · intro e he; rw [hb, getB_zeros]; exact (hz e he).symm
  · show t.ok = (t.ok && true); rw [Bool.and_true]

end Par

end LeanNative.Loop
