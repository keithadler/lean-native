import LeanNative.Roadmap.Loop.WalshOrderGroups

/-!
# Radix 8, and all passes

A radix-8 step is a radix-2 step and a radix-4 step at twice the distance (`LevC.eight`). The butterfly is a list of
loads, of register operations and of stores; each list has one lemma by induction (`loads_ok`, `ops_ok`, `outs_ok`).
-/

namespace LeanNative.Loop.WalshO
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open LeanNative.Loop.Walsh (G2 G4 Lev T T_zero split_pow)
open LeanNative.Loop.WalshP (addv subv Ix Ix.regs vget add_ev sub_ev vset_ev rg_exec rg_around)

section
variable {b O N Z : Nat}

/-! ## The numbers -/

/-- The sums (`e = 0`) or the differences of the neighbours `2 d` and `2 d + 1`. -/
def h8 (P : Nat → UInt32) (e d : Nat) : UInt32 := if e = 0 then P (2 * d) + P (2 * d + 1) else P (2 * d) - P (2 * d + 1)
/-- New words of a radix-8 group with the words `P`. -/
def g8 (P : Nat → UInt32) (c : Nat) : UInt32 := match c / 2 with
  | 0 => (h8 P (c % 2) 0 + h8 P (c % 2) 1) + (h8 P (c % 2) 2 + h8 P (c % 2) 3)
  | 1 => (h8 P (c % 2) 0 - h8 P (c % 2) 1) + (h8 P (c % 2) 2 - h8 P (c % 2) 3)
  | 2 => (h8 P (c % 2) 0 + h8 P (c % 2) 1) - (h8 P (c % 2) 2 + h8 P (c % 2) 3)
  | _ => (h8 P (c % 2) 0 - h8 P (c % 2) 1) - (h8 P (c % 2) 2 - h8 P (c % 2) 3)
def G8 (A : Nat → UInt32) (h q i c : Nat) : UInt32 := g8 (fun d => A (pos 8 h q i d)) c

theorem h8_congr {P P' : Nat → UInt32} (h : ∀ d, d < 8 → P d = P' d) (e : Nat) {d : Nat} (hd : d < 4) : h8 P e d = h8 P' e d := by
  unfold h8; rw [h _ (by omega), h _ (by omega)]
theorem G8_congr {h : Nat} (A B : Nat → UInt32) (q i : Nat)
    (e : ∀ c, c < 8 → A (pos 8 h q i c) = B (pos 8 h q i c)) : G8 A h q i = G8 B h q i := by
  funext c
  unfold G8 g8
  rw [h8_congr e _ (d := 0) (by omega), h8_congr e _ (d := 1) (by omega), h8_congr e _ (d := 2) (by omega),
    h8_congr e _ (d := 3) (by omega)]

/-- All words after a radix-2 step at distance `h`. -/
def half2 (A : Nat → UInt32) (h r : Nat) : UInt32 := if r / h % 2 = 0 then A r + A (r + h) else A (r - h) - A r

theorem half2_pos (A : Nat → UInt32) {h q i c : Nat} (hi : i < h) (hc : c < 2) :
    half2 A h (pos 2 h q i c) = G2 A h q i c := by
  have e : pos 2 h q i c = h * (2 * q + c) + i := by
    unfold pos; rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm c h, Nat.mul_left_comm q 2 h, Nat.mul_left_comm h 2 q, Nat.mul_comm q h]
  have d : pos 2 h q i c / h % 2 = c := by
    rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; omega
  unfold half2
  rw [d]
  match c, hc with
  | 0, _ => rw [ite_eq_left rfl]; exact congrArg (fun x => A (pos 2 h q i 0) + A x) (by unfold pos; omega)
  | 1, _ => rw [ite_eq_right (by decide)]; exact congrArg (fun x => A x - A (pos 2 h q i 1)) (by unfold pos; omega)

theorem pos_eight (h q i e d : Nat) : pos 4 (2 * h) q (e * h + i) d = pos 8 h q i (2 * d + e) := by
  unfold pos
  rw [Nat.add_mul, show q * (4 * (2 * h)) = q * (8 * h) by rw [← Nat.mul_assoc 4 2 h], show d * (2 * h) = 2 * d * h by ac_rfl]
  omega
theorem pos_two (h q i e d : Nat) : pos 2 h (4 * q + d) i e = pos 8 h q i (2 * d + e) := by
  unfold pos
  rw [Nat.add_mul, Nat.add_mul, show 4 * q * (2 * h) = q * (8 * h) by
    rw [Nat.mul_comm 4 q, Nat.mul_assoc, ← Nat.mul_assoc 4 2 h], show d * (2 * h) = 2 * d * h by ac_rfl]
  omega

theorem half2_eight (A : Nat → UInt32) {h q i e d : Nat} (hi : i < h) (he : e < 2) :
    half2 A h (pos 4 (2 * h) q (e * h + i) d) = h8 (fun j => A (pos 8 h q i j)) e d := by
  rw [pos_eight, ← pos_two, half2_pos A hi he]
  match e, he with
  | 0, _ => simp only [G2, pos_two]; rfl
  | 1, _ => simp only [G2, pos_two]; rfl

theorem LevC.eight {f : Nat → UInt32} {g M Q k : Nat} {A A' : Nat → UInt32} (L : LevC f g M k A)
    (hM : M = Q * (8 * 2 ^ k)) (hk : k + 2 < 64) (hg : 0 < g) (hA : ∀ q i c, q < Q → i < g * 2 ^ k → c < 8 →
      A' (pos 8 (g * 2 ^ k) q i c) = G8 A (g * 2 ^ k) q i c) : LevC f g M (k + 3) A' := by
  have h0 : 0 < g * 2 ^ k := Nat.mul_pos hg (Nat.two_pow_pos k)
  have L1 : LevC f g M (k + 1) (half2 A (g * 2 ^ k)) :=
    L.two (Q := Q * 4) (by rw [hM, Nat.mul_assoc, ← Nat.mul_assoc 4 2]) (by omega) fun q i c _ hi hc => half2_pos A hi hc
  refine L1.four (Q := Q) (by rw [hM, Nat.pow_succ', ← Nat.mul_assoc 4 2]) (by omega) fun q i c hq hi hc => ?_
  have e2 : g * 2 ^ (k + 1) = 2 * (g * 2 ^ k) := by rw [Nat.pow_succ']; ac_rfl
  rw [e2] at hi ⊢
  generalize g * 2 ^ k = h at *
  obtain ⟨e, i', he, hi', rfl⟩ : ∃ e i', e < 2 ∧ i' < h ∧ i = e * h + i' := by
    by_cases x : i < h
    · exact ⟨0, i, by omega, x, by omega⟩
    · exact ⟨1, i - h, by omega, by omega, by omega⟩
  rw [pos_eight, hA q i' _ hq hi' (by omega)]
  have e1 : (2 * c + e) / 2 = c := by omega
  have e3 : (2 * c + e) % 2 = e := by omega
  unfold G8 g8
  rw [e1, e3]
  match c, hc with
  | 0, _ => simp only [G4, half2_eight A hi' he]
  | 1, _ => simp only [G4, half2_eight A hi' he]
  | 2, _ => simp only [G4, half2_eight A hi' he]
  | 3, _ => simp only [G4, half2_eight A hi' he]

/-! ## The butterfly -/

/-- The vector registers have the lanes `F`. -/
def VR (s : St) (F : Nat → Nat → W32) : Prop := ∀ v, (w v).eval s.vars = L16 (F v)
def upd (F : Nat → Nat → W32) (v : Nat) (f : Nat → W32) : Nat → Nat → W32 := fun v' => if v' = v then f else F v'

theorem VR.ex (s : St) : ∃ F, VR s F := by
  refine ⟨fun v l => if h : l < 16 then ((w v).eval s.vars)[l] else 0, fun v => ?_⟩
  apply Vector.ext
  intro i hi
  simp [L16]

theorem VR.set {s : St} {F : Nat → Nat → W32} (R : VR s F) (v : Nat) (f : Nat → W32) :
    VR (s.setVar (.vec 16 .i32, v) (L16 f)) (upd F v f) := fun v' => by
  unfold upd
  by_cases h : v' = v
  · subst h; rw [ite_eq_left rfl]; exact setVar_same _ _ _
  · rw [ite_eq_right h]; exact (vget s _ h).trans (R v')

/-- The lanes of the result of an operation. -/
def Op.val (F : Nat → Nat → W32) (o : Op) (l : Nat) : W32 :=
  if o.2.1 then F o.2.2.1 l - F o.2.2.2 l else F o.2.2.1 l + F o.2.2.2 l

theorem Op.exp_ev {s : St} {F : Nat → Nat → W32} (R : VR s F) (o : Op) : o.exp.eval s.vars = L16 (o.val F) := by
  obtain ⟨d, _ | _, x, y⟩ := o
  · exact add_ev (R x) (R y)
  · exact sub_ev (R x) (R y)

theorem Cx.same {s u : St} (C : Cx b O Z s) (h : Same s u) : Cx b O Z u :=
  ⟨h.ok.trans C.ok, (h.rg 21).trans C.o, (h.sz b).trans C.z⟩

theorem loads_ok (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {p : Nat → Q} {P : Nat → Nat} (l : List Nat)
    (hp : ∀ i, i ∈ l → Ix s (p i) (P i) ∧ P i < N) : ∀ {u : St} {F : Nat → Nat → W32}, Same s u → VR u F →
    Same s ((block (l.map fun i => ldv b i (p i))).exec inp u) ∧ VR ((block (l.map fun i => ldv b i (p i))).exec inp u)
      (l.foldl (fun F i => upd F i fun l => (ln b O s l (P i)).toBitVec) F) := by
  induction l with
  | nil => exact fun h R => ⟨h, R⟩
  | cons i l ih =>
    intro u F h R
    obtain ⟨h1, h2⟩ := hp i (.head _)
    rw [List.map_cons, exec_block_cons, ldv_ok S (C.same h) (h1 u h.rg) h2,
      show (fun l => (ln b O u l (P i)).toBitVec) = fun l => (ln b O s l (P i)).toBitVec by unfold ln; rw [h.bufs]]
    exact ih (fun j hj => hp j (.tail _ hj)) (h.trans (Same.vec _ _ _)) (R.set _ _)

theorem ops_ok {inp : Nat → ByteArray} {s : St} (l : List Op) : ∀ {u : St} {F : Nat → Nat → W32}, Same s u → VR u F →
    Same s ((block (l.map fun o => Stmt.vset 16 .i32 o.1 o.exp)).exec inp u) ∧
      VR ((block (l.map fun o => Stmt.vset 16 .i32 o.1 o.exp)).exec inp u) (l.foldl (fun F o => upd F o.1 (o.val F)) F) := by
  induction l with
  | nil => exact fun h R => ⟨h, R⟩
  | cons o l ih =>
    intro u F h R
    rw [List.map_cons, exec_block_cons, vset_ev (o.exp_ev R)]
    exact ih (h.trans (Same.vec _ _ _)) (R.set _ _)

theorem outs_ok (S : Ar O N Z) {inp : Nat → ByteArray} {F : Nat → Nat → W32} {p : Nat → Q} {P : Nat → Nat} (l : List Op) :
    ∀ {s : St}, Cx b O Z s → VR s F → (∀ i, i ∈ l.map (·.1) → Ix s (p i) (P i) ∧ P i < N) →
    ((block (l.map fun o => stv b (p o.1) o.exp)).exec inp s).ok = true ∧
      Out b O N s ((block (l.map fun o => stv b (p o.1) o.exp)).exec inp s) ∧ ∀ x, x < 16 → ∀ r,
      ln b O ((block (l.map fun o => stv b (p o.1) o.exp)).exec inp s) x r =
        l.foldl (fun A o => fun r => if r = P o.1 then ⟨o.val F x⟩ else A r) (ln b O s x) r := by
  induction l with
  | nil => exact fun C _ _ => ⟨C.ok, Out.rfl, fun _ _ _ => rfl⟩
  | cons o l ih =>
    intro s C R hp
    obtain ⟨h1, h2⟩ := hp o.1 (.head _)
    rw [List.map_cons, exec_block_cons, stv_ok S C (h1 s fun _ => rfl) h2 (o.exp_ev R)]
    have z : (16 * (O + P o.1) + 16) * 4 ≤ (s.bufs.get b).size := by rw [C.z]; exact S.lt h2
    obtain ⟨r1, r2, r3⟩ := ih (s := putV s b (16 * (O + P o.1)) (o.val F)) (C.put S h2 _) R fun i hi => hp i (.tail _ hi)
    refine ⟨r1, (out_putV z h2).trans r2, fun x hx r => ?_⟩
    rw [r3 x hx r, List.foldl_cons]
    have e : ln b O (putV s b (16 * (O + P o.1)) (o.val F)) x = fun r => if r = P o.1 then ⟨o.val F x⟩ else ln b O s x r :=
      funext fun r => ln_putV z hx
    rw [e]

theorem but8_ok (S : Ar O N Z) {inp : Nat → ByteArray} {s : St} (C : Cx b O Z s) {p : Nat → Q} {P : Nat → Nat}
    (hp : ∀ i, i < 8 → Ix s (p i) (P i) ∧ P i < N) (inj : ∀ i j, i < 8 → j < 8 → P i = P j → i = j) :
    let r := (block (but8 b p)).exec inp s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 →
      (∀ c, c < 8 → ln b O r l (P c) = g8 (fun d => ln b O s l (P d)) c) ∧
      ∀ x, (∀ c, c < 8 → x ≠ P c) → ln b O r l x = ln b O s l x := by
  intro r
  obtain ⟨F, R⟩ := VR.ex s
  obtain ⟨a1, a2⟩ := loads_ok S (inp := inp) C (p := p) (P := P) (List.range 8) (fun i hi => hp i (List.mem_range.1 hi)) Same.rfl R
  obtain ⟨b1, b2⟩ := ops_ok (inp := inp) ops8 a1 a2
  have e : r = (block (outs8.map fun o => stv b (p o.1) o.exp)).exec inp ((block (ops8.map fun o => Stmt.vset 16 .i32 o.1 o.exp)).exec inp
      ((block ((List.range 8).map fun i => ldv b i (p i))).exec inp s)) := by
    show (block (but8 b p)).exec inp s = _
    rw [but8, exec_append, exec_append]
  rw [e]
  have lt : ∀ i, i ∈ outs8.map (·.1) → i < 8 := by decide
  obtain ⟨c1, c2, c3⟩ := outs_ok S (inp := inp) (p := p) (P := P) outs8 (C.same b1) b2 fun i hi =>
    ⟨fun u hu => (hp i (lt i hi)).1 u fun j => (hu j).trans (b1.rg j), (hp i (lt i hi)).2⟩
  generalize (block (ops8.map fun o => Stmt.vset 16 .i32 o.1 o.exp)).exec inp
    ((block ((List.range 8).map fun i => ldv b i (p i))).exec inp s) = t at b1 c1 c2 c3 ⊢
  have ht : ∀ l, ln b O t l = ln b O s l := fun l => by unfold ln; rw [b1.bufs]
  refine ⟨c1, fun y hy => (c2 y hy).trans (by rw [b1.bufs]), fun l hl => ⟨fun c hc => ?_, fun x hx => ?_⟩⟩
  · rw [c3 l hl]
    have ne : ∀ j, j < 8 → c ≠ j → P c ≠ P j := fun j hj h h' => h (inj c j hc hj h')
    match c, hc with
    | 0, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 1 (by decide) (by decide), ne 2 (by decide) (by decide), ne 3 (by decide) (by decide), ne 4 (by decide) (by decide), ne 5 (by decide) (by decide), ne 6 (by decide) (by decide), ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 1, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 2 (by decide) (by decide), ne 3 (by decide) (by decide), ne 4 (by decide) (by decide), ne 5 (by decide) (by decide), ne 6 (by decide) (by decide), ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 2, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 3 (by decide) (by decide), ne 4 (by decide) (by decide), ne 5 (by decide) (by decide), ne 6 (by decide) (by decide), ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 3, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 4 (by decide) (by decide), ne 5 (by decide) (by decide), ne 6 (by decide) (by decide), ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 4, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 5 (by decide) (by decide), ne 6 (by decide) (by decide), ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 5, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 6 (by decide) (by decide), ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 6, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ne 7 (by decide) (by decide), ite_true, ite_false]; rfl
    | 7, _ => simp only [outs8, List.foldl_cons, List.foldl_nil, ite_true]; rfl
  · rw [c3 l hl]
    simp only [outs8, List.foldl_cons, List.foldl_nil, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide),
      hx 4 (by decide), hx 5 (by decide), hx 6 (by decide), hx 7 (by decide), ite_false, ht]

theorem pass8_ok {inp : Nat → ByteArray} {s : St} {Q h : Nat} {hE : E3.Q} (S : Ar O N Z) (C : Cx b O Z s) (h14 : rg s 14 = N)
    (hh : rg s 11 = h) (D : Dist hE h) (h0 : 0 < h) (hN : 0 < N) (hQ : N = Q * (8 * h)) :
    let r := (pass8 b hE).exec inp s
    r.ok = true ∧ Out b O N s r ∧ ∀ l, l < 16 → ∀ q i c, q < Q → i < h → c < 8 →
      ln b O r l (pos 8 h q i c) = G8 (ln b O s l) h q i c := by
  have hz := S.z
  have hz' := S.h
  have hle : 8 * h ≤ N := by
    rw [hQ]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hQ; omega)
  have as : ∀ n, (Ty.i64, n) ∉ (block (but8 b fun i => E3.q 12 + hE * c i + E3.q 13)).assigned := fun n => by
    simp [but8, ops8, outs8, List.range_succ, block, Stmt.assigned, ldv, stv]
  refine pass_ok (fun A => G8 A h) S C (by omega) h14 hh D h0 hN hQ
    (((D s hh).mul (.lit 8 (by omega)) (by omega)).to (by omega)) (as _) (as _) (as _) G8_congr ?_
  intro u q j Cu h11 h12 h13 hq hj
  have k := fun c hc => hQ ▸ pos_lt (R := 8) (c := c) hq hj hc
  refine but8_ok (inp := inp) S Cu (P := pos 8 h q j) (fun d hd => ⟨fun v hv => ?_, k d hd⟩)
    fun d d' hd hd' e => (pos_inj hj hd hj hd' e).2.2
  obtain ⟨e11, e12, e13⟩ := Ix.regs h11 h12 h13 v hv
  have hk := k d hd
  have hdh : d * h ≤ 8 * h := Nat.mul_le_mul_right h (by omega)
  unfold pos at hk ⊢
  have m : EvN v.vars (hE * c d) (d * h) := ((D v e11).mul (.lit d (by omega)) (by rw [Nat.mul_comm]; omega)).to (Nat.mul_comm ..)
  exact ((e12.add m (by omega)).add e13 (by omega)).to (by omega)

/-! ## All passes -/

theorem pass4_as {e : Q} {v : Var} (h : v ∉ (pass4 0 (c 0)).assigned) : v ∉ (pass4 b e).assigned := h
theorem pass8_as {e : Q} {v : Var} (h : v ∉ (pass8 0 (c 0)).assigned) : v ∉ (pass8 b e).assigned := h
theorem groups_as {g : Nat} {v : Var} (h : v ∉ (block (groups 0 0)).assigned) : v ∉ (block (groups b g)).assigned := h
theorem groups_writes {g b' : Nat} (h : b' ≠ b) : b' ∉ (block (groups b g)).writes := by
  simp [groups, block, Stmt.writes, pass8, pass4, pass2, but8, ops8, outs8, List.range_succ, but4, but2, round8, round4, ldv, stv, h]

/-- The groups of `2 ^ k` rows are done. -/
structure At (b O N g M k : Nat) (s u : St) : Prop where
  h : rg u 11 = g * 2 ^ k
  out : Out b O N s u
  lev : ∀ l, l < 16 → LevC (ln b O s l) g M k (ln b O u l)

theorem four_ok {inp : Nat → ByteArray} {s u : St} {g ρ k : Nat} {hE e : Q} (S : Ar O (g * 2 ^ ρ) Z) (hg : 0 < g) (hρ : ρ ≤ 33)
    (Cu : Cx b O Z u) (h14 : rg u 14 = g * 2 ^ ρ) (A : At b O (g * 2 ^ ρ) g (2 ^ ρ) k s u) (D : Dist hE (g * 2 ^ k))
    (he : ∀ v : St, rg v 11 = g * 2 ^ k → EvN v.vars e (g * 2 ^ (k + 2))) (h : k + 2 ≤ ρ) :
    let r := (Stmt.seq (pass4 b hE) (.set .i64 11 e)).exec inp u
    r.ok = true ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) (k + 2) s r := by
  have hM : 2 ^ ρ = 2 ^ (ρ - k - 2) * (4 * 2 ^ k) := split_pow (m := ρ) (r := 2) h
  have hQ : g * 2 ^ ρ = 2 ^ (ρ - k - 2) * (4 * (g * 2 ^ k)) := by
    rw [hM]; ac_rfl
  obtain ⟨r1, r2, r3⟩ := pass4_ok (inp := inp) S Cu h14 A.h D (Nat.mul_pos hg (Nat.two_pow_pos k))
    (Nat.mul_pos hg (Nat.two_pow_pos ρ)) hQ
  have h11 : rg ((pass4 b hE).exec inp u) 11 = g * 2 ^ k := (rg_exec (pass4_as (by decide))).trans A.h
  exact ⟨r1, (set_ok (inp := inp) (he _ h11)).1, A.out.trans r2, fun l hl => (A.lev l hl).four hM (by omega) (r3 l hl)⟩

theorem eight_ok {inp : Nat → ByteArray} {s u : St} {g ρ k : Nat} {hE e : Q} (S : Ar O (g * 2 ^ ρ) Z) (hg : 0 < g) (hρ : ρ ≤ 33)
    (Cu : Cx b O Z u) (h14 : rg u 14 = g * 2 ^ ρ) (A : At b O (g * 2 ^ ρ) g (2 ^ ρ) k s u) (D : Dist hE (g * 2 ^ k))
    (he : ∀ v : St, rg v 11 = g * 2 ^ k → EvN v.vars e (g * 2 ^ (k + 3))) (h : k + 3 ≤ ρ) :
    let r := (Stmt.seq (pass8 b hE) (.set .i64 11 e)).exec inp u
    r.ok = true ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) (k + 3) s r := by
  have hM : 2 ^ ρ = 2 ^ (ρ - k - 3) * (8 * 2 ^ k) := split_pow (m := ρ) (r := 3) h
  have hQ : g * 2 ^ ρ = 2 ^ (ρ - k - 3) * (8 * (g * 2 ^ k)) := by
    rw [hM]; ac_rfl
  obtain ⟨r1, r2, r3⟩ := pass8_ok (inp := inp) S Cu h14 A.h D (Nat.mul_pos hg (Nat.two_pow_pos k))
    (Nat.mul_pos hg (Nat.two_pow_pos ρ)) hQ
  have h11 : rg ((pass8 b hE).exec inp u) 11 = g * 2 ^ k := (rg_exec (pass8_as (by decide))).trans A.h
  exact ⟨r1, (set_ok (inp := inp) (he _ h11)).1, A.out.trans r2, fun l hl => (A.lev l hl).eight hM (by omega) hg (r3 l hl)⟩

theorem groups_ok {inp : Nat → ByteArray} {s : St} {g ρ : Nat} (S : Ar O (g * 2 ^ ρ) Z) (C : Cx b O Z s) (hg : 0 < g)
    (hρ : ρ ≤ 33) (h14 : rg s 14 = g * 2 ^ ρ) :
    let r := (block (groups b g)).exec inp s
    r.ok = true ∧ Out b O (g * 2 ^ ρ) s r ∧ ∀ l, l < 16 → LevC (ln b O s l) g (2 ^ ρ) ρ (ln b O r l) := by
  have hz := S.z
  have hz' := S.h
  have cmp : ∀ {k}, g * 2 ^ k ≤ g * 2 ^ ρ ↔ k ≤ ρ := fun {k} =>
    (Nat.mul_le_mul_left_iff hg).trans (Nat.pow_le_pow_iff_right (by omega))
  have p8 : ∀ k, g * 2 ^ (k + 3) = g * 2 ^ k * 8 := fun k => by rw [Nat.pow_add, Nat.mul_assoc]
  have gp : g ≤ g * 2 ^ ρ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ρ)
  let s1 := (Stmt.set .i64 11 (c g)).exec inp s
  obtain ⟨u1, u2⟩ := set_ok (inp := inp) (s := s) (i := 11) (e := c g) (.lit g (by omega))
  have C1 : Cx b O Z s1 := C.exec (d := .set .i64 11 (c g)) C.ok (by simp [Stmt.assigned])
  have g1 : rg s1 14 = g * 2 ^ ρ := (u2 14 (by decide)).trans h14
  have H1 : At b O (g * 2 ^ ρ) g (2 ^ ρ) 0 s s1 := by
    refine ⟨by rw [Nat.pow_zero, Nat.mul_one]; exact u1, Out.rfl, fun l _ v _ q i _ hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [Nat.pow_zero, Nat.mul_one]
    exact (T_zero (fun j => ln b O s l (g * j + v)) q).symm
  let c2 := Stmt.ite (.cmp .ule (c (g * 8)) (q 14)) (.seq (pass8 b (c g)) (.set .i64 11 (c (g * 8)))) .skip
  let s2 := c2.exec inp s1
  have H2 : s2.ok = true ∧ ∃ k, k ≤ ρ ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s s2 := by
    have e : s2 = _ := exec_ite (inp := inp) (s := s1) (c := .cmp .ule (c (g * 8)) (q 14))
      (a := .seq (pass8 b (c g)) (.set .i64 11 (c (g * 8)))) (b := .skip) (p := 0 + 3 ≤ ρ)
      (((EvN.lit (g * 8) (by omega)).ule (b := q 14) g1).trans (decide_eq_decide.mpr (by
        rw [← cmp, p8, Nat.pow_zero, Nat.mul_one])))
    rw [e]
    by_cases h : 0 + 3 ≤ ρ
    · rw [ite_eq_left h]
      have := eight_ok (inp := inp) (hE := c g) (e := c (g * 8)) S hg hρ C1 g1 H1
        (fun u _ => (EvN.lit g (by omega)).to (by rw [Nat.pow_zero, Nat.mul_one]))
        (fun u _ => (EvN.lit (g * 8) (by omega)).to (by rw [p8, Nat.pow_zero, Nat.mul_one])) h
      exact ⟨this.1, _, h, this.2⟩
    · rw [ite_eq_right h]; exact ⟨C1.ok, 0, by omega, H1⟩
  have C2 : Cx b O Z s2 := C1.exec (d := c2) H2.1
    (show _ ∉ (Stmt.ite (.cmp .ule (c 0) (q 14)) (.seq (pass8 0 (c 0)) (.set .i64 11 (c 0))) .skip).assigned by decide)
  have g2 : rg s2 14 = g * 2 ^ ρ := (rg_exec (c := c2)
    (show _ ∉ (Stmt.ite (.cmp .ule (c 0) (q 14)) (.seq (pass8 0 (c 0)) (.set .i64 11 (c 0))) .skip).assigned by decide)).trans g1
  let c3 := Stmt.for_ 10 (c 0) (c 11) (c 1) (round8 b)
  let s3 := c3.exec inp s2
  have H3 : s3.ok = true ∧ ∃ k, k ≤ ρ ∧ ρ < k + 3 ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s s3 := by
    obtain ⟨_, k0, hk0, H2⟩ := H2
    have key := for_rule (inp := inp) (x := 10) (lo := c 0) (hi := c 11) (step := c 1)
      (body := round8 b) (s := s2)
      (fun n t => ∃ k, k ≤ ρ ∧ (ρ < k + 3 ∨ 3 * n ≤ k) ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s t)
      (.lit 0 (by omega)) (.lit 11 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) C2.ok
      (fun n t a ⟨k, h1, h2, h3⟩ =>
        ⟨k, h1, h2, (congrArg _ (setVar_ne t a (by simp))).trans h3.h, h3.out, h3.lev⟩)
      ⟨k0, hk0, Or.inr (by omega), H2⟩ ?_
    · rw [trip_one] at key
      obtain ⟨k1, k, h1, h2, h3⟩ := key
      exact ⟨k1, k, h1, by omega, h3⟩
    · intro n u _ ⟨k, h1, h2, h3⟩ hu A _
      have Cu : Cx b O Z u := C2.around A hu (by decide) (show _ ∉ (round8 0).assigned by decide)
      have g' : rg u 14 = g * 2 ^ ρ := (rg_around A (by decide) (show _ ∉ (round8 0).assigned by decide)).trans g2
      have hk := cmp.2 h1
      have m8 : ∀ v : St, rg v 11 = g * 2 ^ k → EvN v.vars (q 11 * c 8) (g * 2 ^ (k + 3)) := fun v h =>
        ((EvN.var h).mul (.lit 8 (by omega)) (by omega)).to (p8 k).symm
      rw [round8, show ∀ a d, (Stmt.ite (.cmp .ule (q 11 * c 8) (q 14)) a d).exec inp u = _ from fun a d =>
        exec_ite (p := k + 3 ≤ ρ) (((m8 u h3.h).ule (b := q 14) g').trans (decide_eq_decide.mpr cmp))]
      by_cases h : k + 3 ≤ ρ
      · rw [ite_eq_left h]
        have := eight_ok (inp := inp) (hE := q 11) S hg hρ Cu g' h3 (fun _ h => h) m8 h
        exact ⟨this.1, k + 3, h, by omega, this.2⟩
      · rw [ite_eq_right h]; exact ⟨hu, k, h1, by omega, h3⟩
  have C3 : Cx b O Z s3 := C2.exec (d := c3) H3.1
    (show _ ∉ (Stmt.for_ 10 (c 0) (c 11) (c 1) (round8 0)).assigned by decide)
  have g3 : rg s3 14 = g * 2 ^ ρ :=
    (rg_exec (c := c3) (show _ ∉ (Stmt.for_ 10 (c 0) (c 11) (c 1) (round8 0)).assigned by decide)).trans g2
  -- one radix-4 pass may be left
  have p4 : ∀ k, g * 2 ^ (k + 2) = g * 2 ^ k * 4 := fun k => by rw [Nat.pow_add, Nat.mul_assoc]
  let s4 := (round4 b).exec inp s3
  have H4 : s4.ok = true ∧ ∃ k, k ≤ ρ ∧ ρ < k + 2 ∧ At b O (g * 2 ^ ρ) g (2 ^ ρ) k s s4 := by
    obtain ⟨hu, k, h1, h2, h3⟩ := H3
    have hk := cmp.2 h1
    have m4 : ∀ v : St, rg v 11 = g * 2 ^ k → EvN v.vars (q 11 * c 4) (g * 2 ^ (k + 2)) := fun v h =>
      ((EvN.var h).mul (.lit 4 (by omega)) (by omega)).to (p4 k).symm
    have e : s4 = _ := exec_ite (inp := inp) (s := s3) (c := .cmp .ule (q 11 * c 4) (q 14))
      (a := .seq (pass4 b (q 11)) (.set .i64 11 (q 11 * c 4))) (b := .skip) (p := k + 2 ≤ ρ)
      (((m4 s3 h3.h).ule (b := q 14) g3).trans (decide_eq_decide.mpr cmp))
    rw [e]
    by_cases h : k + 2 ≤ ρ
    · rw [ite_eq_left h]
      have := four_ok (inp := inp) (hE := q 11) S hg hρ C3 g3 h3 (fun _ h => h) m4 h
      exact ⟨this.1, k + 2, h, by omega, this.2⟩
    · rw [ite_eq_right h]; exact ⟨hu, k, h1, by omega, h3⟩
  have C4 : Cx b O Z s4 := C3.exec (d := round4 b) H4.1 (show _ ∉ (round4 0).assigned by decide)
  have g4 : rg s4 14 = g * 2 ^ ρ := (rg_exec (c := round4 b) (show _ ∉ (round4 0).assigned by decide)).trans g3
  show ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip).exec inp s4).ok = true ∧
    Out b O (g * 2 ^ ρ) s ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip).exec inp s4) ∧ ∀ l, l < 16 →
      LevC (ln b O s l) g (2 ^ ρ) ρ (ln b O ((Stmt.ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip).exec inp s4) l)
  obtain ⟨h3ok, k, h1, h2, h3⟩ := H4
  rw [show ∀ a d, (Stmt.ite (.cmp .ult (q 11) (q 14)) a d).exec inp s4 = _ from fun a d =>
    exec_ite (p := k + 1 ≤ ρ) ((EvN.ult (a := q 11) (b := q 14) h3.h g4).trans
    (decide_eq_decide.mpr ((Nat.mul_lt_mul_left hg).trans (Nat.pow_lt_pow_iff_right (by omega)))))]
  by_cases h : k + 1 ≤ ρ
  · rw [ite_eq_left h]
    have hM : 2 ^ ρ = 2 ^ (ρ - k - 1) * (2 * 2 ^ k) := split_pow (m := ρ) (r := 1) h
    have hQ : g * 2 ^ ρ = 2 ^ (ρ - k - 1) * (2 * (g * 2 ^ k)) := by rw [hM]; ac_rfl
    obtain ⟨r1, r2, r3⟩ := pass2_ok (inp := inp) S C4 g4 h3.h (hE := q 11) (fun _ h => h)
      (Nat.mul_pos hg (Nat.two_pow_pos k)) (Nat.mul_pos hg (Nat.two_pow_pos ρ)) hQ
    obtain rfl : ρ = k + 1 := by omega
    exact ⟨r1, h3.out.trans r2, fun l hl => (h3.lev l hl).two hM (by omega) (r3 l hl)⟩
  · rw [ite_eq_right h]
    obtain rfl : k = ρ := by omega
    exact ⟨h3ok, h3.out, h3.lev⟩

end
end LeanNative.Loop.WalshO
