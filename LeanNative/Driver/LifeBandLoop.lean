import LeanNative.Driver.LifeGrid

/-! Loops of the band kernel. Here a loop over variable `j` keeps all variables below `j`. -/

namespace LeanNative.Life
open Loop KRules

def Low (j : Nat) (s t : St) := ∀ i, i < j → reg t i = reg s i
variable {s t u : St} {j : Nat}
theorem Low.refl (j : Nat) (s : St) : Low j s s := fun _ _ => rfl
theorem Low.trans (h : Low j s t) (k : Low j t u) : Low j s u := fun i hi => (k i hi).trans (h i hi)
theorem Low.set (h : Low j s t) (v : W) : Low j s (setR t j v) := by
  intro i hi; rw [reg_write,ite_eq_right (by omega),h i hi]
theorem Low.le {i : Nat} (h : Low j s t) (l : i ≤ j) : Low i s t := fun k hk => h k (by omega)
theorem Stable.low (h : Stable s t) (l : j ≤ 8) : Low j s t := fun i hi => h i (by omega)
theorem Low.val {i x : Nat} (h : Low j s t) (a : Val s i x) (hi : i < j) : Val t i x :=
  (congrArg BitVec.toNat (h i hi)).trans a

/-- `a` is the number `p` as long as the variables below `j` stay. -/
def Fine (j : Nat) (s : St) (a : Q) (p : Nat) := ∀ t, Low j s t → EvN t.vars a p
theorem Fine.next {a : Q} {p : Nat} (h : Fine j s a p) (l : Low j s t) : Fine j t a p := fun u k => h u (l.trans k)
theorem Fine.le {a : Q} {p i : Nat} (h : Fine j s a p) (l : j ≤ i) : Fine i s a p := fun u k => h u (k.le l)
theorem Fine.ev {a : Q} {p : Nat} (h : Fine j s a p) (l : j ≤ 8) : Eval s a p := fun u k => h u (Stable.low k l)
theorem Fine.now {a : Q} {p : Nat} (h : Fine j s a p) : EvN s.vars a p := h s (.refl _ _)
theorem Val.fine {i x : Nat} (h : Val s i x) (l : i < j) : Fine j s (q i) x := fun _ k => k.val h l
theorem Fine.add {a b : Q} {p n : Nat} (ha : Fine j s a p) (hb : Fine j s b n) (h : p+n < 2^64) :
    Fine j s (a+b) (p+n) := fun _ e => (ha _ e).add (hb _ e) h
theorem Fine.mul {a b : Q} {p n : Nat} (ha : Fine j s a p) (hb : Fine j s b n) (h : p*n < 2^64) :
    Fine j s (a*b) (p*n) := fun _ e => mulN (ha _ e) (hb _ e) h
theorem Fine.sub {a b : Q} {p n : Nat} (ha : Fine j s a p) (hb : Fine j s b n) (h : n ≤ p) :
    Fine j s (a-b) (p-n) := by
  intro u e; have x := ha u e; have y := hb u e
  change (a.eval u.vars - b.eval u.vars).toNat = _
  unfold EvN at x y; rw [BitVec.toNat_sub_of_le (by change (b.eval u.vars).toNat ≤ (a.eval u.vars).toNat; rw [x,y];exact h),x,y]
theorem Fine.lit (n : Nat) (h : n < 2^64) : Fine j s (KRules.lit n) n := fun _ _ => EvN.lit n h
theorem Fine.num (n : Nat) (h : n < 2^64) : Fine j s (OfNat.ofNat n : Q) n := fun _ _ => EvN.lit n h
theorem Fine.to {a : Q} {p n : Nat} (h : Fine j s a p) (e : p = n) : Fine j s a n := e ▸ h
theorem Fine.words {w : Nat} (size : Fine j s (q 0) (64*w)) : Fine j s wQ w := by
  intro u e; exact ((size u e).lshr (k := 6) (by decide)).to (by omega)
theorem Fine.pick {a b c d : Q} {p n x y : Nat} (ha : Fine j s a p) (hb : Fine j s b n) (hc : Fine j s c x)
    (hd : Fine j s d y) : Fine j s (.sel (.cmp .ult a b) c d) (if p < n then x else y) := by
  intro u e; have x' := ha u e; have y' := hb u e
  unfold EvN at x' y' ⊢
  have t : truth ((Exp.cmp .ult a b).eval u.vars) = decide (p < n) := by
    change truth (BitVec.ofBool ((a.eval u.vars).ult (b.eval u.vars))) = _
    have r : ∀ c, truth (BitVec.ofBool c) = c := by intro c; cases c <;> rfl
    rw [r,BitVec.ult,x',y']
  rw [Exp.eval,t]
  by_cases h : p < n
  · simp only [h,decide_true,↓reduceIte]; exact hc u e
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]; exact hd u e

/-- The words from `p` on are now `f`, the rest of buffer `b` is as before. -/
structure Put (s t : St) (j b p n : Nat) (f : Nat → W) : Prop where
  ok : t.ok = true
  low : Low j s t
  span : Span s t b p n f
theorem Put.congr {b p n : Nat} {f g : Nat → W} (h : Put s t j b p n f) (e : ∀ i, i < n → f i = g i) :
    Put s t j b p n g := ⟨h.ok,h.low,h.span.congr e⟩

theorem put_loop {inp : Nat → ByteArray} {lo hi st : Q} {body : Stmt} {a z d : Nat}
    (b p m : Nat) (f : Nat → W) (hl : EvN s.vars lo a) (hh : EvN s.vars hi z) (hd : EvN s.vars st d)
    (hp : 0 < d) (hw : z+d ≤ 2^64) (ok : s.ok = true)
    (step : ∀ k t, a+k*d < z → Put s t j b p (k*m) f → Around body j s t →
      Val t j (a+k*d) → Put t (body.exec inp t) j b (p+k*m) m (fun i => f (k*m+i))) :
    Put s ((Stmt.for_ j lo hi st body).exec inp s) j b p (trip a z d*m) f := by
  let P := fun k t => Put s t j b p (k*m) f
  refine (for_rule (inp := inp) (x := j) (body := body) P hl hh hd hp hw ok ?_ ?_ ?_).2
  · intro k t v h; exact ⟨h.ok,h.low.set v,h.span.copy rfl⟩
  · unfold P; rw [Nat.zero_mul]; exact ⟨ok,.refl _ _,.empty ..⟩
  · intro k t hk h _ ar v
    have r := step k t hk h ar v
    refine ⟨r.ok,r.ok,h.low.trans r.low,?_⟩
    rw [Nat.succ_mul]; exact h.span.append r.span (fun _ _ => rfl)

theorem trip_to (a z : Nat) : trip a z 1 = z-a := by unfold trip; split <;> omega

/-- Rows of `n` words, one per round. -/
theorem put_rows {inp : Nat → ByteArray} {lo hi : Q} {body : Stmt} {a z : Nat}
    (b p n : Nat) (f : Grid) (hl : EvN s.vars lo a) (hh : EvN s.vars hi z) (hw : z < 2^63) (ok : s.ok = true)
    (step : ∀ y t, a ≤ y → y < z → Put s t j b (p+a*n) ((y-a)*n) (flat n (fun k => f (a+k))) → Around body j s t →
      Val t j y → Put t (body.exec inp t) j b (p+y*n) n (f y)) :
    Put s ((Stmt.for_ j lo hi 1 body).exec inp s) j b (p+a*n) ((z-a)*n) (flat n (fun k => f (a+k))) := by
  rw [← trip_to]
  refine put_loop _ _ _ _ hl hh (by rfl) (by decide) (by omega) ok ?_
  intro k t hk h ar v
  rw [Nat.mul_one] at hk v
  have r := step (a+k) t (by omega) hk (by rw [Nat.add_sub_cancel_left]; exact h) ar v
  rw [Nat.add_mul,← Nat.add_assoc] at r
  exact r.congr (fun i hi => (flat_at hi (fun k => f (a+k)) k).symm)

#print axioms put_rows
end LeanNative.Life
