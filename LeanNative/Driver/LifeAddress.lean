import LeanNative.Driver.LifeSpan

namespace LeanNative.Life
open Loop KRules

variable {s t : St} {a b : Q} {p n : Nat}
def Eval (s : St) (a : Q) (p : Nat) := ∀ t, Stable s t → EvN t.vars a p
theorem Eval.now (e : Eval s a p) : EvN s.vars a p := e s (fun _ _ => rfl)
theorem Eval.next (e : Eval s a p) (h : Stable s t) : Eval t a p := fun u k => e u (Stable.trans h k)
theorem Val.ev {j : Nat} (h : Val s j p) (hj : j < 8) : Eval s (q j) p := fun _ e => h.stable e hj
theorem Eval.add (ha : Eval s a p) (hb : Eval s b n) (h : p+n < 2^64) : Eval s (a+b) (p+n) :=
  fun _ e => (ha _ e).add (hb _ e) h
theorem Eval.mul (ha : Eval s a p) (hb : Eval s b n) (h : p*n < 2^64) : Eval s (a*b) (p*n) :=
  fun _ e => mulN (ha _ e) (hb _ e) h
theorem Eval.sub (ha : Eval s a p) (hb : Eval s b n) (h : n ≤ p) : Eval s (a-b) (p-n) := by
  intro u e; have x := ha u e; have y := hb u e
  change (a.eval u.vars - b.eval u.vars).toNat = _
  unfold EvN at x y; rw [BitVec.toNat_sub_of_le (by change (b.eval u.vars).toNat ≤ (a.eval u.vars).toNat; rw [x,y];exact h),x,y]
theorem Eval.lit (n : Nat) (h : n < 2^64) : Eval s (KRules.lit n) n := fun _ _ => EvN.lit n h
theorem Eval.zero : Eval s 0 0 := fun _ _ => rfl
theorem Eval.one : Eval s 1 1 := fun _ _ => rfl
theorem Eval.addr (ha : Eval s a (p*8)) (hb : Eval s b n) (h : p+n < 2^61) : Addr s (a+8*b) (p+n) := by
  intro u e
  exact ((ha u e).add (mulN (EvN.lit 8 (by decide)) (hb u e) (by omega)) (by omega)).to (by omega)

theorem rowOK {v o : Bool} (ha : Eval s a (p*8)) (hb : Eval s b n) (hn : 0 < n)
    (h : p+n+width v+(if o then 0 else 1) ≤ (s.bufs.get 1).size/8)
    (lim : (s.bufs.get 1).size < 2^64) : RowOK s v o a b (p+n) := by
  have hw : 0 < width v := by unfold width; split <;> decide
  refine ⟨⟨ha.addr hb (by omega),by omega⟩,?_,?_⟩
  · intro _; rw [show p+n-1 = p+(n-1) by omega]
    exact ⟨ha.addr (hb.sub .one hn) (by omega),by omega⟩
  · intro e; subst o; simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [Nat.add_assoc]; exact ⟨ha.addr (hb.add .one (by omega)) (by omega),by omega⟩

theorem cmpEq {env : Env} (ha : EvN env a p) (hb : EvN env b n) :
    truth ((Exp.cmp .eq a b).eval env) = decide (p=n) := by
  change truth (BitVec.ofBool (a.eval env == b.eval env)) = _
  have r : ∀ c, truth (BitVec.ofBool c) = c := by intro c; cases c <;> rfl
  rw [r]; unfold EvN at ha hb; rw [← ha,← hb]; apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_inj]

theorem dimensions {w : Nat} (size : Val s 0 (64*w)) : Eval s wQ w := by
  intro u e; exact ((size.ev (by decide) u e).lshr (k := 6) (by decide)).to (by omega)
theorem y_wrap {w y : Nat} (size : Val s 0 (64*w)) (row : Val s 5 y) (hy : y < 64*w) (lim : 64*w < 2^31) :
    Eval s (Exp.sel (.cmp .eq (q 5) 0) (q 0-1) (q 5-1)) (prev (64*w) y) ∧
    Eval s (Exp.sel (.cmp .eq (q 5+1) (q 0)) 0 (q 5+1)) (succ (64*w) y) := by
  have a := size.ev (by decide); have b := row.ev (by decide)
  have c := b.add .one (by omega)
  constructor
  · intro u e; unfold EvN; rw [Exp.eval,cmpEq (b u e) (Eval.zero u e)]
    by_cases h : y=0
    · simp only [h,decide_true,↓reduceIte,prev]; exact a.sub .one (by omega) u e
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,prev]; exact b.sub .one (by omega) u e
  · intro u e; unfold EvN; rw [Exp.eval,cmpEq (c u e) (a u e)]
    by_cases h : y+1=64*w
    · simp only [h,decide_true,↓reduceIte,succ]; rfl
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,succ]; exact c u e

#print axioms rowOK
#print axioms y_wrap
end LeanNative.Life
