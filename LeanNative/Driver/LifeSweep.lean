import LeanNative.Driver.LifeHalo

namespace LeanNative.Life
open Loop KRules

def Fixed (j : Nat) (s t : St) := ∀ i, i < 4 ∧ i < j ∨ i=5 ∧ j=4 → reg t i = reg s i
variable {s t u : St} {j : Nat}
theorem Fixed.refl (j : Nat) (s : St) : Fixed j s s := fun _ _ => rfl
theorem Fixed.thenF (h : Fixed j s t) (k : Fixed j t u) : Fixed j s u := fun i hi => (k i hi).trans (h i hi)
theorem Fixed.set (h : Fixed j s t) (v : W) : Fixed j s (setR t j v) := by
  intro i hi; rw [reg_write,ite_eq_right (by omega),h i hi]
theorem Stable.fixed (h : Stable s t) : Fixed j s t := fun i hi => h i (by omega)
theorem Fixed.val {i x : Nat} (h : Fixed j s t) (a : Val s i x) (hi : i < 4 ∧ i < j ∨ i=5 ∧ j=4) : Val t i x :=
  (congrArg BitVec.toNat (h i hi)).trans a
theorem Fixed.outer (h : Fixed 4 s t) : Fixed 5 s t := fun i hi => h i (by omega)

structure Wrote (s t : St) (j b p n : Nat) (f : Nat → W) : Prop where
  ok : t.ok = true
  fixed : Fixed j s t
  span : Span s t b p n f

set_option maxHeartbeats 1000000 in
theorem sweep {inp : Nat → ByteArray} {lo hi st : Q} {body : Stmt} {a z d : Nat}
    (b p m : Nat) (f : Nat → W) (hl : EvN s.vars lo a) (hh : EvN s.vars hi z) (hd : EvN s.vars st d)
    (hp : 0 < d) (hw : z+d ≤ 2^64) (ok : s.ok = true)
    (step : ∀ k t, a+k*d < z → Wrote s t j b p (k*m) f → (∀ c, (t.bufs.get c).size = (s.bufs.get c).size) →
      Val t j (a+k*d) → Wrote t (body.exec inp t) j b (p+k*m) m (fun i => f (k*m+i))) :
    Wrote s ((Stmt.for_ j lo hi st body).exec inp s) j b p (trip a z d*m) f := by
  let P := fun k t => Wrote s t j b p (k*m) f
  refine (iterate (inp := inp) (j := j) (body := body) P hl hh hd hp hw ok ?_ ?_ ?_).2
  · intro k t v h; exact ⟨h.ok,h.fixed.set v,h.span.copy rfl⟩
  · unfold P; rw [Nat.zero_mul]; exact ⟨ok,.refl _ _,.empty ..⟩
  · intro k t hk h _ sz v
    have r := step k t hk h sz v
    refine ⟨r.ok,r.ok,h.fixed.thenF r.fixed,?_⟩
    rw [Nat.succ_mul]; exact h.span.append r.span (fun _ _ => rfl)

theorem Wrote.padRow {p r n : Nat} {f : Nat → W} {inp : Nat → ByteArray} {body : Stmt}
    (h : Wrote s (body.exec inp s) 4 1 (p+r+1) n f)
    {base row len : Q} (bp : Eval (body.exec inp s) base (p*8)) (br : Eval (body.exec inp s) row (r+1))
    (bn : Eval (body.exec inp s) len n) (hn : 0 < n)
    (room : p+r+(n+2) ≤ (s.bufs.get 1).size/8) (lim : (s.bufs.get 1).size < 2^64) :
    Wrote s ((haloQ base row len).exec inp (body.exec inp s)) 4 1 (p+r) (n+2) (pad n f) := by
  obtain ⟨ok,st,w⟩ := halo_exec _ inp base row len p r n f bp br bn hn
    (by rw [exec_size];exact room) (by rw [exec_size];exact lim) h.span.inside
  exact ⟨ok.trans h.ok,h.fixed.thenF st.fixed,w.inside,
    fun i hi => (w.outside i hi).trans (h.span.outside i (by omega))⟩

theorem trip_one (n : Nat) : trip 0 n 1 = n := by unfold trip; simp
theorem trip_eight (n : Nat) : trip 0 (n*8) 8 = n := by unfold trip; simp; omega

#print axioms sweep
#print axioms Wrote.padRow
end LeanNative.Life
