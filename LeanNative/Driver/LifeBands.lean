import LeanNative.Driver.LifeBandCorrect

/-! The kernel that is called: the old order for small sides, bands of rows from `bandFrom` on. -/

namespace LeanNative.Life
open Loop KRules

/-- Address space of a call. -/
def scratch (n : Nat) := allocCost (if n < bandFrom then capacity (n/64)*16 else 8*(2*tall128 (n/64)+n*(n/64+2)))

theorem bands_body {w : Nat} {inp : Nat → ByteArray} {s : St} (a : Good w) (b : Binary (64*w) (inp 1))
    (init : s.ok = true ∧ Val s 0 (64*w) ∧ Val s 2 0 ∧ (s.bufs.get 0).size = 64*cells w ∧ s.used = 0) :
    let t := bands.body.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) (inp 1) ∧ t.used = scratch (64*w) := by
  let post := fun r : St => r.ok = true ∧ r.bufs.get 0 = life (64*w) (inp 1) ∧ r.used = scratch (64*w)
  change post ((Stmt.ite (.cmp .ult (q 0) (lit bandFrom)) (grid 8 3 2).body bandBody).exec inp s)
  refine (congrArg post (exec_ite (cmp_ult init.2.1 (.lit bandFrom (by decide))))).mpr ?_
  unfold post scratch; rw [Nat.mul_div_cancel_left _ (by decide)]
  by_cases h : 64*w < bandFrom
  · rw [ite_eq_left h,ite_eq_left h]; exact grid_body a b init
  · rw [ite_eq_right h,ite_eq_right h]
    exact band_body inp ⟨by unfold bandFrom at h;omega,a.lim⟩ b init

theorem bands_run {w : Nat} {g : ByteArray} (a : Good w) (b : Binary (64*w) g) :
    let t := bands.run (args (64*w) g)
    t.ok = true ∧ t.bufs.get 0 = life (64*w) g ∧ t.used = scratch (64*w) :=
  bands_body (inp := inputBuf (args (64*w) g)) a b (initial_ok a b)

theorem bands_correct (n : Nat) (g : ByteArray) (pos : 0 < n) (multiple : 64 ∣ n) (lim : n < 2^31)
    (b : Binary n g) :
    bands.inBounds (args n g) = true ∧ bands.denote (args n g) = .buf (life n g) ∧ bands.used (args n g) = scratch n := by
  obtain ⟨w,rfl⟩ := multiple
  obtain ⟨o,h,c⟩ := bands_run ⟨by omega,lim⟩ b
  exact ⟨o,congrArg Res.buf h,c⟩

#print axioms bands_correct
end LeanNative.Life
