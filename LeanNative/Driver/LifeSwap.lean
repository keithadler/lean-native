import LeanNative.Driver.LifeLarge

namespace LeanNative.Life
open Loop KRules

def swapQ := block [.set .i64 6 (q 2),.set .i64 2 (q 3),.set .i64 3 (q 6)]
def cycleQ (body : Stmt) := Stmt.for_ 7 0 (lit 8) 1 (.seq body swapQ)
variable {s : St} {w n p d : Nat}

theorem swap_exec (inp : Nat → ByteArray) (a : Ready s w n p d) :
    Ready (swapQ.exec inp s) w n d p := by
  let t := setR s 6 (reg s 2)
  let u := setR t 2 (reg t 3)
  change Ready (setR u 3 (reg u 6)) w n d p
  refine ⟨a.ok,((a.size.set _ (by decide : 0 ≠ 6)).set _ (by decide : 0 ≠ 2)).set _ (by decide),?_,?_,a.room,?_⟩
  · change (reg (setR u 3 (reg u 6)) 2).toNat = _; simp [u,t,reg_write]; exact a.dst
  · change (reg (setR u 3 (reg u 6)) 3).toNat = _; simp [u,t,reg_write]; exact a.src
  · rcases a.pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

def Live (w n : Nat) (layout : Grid → Nat → W) (f : Grid) (s : St) :=
  ∃ p d, Ready s w n p d ∧ Has s 1 p n (layout f)
theorem cycles (inp : Nat → ByteArray) (g : ByteArray) (layout : Grid → Nat → W) (body : Stmt) (j : Nat)
    (hj : 4 ≤ j) (h : Live w n layout (packed w g) s)
    (step : ∀ t p d f, Ready t w n p d → Has t 1 p n (layout f) →
      Wrote t (body.exec inp t) j 1 d n (layout (generation w f))) :
    Live w n layout (passes w g 8) ((cycleQ body).exec inp s) := by
  let P := fun k t => Live w n layout (passes w g k) t
  have ok : s.ok = true := by obtain ⟨_,_,a,_⟩ := h; exact a.ok
  refine (iterate (s := s) (inp := inp) (j := 7) (body := .seq body swapQ) P
    (lo := 0) (a := 0) rfl (hi := lit 8) (z := 8) rfl (st := 1) (d := 1) rfl (by decide) (by decide) ok ?_ h ?_).2
  · rintro k t v ⟨p,d,a,b⟩
    exact ⟨p,d,a.move a.ok ((Fixed.refl 7 t).set v) rfl (by decide),b⟩
  · rintro k t _ ⟨p,d,a,b⟩ _ _ _
    have r := step t p d (passes w g k) a b
    have c := swap_exec inp (a.move r.ok r.fixed (exec_size ..) hj)
    have e : passes w g (k+1) = generation w (passes w g k) := by simp only [passes,Nat.fold_succ]
    refine ⟨c.ok,d,p,c,?_⟩; rw [e]; exact r.span.inside

#print axioms cycles
end LeanNative.Life
