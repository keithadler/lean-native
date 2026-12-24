import LeanNative.Driver.LifeGather

namespace LeanNative.Life
open Loop KRules

def extract (s : St) := s.setVar (.i64,21) (((mixE 1).eval s.vars).toArray.getD 0 0)

theorem extract_eval (s : St) (g : ByteArray) (p : Nat) :
    (q 21).eval (extract (prep s g p)).vars = encoded g p := by
  refine Eq.trans (setVar_same ..) ?_
  simpa [Array.getD] using prep_eval s g p

theorem prep_stable (s : St) (g : ByteArray) (p : Nat) : Stable s (extract (prep s g p)) := by
  have last (t : St) : Stable t (extract t) := by
    intro i hi; exact setVar_ne _ _ (by simp;omega)
  unfold prep mix
  apply Stable.trans _ (last _)
  apply Stable.trans _ (stable_set _ _ _)
  apply Stable.trans _ (stable_set _ _ _)
  apply Stable.trans _ (stable_set _ _ _)
  exact stable_set _ _ _

set_option maxRecDepth 4096 in
theorem pack_exec (s : St) (inp : Nat → ByteArray) (index pos : Q) (p k : Nat)
    (ha : EvN s.vars (64*index) ((8*p)*8))
    (hb : ∀ t, Stable s t → EvN t.vars (8*pos) (k*8))
    (hs : 8*p+8 ≤ (inp 1).size/8) (ho : k < (s.bufs.get 1).size/8) :
    let t := (pack index pos).exec inp s
    t.ok = s.ok ∧ Stable s t ∧ t.bufs = (s.put .i64 1 k (encoded (inp 1) p)).bufs := by
  let post := fun u : St => u.ok = s.ok ∧ Stable s u ∧ u.bufs = (s.put .i64 1 k (encoded (inp 1) p)).bufs
  let body := fun a : St => extract (mix (mix (setV a 81 (gatherE.eval a.vars)) 4) 2)
  change post ((Stmt.store .i64 1 (8*pos) (q 21)).exec inp
    (body ((Stmt.vload 8 .i64 80 (.inp 1) (64*index)).exec inp s)))
  rw [vload_exec (src := .inp 1) (inp := inp) ha hs]
  let t := extract (prep s (inp 1) p)
  change post ((Stmt.store .i64 1 (8*pos) (q 21)).exec inp t)
  have st : Stable s t := prep_stable s (inp 1) p
  rw [exec_store (i := k) (hb t st) (by change k*8+8 ≤ (s.bufs.get 1).size;omega)]
  have eq : (q 21).eval t.vars = encoded (inp 1) p := extract_eval ..
  rw [eq]; exact ⟨rfl,st,rfl⟩

#print axioms pack_exec
end LeanNative.Life
