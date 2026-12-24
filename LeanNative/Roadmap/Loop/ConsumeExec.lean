import LeanNative.Roadmap.Loop.Consume
import LeanNative.Roadmap.Loop.Own
import LeanNative.Roadmap.Loop.Reason

/-!
# Reading an input from the buffer that is written

`early_exec`: if every read of input `j` happens before the first change of buffer `b`, and buffer `b` holds input
`j` at the start, then reading buffer `b` in place of input `j` changes nothing.
-/

namespace LeanNative.Loop

/-- The other inputs are the same. -/
def Others (j : Nat) (inp inp' : Nat → ByteArray) : Prop := ∀ i, i ≠ j → inp' i = inp i

theorem loop_same {f g : Nat → St → St} {R : St → Prop} (h : ∀ i s, R s → f i s = g i s ∧ R (g i s))
    (d n i : Nat) (s : St) (hs : R s) : loop f d n i s = loop g d n i s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨e, r⟩ := h i s hs
    simp only [loop, e]
    exact ih _ _ r

theorem while_same {c : St → Bool} {f g : St → St} {R : St → Prop} (h : ∀ s, R s → f s = g s ∧ R (g s))
    (n : Nat) (s : St) (hs : R s) : whileLoop c f n s = whileLoop c g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨e, r⟩ := h s hs
    simp only [whileLoop, e, ih _ r]

theorem keeps_writes {b : Nat} (c : Stmt) (h : c.keeps b = true) : b ∉ c.writes := by
  induction c with
  | skip | set | load | vset | vload | lane | prefetch => simp [Stmt.writes]
  | store | vstore =>
    simp only [Stmt.keeps, bne_iff_ne] at h
    simp only [Stmt.writes, List.mem_singleton]; exact Ne.symm h
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Stmt.keeps, Bool.and_eq_true] at h
    simp only [Stmt.writes, List.mem_append, not_or]; exact ⟨iha h.1, ihb h.2⟩
  | for_ _ _ _ _ _ ih | while_ _ _ _ ih => exact ih h
  | alloc a _ _ ih =>
    simp only [Stmt.keeps, Bool.and_eq_true] at h
    exact fun hm => ih h.2 (List.mem_filter.mp hm).1

theorem get_from {j b : Nat} {inp inp' : Nat → ByteArray} (ho : Others j inp inp') {s : St}
    (hs : s.bufs.get b = inp j) (src : Src) : (src.fromBuf j b).get inp' s = src.get inp s := by
  cases src with
  | priv => rfl
  | inp i =>
    simp only [Src.fromBuf]
    split
    · next e => subst e; exact hs
    · next e => exact ho i e

/-- While buffer `b` keeps input `j`, the two can be read for each other. -/
theorem keeps_exec {j b : Nat} {inp inp' : Nat → ByteArray} (ho : Others j inp inp') (c : Stmt)
    (h : c.keeps b = true) (s : St) (hs : s.bufs.get b = inp j) :
    (c.fromBuf j b).exec inp' s = c.exec inp s := by
  induction c generalizing s with
  | skip | set | vset | lane | store | vstore => rfl
  | load | vload | prefetch => simp only [Stmt.fromBuf, Stmt.exec, get_from ho hs]
  | seq c d iha ihb =>
    simp only [Stmt.keeps, Bool.and_eq_true] at h
    simp only [Stmt.fromBuf, Stmt.exec, iha h.1 s hs]
    exact ihb h.2 _ ((exec_bufs inp c (keeps_writes c h.1) s).trans hs)
  | ite e c d iha ihb =>
    simp only [Stmt.keeps, Bool.and_eq_true] at h
    simp only [Stmt.fromBuf, Stmt.exec, iha h.1 s hs, ihb h.2 s hs]
  | for_ x lo hi step body ih =>
    simp only [Stmt.fromBuf, Stmt.exec]
    exact congrArg (fun t : St => t.setVar (.i64, x) (s.vars.get (.i64, x)))
      (loop_same (f := fun i t => (body.fromBuf j b).exec inp' (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
        (g := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) (R := fun t => t.bufs.get b = inp j) (fun i t ht =>
        ⟨ih h _ ht, (exec_bufs inp body (keeps_writes body h) _).trans ht⟩) _ _ _ _ hs)
  | alloc a size body ih =>
    simp only [Stmt.keeps, Bool.and_eq_true, bne_iff_ne] at h
    simp only [Stmt.fromBuf, Stmt.exec]
    rw [ih h.2 _ ((Bufs.get_put_ne _ _ (Ne.symm h.1)).trans hs)]
  | while_ fuel e body ih =>
    simp only [Stmt.fromBuf, Stmt.exec]
    exact while_same (R := fun t => t.bufs.get b = inp j) (fun t ht =>
      ⟨ih h _ ht, (exec_bufs inp body (keeps_writes body h) _).trans ht⟩) _ _ hs

/-- A statement that does not read input `j`. -/
theorem free_exec {j b : Nat} {inp inp' : Nat → ByteArray} (ho : Others j inp inp') (c : Stmt)
    (h : c.free j = true) (s : St) : (c.fromBuf j b).exec inp' s = c.exec inp s := by
  have src_ok : ∀ (src : Src) (s : St), (match src with | .inp i => i != j | .priv _ => true) = true →
      (src.fromBuf j b).get inp' s = src.get inp s := by
    intro src s h
    cases src with
    | priv => rfl
    | inp i =>
      have h : i ≠ j := by simpa using h
      simp only [Src.fromBuf, h, ite_false]; exact ho i h
  induction c generalizing s with
  | skip | set | vset | lane | store | vstore => rfl
  | load | vload | prefetch => simp only [Stmt.fromBuf, Stmt.exec, src_ok _ s h]
  | seq c d iha ihb =>
    simp only [Stmt.free, Bool.and_eq_true] at h
    simp only [Stmt.fromBuf, Stmt.exec, iha h.1, ihb h.2]
  | ite e c d iha ihb =>
    simp only [Stmt.free, Bool.and_eq_true] at h
    simp only [Stmt.fromBuf, Stmt.exec, iha h.1, ihb h.2]
  | for_ x lo hi step body ih =>
    simp only [Stmt.fromBuf, Stmt.exec]
    exact congrArg (fun t : St => t.setVar (.i64, x) (s.vars.get (.i64, x)))
      (loop_same (f := fun i t => (body.fromBuf j b).exec inp' (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
        (g := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) (R := fun _ => True) (fun i t _ => ⟨ih h _, trivial⟩) _ _ _ _ trivial)
  | alloc a size body ih =>
    simp only [Stmt.fromBuf, Stmt.exec, ih h]
  | while_ fuel e body ih =>
    simp only [Stmt.fromBuf, Stmt.exec]
    exact while_same (R := fun _ => True) (fun t _ => ⟨ih h _, trivial⟩) _ _ trivial

/-- **Early reads.** -/
theorem early_exec {j b : Nat} {inp inp' : Nat → ByteArray} (ho : Others j inp inp') (c : Stmt)
    (h : c.early j b = true) (s : St) (hs : s.bufs.get b = inp j) :
    (c.fromBuf j b).exec inp' s = c.exec inp s := by
  have base : ∀ c : Stmt, (c.keeps b || c.free j) = true → (c.fromBuf j b).exec inp' s = c.exec inp s := fun c h =>
    (Bool.or_eq_true _ _ ▸ h).elim (fun h => keeps_exec ho c h s hs) (fun h => free_exec ho c h s)
  induction c generalizing s with
  | seq c d iha ihb =>
    simp only [Stmt.early, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Stmt.fromBuf, Stmt.exec]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [keeps_exec ho c h1 s hs]
      have hs' := (exec_bufs inp c (keeps_writes c h1) s).trans hs
      exact ihb h2 _ hs' fun c h =>
        (Bool.or_eq_true _ _ ▸ h).elim (fun h => keeps_exec ho c h _ hs') (fun h => free_exec ho c h _)
    · rw [iha h1 s hs base]; exact free_exec ho d h2 _
  | ite e c d iha ihb =>
    simp only [Stmt.early, Bool.and_eq_true] at h
    simp only [Stmt.fromBuf, Stmt.exec, iha h.1 s hs base, ihb h.2 s hs base]
  | alloc a size body ih =>
    simp only [Stmt.early, Bool.and_eq_true, bne_iff_ne] at h
    simp only [Stmt.fromBuf, Stmt.exec]
    have hs' : (s.push a (size.eval s.vars).toNat).bufs.get b = inp j :=
      (Bufs.get_put_ne _ _ (Ne.symm h.1)).trans hs
    rw [ih h.2 _ hs' fun c h =>
      (Bool.or_eq_true _ _ ▸ h).elim (fun h => keeps_exec ho c h _ hs') (fun h => free_exec ho c h _)]
  | _ => exact base _ h

end LeanNative.Loop
