import LeanNative.Driver.LifeInit

namespace LeanNative.Life
open Loop KRules

def smallOut := Stmt.for_ 4 0 (q 0) 1 (unpack (q 2) (q 4+1) (q 4))
def outRow := Stmt.for_ 4 0 wQ 1 (unpack (q 2) posQ idxQ)
def largeOut := Stmt.for_ 5 0 (q 0) 1 outRow
variable {s : St} {w k y p n d : Nat} {g : ByteArray}

theorem output_loop {inp : Nat → ByteArray} {j : Nat} {hi : Q} {body : Stmt} {z : Nat}
    (base m : Nat) (f : Nat → W) (hh : EvN s.vars hi z) (hw : z < 2^63) (ok : s.ok = true)
    (quiet : 1 ∉ body.writes)
    (step : ∀ k t, k < z → Wrote s t j 0 base (k*m) f → (∀ c, (t.bufs.get c).size = (s.bufs.get c).size) →
      t.bufs.get 1 = s.bufs.get 1 → Val t j k → Wrote t (body.exec inp t) j 0 (base+k*m) m (fun i => f (k*m+i))) :
    Wrote s ((Stmt.for_ j 0 hi 1 body).exec inp s) j 0 base (z*m) f := by
  let P := fun k t => Wrote s t j 0 base (k*m) f
  have r := for_rule (inp := inp) (x := j) (body := body) P (lo := 0) (l := 0) rfl hh (step := 1) (d := 1) rfl
    (by decide) (by omega) ok (fun _ _ v h => ⟨h.ok,h.fixed.set v,h.span.copy rfl⟩)
    (by unfold P; rw [Nat.zero_mul]; exact ⟨ok,.refl _ _,.empty ..⟩) (by
      intro k t hk h _ ar x; simp only [Nat.zero_add,Nat.mul_one] at hk x
      have r := step k t hk h ar.size (ar.bufs 1 quiet) x
      refine ⟨r.ok,r.ok,h.fixed.thenF r.fixed,?_⟩
      rw [Nat.succ_mul]; exact h.span.append r.span (fun _ _ => rfl))
  rw [trip_one] at r; exact r.2

theorem unpack_one (inp : Nat → ByteArray) (a : Ready s w n p d) (pos idx : Q) (j i : Nat)
    (ep : Eval s pos j) (ei : Eval s idx i) (hp : p+j < (s.bufs.get 1).size/8)
    (hi : 64*i+64 ≤ (s.bufs.get 0).size) (lim : (s.bufs.get 0).size < 2^63) (room : n*16 < 2^64)
    (eq : expanded (atW s 1 (p+j)) = loadV g (8*i)) :
    Wrote s ((unpack (q 2) pos idx).exec inp s) 4 0 (8*i) 8 (fun l => word g (8*i+l)) := by
  have size := a.room
  obtain ⟨o,st,m⟩ := unpack_exec s inp (q 2) pos idx i (p+j)
    ((a.src.ev (by decide)).addr ep (by omega) s (fun _ _ => rfl))
    (fun t h => (mulN (EvN.lit 64 (by decide)) (ei t h) (by omega)).to (by omega)) hp (by omega)
  refine ⟨o.trans a.ok,st.fixed,?_⟩
  apply Span.copy _ m; apply span_eight _ _ _ _ (by omega)
  intro l hl; unfold atW at eq; rw [eq]; unfold loadV; apply Vector.getElem_ofFn

theorem finish {t : St} {j : Nat} (h : Wrote s t j 0 0 (cells w*8) (word (life (64*w) g)))
    (sz : (t.bufs.get 0).size = 64*cells w) (b : Binary (64*w) g) : t.ok = true ∧ t.bufs.get 0 = life (64*w) g := by
  have r : Binary (64*w) (life (64*w) g) := (passes_correct b 8).1
  refine ⟨h.ok,ext_rd (w := .i64) (n := cells w*8) (by decide) ?_ ?_ ?_⟩
  · rw [sz]; change _ = _*8;omega
  · rw [r.1,Nat.mul_left_comm (64*w) 64 w]; change 64*cells w = _*8; omega
  · intro i hi; have e := h.span.inside i hi; rw [Nat.zero_add] at e; exact e

set_option maxHeartbeats 1500000 in
theorem out_small (inp : Nat → ByteArray) (b : Binary (64*1) g) (sz : (s.bufs.get 0).size = 4096)
    (live : Live 1 66 tall (passes 1 g 8) s) :
    let t := smallOut.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*1) g := by
  obtain ⟨p,d,a,h⟩ := live
  have pair := a.pair; have room := a.room
  refine finish (s := s) (j := 4) ?_ ((exec_size inp smallOut s 0).trans sz) b
  refine output_loop (j := 4) (inp := inp) (body := unpack (q 2) (q 4+1) (q 4)) 0 8 _
    (hi := q 0) (z := 64) a.size (by decide) a.ok (by decide) ?_
  intro k t hk done size mem x
  have r := a.move done.ok done.fixed (size 1) (by decide)
  have z := size 0; have z' := size 1
  have e := x.ev (by decide)
  have eq : expanded (atW t 1 (p+(k+1))) = loadV (life (64*1) g) (8*k) := by
    rw [show atW t 1 (p+(k+1)) = atW s 1 (p+(k+1)) by unfold atW;rw [mem],h _ (by omega)]
    simpa [tall,pad,show k ≠ 64 by omega] using packed_life b k 0 hk (by decide)
  have o := unpack_one inp r _ _ _ _ (e.add .one (by omega)) e (by omega) (by omega) (by omega) (by decide) eq
  simpa only [Nat.zero_add,Nat.mul_comm 8 k] using o

#print axioms out_small
end LeanNative.Life
