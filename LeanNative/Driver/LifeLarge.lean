import LeanNative.Driver.LifeLargeCell

namespace LeanNative.Life
open Loop KRules

def cutoff := (wQ >>> 3)*8
def vecLoop := Stmt.for_ 4 0 cutoff 8 (largeCell true)
def remLoop := Stmt.for_ 4 cutoff wQ 1 (largeCell false)
def inner := block [vecLoop,remLoop]
def largeRow := block [vecLoop,remLoop,haloQ (q 3) rowQ wQ]
def largeStep := Stmt.for_ 5 0 (q 0) 1 largeRow
variable {s : St} {w p d y : Nat} {f : Grid}
theorem cutoff_eval (g : Good w) (a : Val s 0 (64*w)) : EvN s.vars cutoff (w/8*8) := by
  have l := g.lim
  exact mulN ((dimensions a).now.lshr (k := 3) (by decide)) (EvN.lit 8 (by decide)) (by omega)

theorem chunk_loop (inp : Nat → ByteArray) (g : Good w) (a : Ready s w (space w) p d)
    (h : Has s 1 p (space w) (padded w f)) (vy : Val s 5 y) (hy : y < 64*w)
    (v : Bool) (lo hi st : Q) (l z : Nat) (hl : EvN s.vars lo l) (hh : EvN s.vars hi z)
    (hd : EvN s.vars st (width v)) (hz : z ≤ w) (aligned : ∀ k, l+k*width v < z → l+k*width v+width v ≤ z) :
    Wrote s ((Stmt.for_ 4 lo hi st (largeCell v)).exec inp s) 4 1 (d+start w y+l) (trip l z (width v)*width v)
      (fun i => generation w f y (l+i)) := by
  have wd : 0 < width v ∧ width v ≤ 8 := by cases v <;> decide
  have lim := g.lim; have pair := a.pair
  have bound := row_le hy (w+2); change _ ≤ space w at bound
  refine sweep _ _ _ _ hl hh hd wd.1 (by omega) a.ok ?_
  intro k t hk done sz x
  have stop := aligned k hk
  have keep := done.span.keep h (by unfold start;omega)
  have r := large_one (v := v) inp g (a.move done.ok done.fixed (sz 1) (by decide)) keep
    (done.fixed.val vy (by decide)) hy x (by omega)
  rw [show d+start w y+l+k*width v=d+(start w y+(l+k*width v)) by omega]
  simpa only [Nat.add_assoc] using r

set_option maxHeartbeats 1500000 in
theorem large_row (inp : Nat → ByteArray) (g : Good w) (a : Ready s w (space w) p d)
    (h : Has s 1 p (space w) (padded w f)) (vy : Val s 5 y) (hy : y < 64*w) :
    Wrote s (largeRow.exec inp s) 4 1 (d+y*(w+2)) (w+2) (pad w (generation w f y)) := by
  have pair := a.pair; have room := a.room; have lim := g.room.1
  have bound := row_le hy (w+2); change _ ≤ space w at bound
  have v : Wrote s (vecLoop.exec inp s) 4 1 (d+start w y) (w/8*8) (generation w f y) := by
    have r := chunk_loop inp g a h vy hy true 0 cutoff 8 0 (w/8*8) rfl (cutoff_eval g a.size) rfl
      (by omega) (by simp [width]; intros;omega)
    simpa only [width,↓reduceIte,trip_eight,Nat.zero_add,Nat.add_zero,vecLoop] using r
  have b := a.move v.ok v.fixed (exec_size ..) (by decide)
  have h' := v.span.keep h (by unfold start;omega)
  have r := chunk_loop inp g b h' (v.fixed.val vy (by decide)) hy false cutoff wQ 1 (w/8*8) w
    (cutoff_eval g b.size) (dimensions b.size).now rfl (by omega) (by simp [width]; intros;omega)
  have sum : w/8*8+trip (w/8*8) w (width false)*width false = w := by simp [trip,width];omega
  have both : Wrote s (inner.exec inp s) 4 1 (d+y*(w+2)+1) w (generation w f y) := by
    refine ⟨r.ok,v.fixed.thenF r.fixed,?_⟩
    have e := v.span.append r.span (fun _ _ => rfl)
    rw [sum,start,← Nat.add_assoc] at e; exact e
  have c := a.move both.ok both.fixed (exec_size ..) (by decide)
  exact both.padRow (c.dst.ev (by decide)) (start_eval g c.size ((both.fixed.val vy (by decide)).ev (by decide)) hy)
    (dimensions c.size) g.pos (by omega) (by omega)

theorem step_large (inp : Nat → ByteArray) (g : Good w) (a : Ready s w (space w) p d)
    (h : Has s 1 p (space w) (padded w f)) :
    Wrote s (largeStep.exec inp s) 5 1 d (space w) (padded w (generation w f)) := by
  have lim := g.lim; have pair := a.pair
  unfold largeStep space; rw [← trip_one (64*w)]
  refine sweep 1 d (w+2) _ (by rfl) a.size (by rfl) (by decide) (by omega) a.ok ?_
  intro k t hk done sz x
  simp only [Nat.zero_add,Nat.mul_one] at hk x
  have bound := row_le hk (w+2); change _ ≤ space w at bound
  have r := large_row inp g (a.move done.ok done.fixed (sz 1) (by decide)) (done.span.keep h (by omega)) x hk
  exact ⟨r.ok,r.fixed.outer,r.span.congr (fun i hi => (flat_at hi (fun y => pad w (generation w f y)) k).symm)⟩

#print axioms step_large
end LeanNative.Life
