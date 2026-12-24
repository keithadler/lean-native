import LeanNative.Driver.LifeOutput

namespace LeanNative.Life
open Loop KRules

set_option maxHeartbeats 1500000 in
theorem out_large {g : ByteArray} {w : Nat} {s : St} (inp : Nat → ByteArray) (good : Good w)
    (b : Binary (64*w) g) (sz : (s.bufs.get 0).size = 64*cells w)
    (live : Live w (space w) (padded w) (passes w g 8) s) :
    let t := largeOut.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) g := by
  obtain ⟨p,d,a,h⟩ := live
  have pair := a.pair; have room := a.room; have lim := good.lim; obtain ⟨l,r⟩ := good.room
  refine finish (s := s) (j := 5) ?_ ((exec_size inp largeOut s 0).trans sz) b
  unfold cells; rw [Nat.mul_assoc]
  refine output_loop (j := 5) (inp := inp) (body := outRow) 0 (w*8) _ (hi := q 0) (z := 64*w) a.size (by omega) a.ok (by decide) ?_
  intro y t hy done size mem vy
  have at0 := a.move done.ok done.fixed (size 1) (by decide)
  have c := row_le hy w; change _ ≤ cells w at c
  have c' := row_le hy (w+2); change _ ≤ space w at c'
  have row := padded_at h hy
  have inner : Wrote t (outRow.exec inp t) 4 0 (0+y*(w*8)) (w*8) (fun i => word (life (64*w) g) (y*(w*8)+i)) := by
    refine output_loop (j := 4) (inp := inp) (body := unpack (q 2) posQ idxQ) _ 8 _ (dimensions at0.size).now
      (by omega) done.ok (by decide) ?_
    intro x u hx part sz' mem' vx
    have a' := at0.move part.ok part.fixed (sz' 1) (by decide)
    have z := (sz' 0).trans ((size 0).trans sz); have z' := a'.room
    obtain ⟨e,j⟩ := index_eval good a'.size (part.fixed.val vy (by decide)) hy vx hx
    have eq : expanded (atW u 1 (p+(start w y+x))) = loadV (life (64*w) g) (8*(y*w+x)) := by
      have v : atW u 1 (p+(start w y+x)) = atW s 1 (p+y*(w+2)+(x+1)) := by
        unfold atW start; rw [mem',mem,show p+(y*(w+2)+1+x)=p+y*(w+2)+(x+1) by omega]
      rw [v,row _ (by omega)]; simpa [pad,show x ≠ w by omega] using packed_life b y x hy hx
    have o := unpack_one inp a' _ _ _ _ j e (by unfold start;omega) (by omega) (by omega) l eq
    rw [show 0+y*(w*8)+x*8=8*(y*w+x) by rw [← Nat.mul_assoc];omega]
    exact ⟨o.ok,o.fixed,o.span.congr (by intro i _; rw [← Nat.mul_assoc];congr 1;omega)⟩
  exact ⟨inner.ok,inner.fixed.outer,inner.span⟩

#print axioms out_large
end LeanNative.Life
