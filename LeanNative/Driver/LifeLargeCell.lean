import LeanNative.Driver.LifeSmall

namespace LeanNative.Life
open Loop KRules

def start (w y : Nat) := y*(w+2)+1
def largeCell (v : Bool) := if v then vectorCell (q 2) (q 3) upQ rowQ downQ (q 4) 3 2 false
  else cell (q 2) (q 3) upQ rowQ downQ (q 4) 3 2 false
variable {s : St} {w p d y x : Nat} {f : Grid} {v : Bool}
theorem start_eval {a : Q} (g : Good w) (sz : Val s 0 (64*w)) (e : Eval s a y) (hy : y < 64*w) :
    Eval s (a*pitchQ+1) (start w y) := by
  have l := g.lim; have r := g.room.1; unfold space at r
  have h := row_le hy (w+2)
  have pitch : Eval s pitchQ (w+2) := (dimensions sz).add (fun _ _ => rfl) (by omega)
  exact (e.mul pitch (by omega)).add .one (by omega)

theorem rowPos {a : Q} (g : Good w) (a0 : Ready s w (space w) p d) (e : Eval s a (start w y))
    (hy : y < 64*w) (vx : Val s 4 x) (hx : x+width v ≤ w) :
    RowOK s v false (q 2) (a+q 4) (p+(start w y+x)) ∧ Fetch s (q 3+8*(a+q 4)) (d+(start w y+x)) (width v) := by
  have h := row_le hy (w+2); change _ ≤ space w at h
  have r := g.room.1; have room := a0.room; have pair := a0.pair
  have b : start w y+x+width v+1 ≤ space w := by unfold start;omega
  have pos : 0 < start w y+x := by unfold start;omega
  have z := e.add (vx.ev (by decide)) (by omega)
  exact ⟨rowOK (a0.src.ev (by decide)) z pos (by simp;omega) (by omega),
    (a0.dst.ev (by decide)).addr z (by omega),by omega⟩

set_option maxHeartbeats 1500000 in
theorem large_one (inp : Nat → ByteArray) (g : Good w) (a : Ready s w (space w) p d)
    (h : Has s 1 p (space w) (padded w f)) (vy : Val s 5 y) (hy : y < 64*w)
    (vx : Val s 4 x) (hx : x+width v ≤ w) :
    Wrote s ((largeCell v).exec inp s) 4 1 (d+(start w y+x)) (width v) (fun i => generation w f y (x+i)) := by
  have hu : prev (64*w) y < 64*w := by unfold prev; split <;> omega
  have hl : succ (64*w) y < 64*w := by unfold succ; split <;> omega
  obtain ⟨up,dn⟩ := y_wrap a.size vy hy g.lim
  have u := (rowPos g a (start_eval g a.size up hu) hu vx hx).1
  obtain ⟨m,k⟩ := rowPos g a (start_eval g a.size (vy.ev (by decide)) hy) hy vx hx
  have l := (rowPos g a (start_eval g a.size dn hl) hl vx hx).1
  have eq (i : Nat) (hi : i < width v) : update (s.bufs.get 1) false (p+(start w (prev (64*w) y)+x))
      (p+(start w y+x)) (p+(start w (succ (64*w) y)+x)) i = generation w f y (x+i) := by
    unfold update start; rw [window_large h hu i (by omega),window_large h hy i (by omega),window_large h hl i (by omega)]; rfl
  cases v
  · obtain ⟨ok,st,mem⟩ := cell_exec s inp (q 2) (q 3) upQ rowQ downQ (q 4) _ _ _ _ u m l k
    refine ⟨ok.trans a.ok,st.fixed,?_⟩
    apply Span.copy _ mem; apply Span.congr (span_one _ _ _ _ k.2)
    intro i hi; obtain rfl : i=0 := by change i < 1 at hi;omega
    exact eq 0 hi
  · obtain ⟨ok,st,mem⟩ := vectorCell_exec s inp _ _ _ _ _ _ _ _ _ _ _ large_match u m l k
    refine ⟨ok.trans a.ok,st.fixed,?_⟩
    apply Span.copy _ mem; apply span_eight _ _ _ _ k.2
    intro i hi; unfold updates; rw [Vector.getElem_ofFn]; exact eq i hi

#print axioms large_one
end LeanNative.Life
