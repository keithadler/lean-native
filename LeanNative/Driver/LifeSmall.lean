import LeanNative.Driver.LifeLayout

namespace LeanNative.Life
open Loop KRules

def smallCell := vectorCell (q 2) (q 3) 0 1 2 (q 4) 3 2 true
def smallLoop := Stmt.for_ 4 0 (q 0) 8 smallCell
def smallStep := block [smallLoop,haloQ (q 3) 1 (q 0)]
structure Ready (s : St) (w n p d : Nat) : Prop where
  ok : s.ok = true
  size : Val s 0 (64*w)
  src : Val s 2 (p*8)
  dst : Val s 3 (d*8)
  room : (s.bufs.get 1).size = n*16
  pair : p=0 ∧ d=n ∨ p=n ∧ d=0

variable {s t : St} {p d n w : Nat} {f : Grid}
theorem Ready.move {j : Nat} (a : Ready s w n p d) (ok : t.ok = true) (fix : Fixed j s t)
    (sz : (t.bufs.get 1).size = (s.bufs.get 1).size) (hj : 4 ≤ j) : Ready t w n p d :=
  ⟨ok,fix.val a.size (by omega),fix.val a.src (by omega),fix.val a.dst (by omega),sz.trans a.room,a.pair⟩

set_option maxHeartbeats 1500000 in
theorem step_small (inp : Nat → ByteArray) (a : Ready s 1 66 p d) (h : Has s 1 p 66 (tall f)) :
    Wrote s (smallStep.exec inp s) 4 1 d 66 (tall (generation 1 f)) := by
  have pair := a.pair; have room := a.room
  let g := fun i => generation 1 f i 0
  have loop : Wrote s (smallLoop.exec inp s) 4 1 (d+1) 64 g := by
    refine sweep (j := 4) (inp := inp) (body := smallCell) 1 (d+1) 8 g (lo := 0) (a := 0) (by rfl)
      (hi := q 0) (z := 64) a.size (st := 8) (d := 8) (by rfl) (by decide) (by decide) a.ok ?_
    intro k t hk done sz x
    have r := a.move done.ok done.fixed (sz 1) (by decide)
    have data := done.span.keep h (by omega)
    have src := r.src.ev (by decide); have dst := r.dst.ev (by decide)
    have xt : Eval t (q 4) (k*8) := (show Val t 4 (k*8) by simpa using x).ev (by decide)
    have b := r.room
    have u := Eval.add .zero xt (by omega)
    have m := Eval.add .one xt (by omega)
    have l := Eval.add (show Eval t 2 2 from fun _ _ => rfl) xt (by omega)
    obtain ⟨ok,st,mem⟩ := vectorCell_exec t inp _ _ _ _ _ _ _ (p+(0+k*8)) (p+(1+k*8)) (p+(2+k*8)) (d+(1+k*8)) small_match
      ⟨⟨src.addr u (by omega),by change _+8 ≤ _;omega⟩,by simp,by simp⟩
      (rowOK src m (by omega) (by simp [width];omega) (by omega))
      (rowOK src l (by omega) (by simp [width];omega) (by omega))
      ⟨dst.addr m (by omega),by omega⟩
    refine ⟨ok.trans done.ok,st.fixed,?_⟩
    rw [show d+1+k*8=d+(1+k*8) by omega]
    apply Span.copy _ mem; apply span_eight _ _ _ _ (by omega)
    intro i hi; unfold updates; rw [Vector.getElem_ofFn]; exact small_update data (by omega)
  have r := a.move loop.ok loop.fixed (exec_size ..) (by decide)
  exact loop.padRow (p := d) (r := 0) (r.dst.ev (by decide)) .one (r.size.ev (by decide))
    (by decide) (by omega) (by omega)

#print axioms step_small
end LeanNative.Life
