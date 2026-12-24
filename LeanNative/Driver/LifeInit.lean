import LeanNative.Driver.LifeSwap

namespace LeanNative.Life
open Loop KRules

def smallPack := Stmt.for_ 4 0 (q 0) 1 (pack (q 4) (q 4+1))
def smallInit := block [smallPack,haloQ 0 1 (q 0)]
def idxQ := q 5*wQ+q 4
def posQ := rowQ+q 4
def largePack := Stmt.for_ 4 0 wQ 1 (pack idxQ posQ)
def packRow := block [largePack,haloQ 0 rowQ wQ]
def largeInit := Stmt.for_ 5 0 (q 0) 1 packRow

variable {s : St} {w k y : Nat} {inp : Nat → ByteArray}
theorem pack_one (a b : Q) (p i : Nat) (ok : s.ok = true) (ia : Eval s a i) (pb : Eval s b p)
    (hi : 64*i+64 ≤ (inp 1).size) (hp : p < (s.bufs.get 1).size/8)
    (lim : (inp 1).size < 2^63) (room : (s.bufs.get 1).size < 2^64) :
    Wrote s ((pack a b).exec inp s) 4 1 p 1 (fun _ => encoded (inp 1) i) := by
  obtain ⟨o,st,m⟩ := pack_exec s inp a b i p
    ((mulN (EvN.lit 64 (by decide)) ia.now (by omega)).to (by omega))
    (fun t h => (mulN (EvN.lit 8 (by decide)) (pb t h) (by omega)).to (by omega)) (by omega) hp
  exact ⟨o.trans ok,st.fixed,(span_one s 1 p _ hp).copy m⟩

theorem init_small (a : Ready s 1 66 0 66) (sz : (inp 1).size = 4096) :
    Live 1 66 tall (packed 1 (inp 1)) (smallInit.exec inp s) := by
  have room := a.room
  have h : Wrote s (smallPack.exec inp s) 4 1 1 64 (fun y => packed 1 (inp 1) y 0) := by
    refine sweep (j := 4) (inp := inp) (body := pack (q 4) (q 4+1)) 1 1 1 _ (lo := 0) (a := 0) rfl
      (hi := q 0) (z := 64) a.size (st := 1) (d := 1) rfl (by decide) (by decide) a.ok ?_
    intro k t hk done size x
    have r := size 1; have e := x.ev (by decide)
    have b := pack_one (inp := inp) _ _ _ _ done.ok e (e.add .one (by omega)) (by omega) (by omega) (by omega) (by omega)
    rw [show 1+k*1=0+k*1+1 by omega]
    exact ⟨b.ok,b.fixed,b.span.congr (by intro i hi; simp [packed,show i=0 by omega])⟩
  have b := h.padRow (p := 0) (r := 0) (base := 0) (row := 1) .zero .one
    ((h.fixed.val a.size (by decide)).ev (by decide)) (by decide) (by omega) (by omega)
  exact ⟨0,66,a.move b.ok b.fixed (exec_size inp smallInit s 1) (by decide),b.span.inside⟩

theorem index_eval (g : Good w) (a : Val s 0 (64*w)) (vy : Val s 5 y) (hy : y < 64*w)
    (vx : Val s 4 k) (hk : k < w) : Eval s idxQ (y*w+k) ∧ Eval s posQ (start w y+k) := by
  obtain ⟨l,r⟩ := g.room; unfold cells at r; unfold space at l
  have b := row_le hy w; have c := row_le hy (w+2)
  have x := vx.ev (by decide); have y' := vy.ev (by decide)
  exact ⟨(y'.mul (dimensions a) (by omega)).add x (by omega),(start_eval g a y' hy).add x (by unfold start;omega)⟩

set_option maxHeartbeats 1000000 in
theorem init_large (g : Good w) (a : Ready s w (space w) 0 (space w)) (sz : (inp 1).size = 64*cells w) :
    Live w (space w) (padded w) (packed w (inp 1)) (largeInit.exec inp s) := by
  have lim := g.lim; have room := a.room; obtain ⟨l,r⟩ := g.room
  have h : Wrote s (largeInit.exec inp s) 5 1 0 (space w) (padded w (packed w (inp 1))) := by
    unfold largeInit space; rw [← trip_one (64*w)]
    refine sweep 1 0 (w+2) _ rfl a.size rfl (by decide) (by omega) a.ok ?_
    intro y t hy done size vy
    simp only [Nat.zero_add,Nat.mul_one] at hy vy
    have b := row_le hy w; change _ ≤ cells w at b
    have c := row_le hy (w+2); change _ ≤ space w at c
    have st := size 1; have at0 := done.fixed.val a.size (by decide)
    have row : Wrote t (largePack.exec inp t) 4 1 (0+y*(w+2)+1) w (packed w (inp 1) y) := by
      have count : trip 0 w 1*1 = w := by rw [trip_one,Nat.mul_one]
      refine Eq.mp (congrArg (fun n => Wrote t (largePack.exec inp t) 4 1 (0+y*(w+2)+1) n (packed w (inp 1) y)) count) ?_
      refine sweep (j := 4) (body := pack idxQ posQ) (lo := 0) (hi := wQ) (st := 1) _ _ _ _ rfl (dimensions at0).now rfl (by decide) (by omega) done.ok ?_
      intro k u hk rowdone size' vx
      simp only [Nat.zero_add,Nat.mul_one] at hk vx
      have su := size' 1
      obtain ⟨e,z⟩ := index_eval g (rowdone.fixed.val at0 (by decide)) (rowdone.fixed.val vy (by decide)) hy vx hk
      have one := pack_one (inp := inp) _ _ _ _ rowdone.ok e z (by omega) (by unfold start;omega) (by omega) (by omega)
      simp only [Nat.zero_add,Nat.mul_one]; exact ⟨one.ok,one.fixed,one.span.congr (by intro i hi; simp [packed,show i=0 by omega])⟩
    have dim := row.fixed.val at0 (by decide)
    have out := row.padRow (base := 0) .zero (start_eval g dim ((row.fixed.val vy (by decide)).ev (by decide)) hy)
      (dimensions dim) g.pos (by omega) (by omega)
    exact ⟨out.ok,out.fixed.outer,out.span.congr (fun i hi => (flat_at hi (fun j => pad w (packed w (inp 1) j)) y).symm)⟩
  exact ⟨0,space w,a.move h.ok h.fixed (exec_size ..) (by decide),h.span.inside⟩

#print axioms init_small
#print axioms init_large
end LeanNative.Life
