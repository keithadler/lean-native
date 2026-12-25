import LeanNative.Driver.LifeBandLoop

/-! One row and one generation of a band. The rows above and below are the neighbours in the buffer. -/

namespace LeanNative.Life
open Loop KRules

theorem band_match (src dst a b c x : Q) : Matches src dst a b c x false := by unfold Matches; with_unfolding_all rfl

/-- Rows `lo` to `hi - 1` of the buffer at word `p` hold `f` with the halo words. -/
def Lines (s : St) (p w lo hi : Nat) (f : Grid) :=
  ∀ r, lo ≤ r → r < hi → Has s 1 (p+r*(w+2)) (w+2) (pad w (f r))
def later (w : Nat) (f : Grid) (r x : Nat) : W :=
  evolve (around w (f (r-1)) x) (around w (f r) x) (around w (f (r+1)) x)

variable {s t : St} {w p d r x n lo hi : Nat} {f : Grid} {src dst : Q}
theorem window_pad {g : Nat → W} (a : Has s 1 p (w+2) (pad w g)) (i : Nat) (hx : x+i < w) :
    window (s.bufs.get 1) false (p+1+x) i = around w g (x+i) := by
  have l : pad w g (x+i) = g (prev w (x+i)) := by
    unfold pad prev; rw [ite_eq_right (show x+i ≠ w+1 by omega)]; split <;> rfl
  have c : pad w g (x+i+1) = g (x+i) := by simp [pad,show x+i ≠ w by omega]
  have d : pad w g (x+i+2) = g (succ w (x+i)) := by
    unfold pad succ; rw [ite_eq_right (by omega)]; split <;> split <;> first | rfl | omega
  change Triple.mk (atW s 1 (p+1+x-1+i)) (atW s 1 (p+1+x+i)) (atW s 1 (p+1+x+1+i)) = _
  rw [show p+1+x-1+i = p+(x+i) by omega,show p+1+x+i = p+(x+i+1) by omega,show p+1+x+1+i = p+(x+i+2) by omega,
    a _ (by omega),a _ (by omega),a _ (by omega),l,c,d]; rfl

/-- What the code for a generation needs: the side, and two buffers of `n` rows that do not meet. -/
structure Two (s : St) (w p d n : Nat) (src dst : Q) : Prop where
  ok : s.ok = true
  size : Val s 0 (64*w)
  src : Fine 5 s src (p*8)
  dst : Fine 5 s dst (d*8)
  from_ : p+n*(w+2) ≤ (s.bufs.get 1).size/8
  to_ : d+n*(w+2) ≤ (s.bufs.get 1).size/8
  apart : p+n*(w+2) ≤ d ∨ d+n*(w+2) ≤ p
theorem Two.move {j : Nat} (a : Two s w p d n src dst) (ok : t.ok = true) (l : Low j s t) (hj : 5 ≤ j)
    (sz : (t.bufs.get 1).size = (s.bufs.get 1).size) : Two t w p d n src dst :=
  ⟨ok,l.val a.size (by omega),a.src.next (l.le hj),a.dst.next (l.le hj),by rw [sz];exact a.from_,by rw [sz];exact a.to_,a.apart⟩

theorem line_le (h : r < n) (m : Nat) : r*m+m ≤ n*m := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
theorem line_eval {a : Q} (size : Val s 0 (64*w)) (e : Eval s a r) (h : r*(w+2)+1 < 2^64) (hw : w+2 < 2^64) :
    Eval s (lineQ a) (r*(w+2)+1) :=
  (e.mul ((dimensions size).add (.lit 2 (by decide)) hw) (by omega)).add .one h

set_option maxHeartbeats 1500000 in
theorem band_one (inp : Nat → ByteArray) {v : Bool} (a : Two s w p d n src dst) (lim : (s.bufs.get 1).size < 2^62)
    (h : Lines s p w (r-1) (r+2) f) (vy : Val s 6 r) (h0 : 0 < r) (hr : r+1 < n)
    (vx : Val s 7 x) (hx : x+width v ≤ w) :
    Put s ((bandCell v src dst).exec inp s) 7 1 (d+(r*(w+2)+1+x)) (width v) (fun i => later w f r (x+i)) := by
  have wd : 0 < width v := by cases v <;> decide
  have A := a.from_; have B := a.to_
  have y := vy.ev (by decide)
  have x' := vx.ev (by decide)
  have up := line_eval a.size (y.sub .one h0) (by have := line_le (show r-1 < n by omega) (w+2); omega)
    (by have := line_le hr (w+2); omega)
  have mid := line_eval a.size y (by have := line_le (show r < n by omega) (w+2); omega)
    (by have := line_le hr (w+2); omega)
  have dn := line_eval a.size (y.add .one (by have := line_le hr (w+2); have := Nat.le_mul_of_pos_right (r+1) (show 0 < w+2 by omega); omega))
    (by have := line_le hr (w+2); omega) (by have := line_le hr (w+2); omega)
  have S := a.src.ev (by decide); have D := a.dst.ev (by decide)
  have pos {c : Nat} {e : Q} (hq : c < n) (E : Eval s e (c*(w+2)+1)) : RowOK s v false src (e+q 7) (p+(c*(w+2)+1+x)) := by
    have := line_le hq (w+2)
    exact rowOK S (E.add x' (by omega)) (by omega) (by simp;omega) (by omega)
  have u := pos (show r-1 < n by omega) up
  have m := pos (show r < n by omega) mid
  have l := pos hr dn
  have k : Fetch s (dst+8*(lineQ (q 6)+q 7)) (d+(r*(w+2)+1+x)) (width v) := by
    have := line_le (show r < n by omega) (w+2)
    exact ⟨D.addr (mid.add x' (by omega)) (by omega),by omega⟩
  have eq (i : Nat) (hi : i < width v) : update (s.bufs.get 1) false (p+((r-1)*(w+2)+1+x)) (p+(r*(w+2)+1+x))
      (p+((r+1)*(w+2)+1+x)) i = later w f r (x+i) := by
    have c (q : Nat) : p+(q*(w+2)+1+x) = p+q*(w+2)+1+x := by omega
    unfold update later
    rw [c,c,c,window_pad (h _ (by omega) (by omega)) i (by omega),window_pad (h r (by omega) (by omega)) i (by omega),
      window_pad (h _ (by omega) (by omega)) i (by omega)]
  cases v
  · obtain ⟨ok,st,mem⟩ := cell_exec s inp _ _ _ _ _ _ _ _ _ _ u m l k
    refine ⟨ok.trans a.ok,st.low (by decide),?_⟩
    apply Span.copy _ mem; apply Span.congr (span_one _ _ _ _ k.2)
    intro i hi; obtain rfl : i=0 := by change i < 1 at hi;omega
    exact eq 0 hi
  · obtain ⟨ok,st,mem⟩ := vectorCell_exec s inp _ _ _ _ _ _ _ _ _ _ _ (band_match ..) u m l k
    refine ⟨ok.trans a.ok,st.low (by decide),?_⟩
    apply Span.copy _ mem; apply span_eight _ _ _ _ k.2
    intro i hi; unfold updates; rw [Vector.getElem_ofFn]; exact eq i hi

theorem Lines.keep {b m : Nat} {g : Nat → W} (h : Lines s p w lo hi f) (k : Span s t 1 b m g)
    (hn : hi ≤ n) (e : p+n*(w+2) ≤ b ∨ b+m ≤ p) : Lines t p w lo hi f := by
  intro r h1 h2; have := line_le (show r < n by omega) (w+2)
  exact k.keep (h r h1 h2) (by omega)

theorem band_chunk (inp : Nat → ByteArray) (v : Bool) (a : Two s w p d n src dst) (lim : (s.bufs.get 1).size < 2^62)
    (h : Lines s p w (r-1) (r+2) f) (vy : Val s 6 r) (h0 : 0 < r) (hr : r+1 < n)
    (lo hi st : Q) (l z : Nat) (hl : EvN s.vars lo l) (hh : EvN s.vars hi z)
    (hd : EvN s.vars st (width v)) (hz : z ≤ w) (aligned : ∀ k, l+k*width v < z → l+k*width v+width v ≤ z) :
    Put s ((Stmt.for_ 7 lo hi st (bandCell v src dst)).exec inp s) 7 1 (d+(r*(w+2)+1)+l) (trip l z (width v)*width v)
      (fun i => later w f r (l+i)) := by
  have wd : 0 < width v ∧ width v ≤ 8 := by cases v <;> decide
  have bound := line_le (show r < n by omega) (w+2)
  have A := a.to_; have B := a.apart
  refine put_loop _ _ _ _ hl hh hd wd.1 (by omega) a.ok ?_
  intro k t hk done ar x
  have stop := aligned k hk
  have keep : Lines t p w (r-1) (r+2) f := h.keep done.span (n := n) (by omega) (by omega)
  have cell := band_one (v := v) inp (a.move done.ok done.low (by decide) (ar.size 1)) (by rw [ar.size 1];exact lim) keep
    (done.low.val vy (by decide)) h0 hr x (by omega)
  rw [show d+(r*(w+2)+1)+l+k*width v=d+(r*(w+2)+1+(l+k*width v)) by omega]
  simpa only [Nat.add_assoc] using cell

theorem Put.halo {p r n j : Nat} {f : Nat → W} {inp : Nat → ByteArray} (h : Put s t 7 1 (p+r+1) n f)
    {base row len : Q} (bp : Eval t base (p*8)) (br : Eval t row (r+1)) (bn : Eval t len n) (hn : 0 < n)
    (room : p+r+(n+2) ≤ (t.bufs.get 1).size/8) (lim : (t.bufs.get 1).size < 2^64) (hj : j ≤ 7) :
    Put s ((haloQ base row len).exec inp t) j 1 (p+r) (n+2) (pad n f) := by
  obtain ⟨ok,st,w⟩ := halo_exec _ inp base row len p r n f bp br bn hn room lim h.span.inside
  exact ⟨ok.trans h.ok,(h.low.trans (st.low (by decide))).le hj,w.inside,
    fun i hi => (w.outside i hi).trans (h.span.outside i (by omega))⟩

set_option maxHeartbeats 1500000 in
theorem band_row (inp : Nat → ByteArray) (a : Two s w p d n src dst) (lim : (s.bufs.get 1).size < 2^62) (hw : 0 < w)
    (h : Lines s p w (r-1) (r+2) f) (vy : Val s 6 r) (h0 : 0 < r) (hr : r+1 < n) :
    Put s ((bandRow src dst).exec inp s) 6 1 (d+r*(w+2)) (w+2) (pad w (later w f r)) := by
  have bound := line_le (show r < n by omega) (w+2)
  have A := a.to_; have B := a.apart
  have cut {u : St} (e : Val u 0 (64*w)) : EvN u.vars bandCut (w/8*8) :=
    mulN ((dimensions e).now.lshr (k := 3) (by decide)) (EvN.lit 8 (by decide)) (by omega)
  let u := (Stmt.for_ 7 0 bandCut 8 (bandCell true src dst)).exec inp s
  have v : Put s u 7 1 (d+(r*(w+2)+1)) (w/8*8) (later w f r) := by
    have e := band_chunk inp true a lim h vy h0 hr 0 bandCut 8 0 (w/8*8) rfl (cut a.size) rfl
      (by omega) (by simp [width]; intros;omega)
    simpa only [width,↓reduceIte,trip_eight,Nat.zero_add,Nat.add_zero] using e
  have sz : (u.bufs.get 1).size = (s.bufs.get 1).size := exec_size ..
  have b := a.move v.ok v.low (by decide) sz
  have h' : Lines u p w (r-1) (r+2) f := h.keep v.span (n := n) (by omega) (by omega)
  let y := (Stmt.for_ 7 bandCut wQ 1 (bandCell false src dst)).exec inp u
  have r' := band_chunk inp false b (by rw [sz];exact lim) h' (v.low.val vy (by decide)) h0 hr bandCut wQ 1 (w/8*8) w
    (cut b.size) (dimensions b.size).now rfl (by omega) (by simp [width]; intros;omega)
  have sum : w/8*8+trip (w/8*8) w (width false)*width false = w := by simp [trip,width];omega
  have both : Put s y 7 1 (d+r*(w+2)+1) w (later w f r) := by
    refine ⟨r'.ok,v.low.trans r'.low,?_⟩
    have e := v.span.append r'.span (fun _ _ => rfl)
    rw [sum,← Nat.add_assoc] at e; exact e
  have sy : (y.bufs.get 1).size = (s.bufs.get 1).size := (exec_size ..).trans sz
  have c := a.move both.ok both.low (by decide) sy
  exact both.halo (c.dst.ev (by decide)) (line_eval c.size ((both.low.val vy (by decide)).ev (by decide)) (by omega) (by omega))
    (dimensions c.size) hw (by omega) (by omega) (by decide)

/-- One generation: rows `lo` to `hi - 1` of the other buffer. -/
theorem band_step (inp : Nat → ByteArray) (a : Two s w p d n src dst) (lim : (s.bufs.get 1).size < 2^62) (hw : 0 < w)
    (h : Lines s p w (lo-1) (hi+1) f) (h0 : 0 < lo) (hr : hi < n) {lo' hi' : Q} (hl : EvN s.vars lo' lo) (hh : EvN s.vars hi' hi) :
    Put s ((bandStep src dst lo' hi').exec inp s) 6 1 (d+lo*(w+2)) ((hi-lo)*(w+2))
      (flat (w+2) (fun k => pad w (later w f (lo+k)))) := by
  have A := a.to_; have B := a.apart
  have big := Nat.le_mul_of_pos_right n (show 0 < w+2 by omega)
  refine put_rows 1 d (w+2) (fun r => pad w (later w f r)) hl hh (by omega) a.ok ?_
  intro r t h1 h2 done ar vy
  have k : Lines t p w (r-1) (r+2) f := by
    intro q q1 q2
    have := line_le (show q < n by omega) (w+2)
    have e : lo*(w+2)+(r-lo)*(w+2) = r*(w+2) := by rw [← Nat.add_mul,Nat.add_sub_cancel' h1]
    have := line_le (show r < n by omega) (w+2)
    exact done.span.keep (h q (by omega) (by omega)) (by omega)
  exact band_row inp (a.move done.ok done.low (by decide) (ar.size 1)) (by rw [ar.size 1];exact lim) hw k vy (by omega) (by omega)

theorem Put.lines {g : Grid} (h : Put s t 6 1 (d+lo*(w+2)) ((hi-lo)*(w+2)) (flat (w+2) (fun k => pad w (g (lo+k))))) :
    Lines t d w lo hi g := by
  intro r h1 h2 i hx
  have e : lo*(w+2)+(r-lo)*(w+2) = r*(w+2) := by rw [← Nat.add_mul,Nat.add_sub_cancel' h1]
  have b := line_le (show r-lo < hi-lo by omega) (w+2)
  have := h.span.inside ((r-lo)*(w+2)+i) (by omega)
  rw [flat_at hx,Nat.add_sub_cancel' h1] at this
  rw [← this]; congr 1; omega

#print axioms band_step
end LeanNative.Life
