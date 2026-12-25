import LeanNative.Driver.LifeBandRow

/-! Eight generations of a band, and its rows of the output. -/

namespace LeanNative.Life
open Loop KRules

/-- The row of the grid (side `n`) that is row `r` of the buffers of the band from row `b` on. -/
def wrapAt (n b r : Nat) := if b+r < 8 then b+r+n-8 else if b+r-8 < n then b+r-8 else b+r-8-n
theorem wrap_row {n b y : Nat} (h : b+y < n) : wrapAt n b (y+8) = b+y := by
  unfold wrapAt; repeat' split
  all_goals omega
def folded (w : Nat) (g : ByteArray) (b k : Nat) : Grid := fun r => passes w g k (wrapAt (64*w) b r)

theorem later_folded {w b r : Nat} (g : ByteArray) (k : Nat) (hn : 16 ≤ 64*w) (h : 0 < r) (hb : b+r < 64*w+15) :
    later w (folded w g b k) r = folded w g b (k+1) r := by
  have u : prev (64*w) (wrapAt (64*w) b r) = wrapAt (64*w) b (r-1) := by
    unfold prev wrapAt; repeat' split
    all_goals omega
  have d : succ (64*w) (wrapAt (64*w) b r) = wrapAt (64*w) b (r+1) := by
    unfold succ wrapAt; repeat' split
    all_goals omega
  funext x
  simp only [later,folded,passes,Nat.fold_succ,generation,u,d]

variable {s t : St} {w H : Nat} {hq : Q}
theorem tall_eval (size : Val s 0 (64*w)) (hh : Fine 5 s hq H) (l : H+16 < 2^64) (hw : w+2 < 2^64)
    (r : (H+16)*(w+2) < 2^64) : Fine 5 s (tallQ hq) ((H+16)*(w+2)) :=
  (hh.add (.num 16 (by decide)) l).mul ((size.fine (by decide)).words.add (.num 2 (by decide)) hw) r

theorem Lines.congr {p lo hi : Nat} {f g : Grid} (h : Lines s p w lo hi f) (e : ∀ r, lo ≤ r → r < hi → f r = g r) :
    Lines s p w lo hi g := by
  intro r h1 h2; rw [← e r h1 h2]; exact h r h1 h2
theorem Lines.sub {p lo hi lo' hi' : Nat} {f : Grid} (h : Lines s p w lo hi f) (a : lo ≤ lo') (b : hi' ≤ hi) :
    Lines s p w lo' hi' f := fun r h1 h2 => h r (by omega) (by omega)

set_option maxHeartbeats 1500000 in
theorem band_gens (inp : Nat → ByteArray) (F : Nat → Grid) (ok : s.ok = true) (size : Val s 0 (64*w)) (hh : Fine 5 s hq H)
    (hw : 0 < w) (room : 2*((H+16)*(w+2)) ≤ (s.bufs.get 1).size/8) (lim : (s.bufs.get 1).size < 2^62)
    (gen : ∀ k r, 0 < r → r+1 < H+16 → later w (F k) r = F (k+1) r) (h : Lines s 0 w 0 (H+16) (F 0)) :
    let t := (bandGens hq).exec inp s
    t.ok = true ∧ Low 5 s t ∧ Lines t 0 w 8 (H+8) (F 8) ∧ ∀ i, 2*((H+16)*(w+2)) ≤ i → atW t 1 i = atW s 1 i := by
  have big := Nat.le_mul_of_pos_right (H+16) (show 0 < w+2 by omega)
  have big' := Nat.le_mul_of_pos_left (w+2) (show 0 < H+16 by omega)
  let T := (H+16)*(w+2)
  have far : Fine 5 s (8*tallQ hq) (T*8) :=
    (Fine.mul (.num 8 (by decide)) (tall_eval size hh (by omega) (by omega) (by omega)) (by omega)).to (by omega)
  have near : Fine 5 s 0 (0*8) := .num 0 (by decide)
  let P := fun k t => t.ok = true ∧ Low 5 s t ∧ Lines t 0 w (2*k) (H+16-2*k) (F (2*k)) ∧
    ∀ i, 2*T ≤ i → atW t 1 i = atW s 1 i
  refine (for_rule (inp := inp) (x := 5) (s := s) (lo := 0) (hi := lit 4) (step := 1) (l := 0) (h := 4) (d := 1)
    P rfl rfl rfl (by decide) (by decide) ok ?_ ?_ ?_).2
  · intro k t v h; exact ⟨h.1,h.2.1.set v,h.2.2.1,h.2.2.2⟩
  · exact ⟨ok,.refl _ _,h,fun _ _ => rfl⟩
  · intro k t hk ⟨tok,low,ls,same⟩ _ ar vk
    simp only [Nat.zero_add,Nat.mul_one] at hk vk
    have vk : Val t 5 k := vk
    have st := ar.size 1
    have K : Fine 6 t (2*q 5) (2*k) := (Fine.num 2 (by decide)).mul (vk.fine (by decide)) (by omega)
    have up : Fine 6 t (hq+15-2*q 5) (H+15-2*k) :=
      (((hh.next low).le (by decide)).add (.num 15 (by decide)) (by omega)).sub K (by omega)
    have up' : Fine 6 t (hq+14-2*q 5) (H+14-2*k) :=
      (((hh.next low).le (by decide)).add (.num 14 (by decide)) (by omega)).sub K (by omega)
    have A : Two t w 0 T (H+16) 0 (8*tallQ hq) :=
      ⟨tok,low.val size (by decide),near.next low,far.next low,by rw [st];omega,by rw [st];change T+T ≤ _;omega,by left;omega⟩
    have a := band_step inp A (lim := by rw [st];exact lim) hw (lo := 2*k+1) (hi := H+15-2*k)
      (ls.sub (by omega) (by omega)) (by omega) (by omega) (K.add (.num 1 (by decide)) (by omega)).now up.now
    let u := (bandStep 0 (8*tallQ hq) (2*q 5+1) (hq+15-2*q 5)).exec inp t
    have su : (u.bufs.get 1).size = (s.bufs.get 1).size := (exec_size ..).trans st
    have la : Lines u T w (2*k+1) (H+15-2*k) (F (2*k+1)) := a.lines.congr (fun r h1 h2 => gen _ _ (by omega) (by omega))
    have low' := low.trans (a.low.le (by decide))
    have B : Two u w T 0 (H+16) (8*tallQ hq) 0 :=
      ⟨a.ok,low'.val size (by decide),far.next low',near.next low',by rw [su];change T+T ≤ _;omega,by rw [su];omega,by right;omega⟩
    have b := band_step inp B (lim := by rw [su];exact lim) hw (lo := 2*k+2) (hi := H+14-2*k)
      (la.sub (by omega) (by omega)) (by omega) (by omega) ((K.next a.low).add (.num 2 (by decide)) (by omega)).now (up'.next a.low).now
    have e1 := line_le (show H+14-2*k < H+16 by omega) (w+2)
    have e2 := line_le (show H+13-2*k < H+16 by omega) (w+2)
    have m1 : (2*k+1)*(w+2)+(H+15-2*k-(2*k+1))*(w+2) ≤ T := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have m2 : (2*k+2)*(w+2)+(H+14-2*k-(2*k+2))*(w+2) ≤ T := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    refine ⟨b.ok,b.ok,low'.trans (b.low.le (by decide)),?_,?_⟩
    · exact (b.lines.congr (fun r h1 h2 => gen (2*k+1) _ (by omega) (by omega))).sub (by omega) (by omega)
    · intro i hi; exact (b.span.outside i (by omega)).trans ((a.span.outside i (by omega)).trans (same i hi))

set_option maxHeartbeats 1500000 in
/-- The rows of a band go to the words from `8c` on, if `at_` is the word `c + y * w + x` of the grid. -/
theorem band_out (inp : Nat → ByteArray) {g : ByteArray} {b c : Nat} {at_ : Q} (ok : s.ok = true) (size : Val s 0 (64*w))
    (hh : Fine 5 s hq H) (hw : 0 < w) (bin : Binary (64*w) g) (hb : b+H ≤ 64*w)
    (room : (H+16)*(w+2) ≤ (s.bufs.get 1).size/8) (lim : (s.bufs.get 1).size < 2^62)
    (out : 64*(c+H*w) ≤ (s.bufs.get 0).size) (lim' : (s.bufs.get 0).size < 2^62)
    (at_ok : ∀ t y x, Low 6 s t → Val t 6 y → Val t 7 x → y < H → x < w → EvN t.vars at_ (c+(y*w+x)))
    (h : Lines s 0 w 8 (H+8) (folded w g b 8)) :
    Put s ((bandOut hq at_).exec inp s) 6 0 (8*c) (H*(w*8)) (fun i => word (life (64*w) g) (8*(b*w)+i)) := by
  have big := Nat.le_mul_of_pos_right (H+16) (show 0 < w+2 by omega)
  have big' := Nat.le_mul_of_pos_left (w+2) (show 0 < H+16 by omega)
  have big'' := Nat.le_mul_of_pos_right H hw
  have r := put_loop (s := s) (j := 6) (inp := inp) (lo := 0) (hi := hq) (st := 1) (a := 0) (z := H) (d := 1)
    (body := .for_ 7 0 wQ 1 (unpack 0 (lineQ (q 6+8)+q 7) at_)) 0 (8*c) (w*8)
    (fun i => word (life (64*w) g) (8*(b*w)+i)) rfl hh.now rfl (by decide) (by omega) ok ?_
  · rwa [trip_to,Nat.sub_zero] at r
  intro y t hy done ar vy
  simp only [Nat.zero_add,Nat.mul_one] at hy vy
  have row := line_le hy w
  have rowp := line_le (show y+8 < H+16 by omega) (w+2)
  have ts := done.low.val size (by decide)
  have mt : t.bufs.get 1 = s.bufs.get 1 := ar.bufs 1 (show 1 ∉ [0] by decide)
  have r := put_loop (s := t) (j := 7) (inp := inp) (lo := 0) (hi := wQ) (st := 1) (a := 0) (z := w) (d := 1)
    (body := unpack 0 (lineQ (q 6+8)+q 7) at_) 0 (8*c+y*(w*8)) 8
    (fun i => word (life (64*w) g) (8*(b*w)+(y*(w*8)+i))) rfl (dimensions ts).now rfl (by decide) (by omega) done.ok ?_
  · rw [trip_to,Nat.sub_zero] at r; exact ⟨r.ok,r.low.le (by decide),r.span⟩
  intro x u hx part ar' vx
  simp only [Nat.zero_add,Nat.mul_one] at hx vx
  have mu : u.bufs.get 1 = s.bufs.get 1 := (ar'.bufs 1 (show 1 ∉ [0] by decide)).trans mt
  have zu : (u.bufs.get 0).size = (s.bufs.get 0).size := (ar'.size 0).trans (ar.size 0)
  have uy := part.low.val vy (by decide)
  have us := part.low.val ts (by decide)
  have pos : Eval u (lineQ (q 6+8)+q 7) ((y+8)*(w+2)+1+x) :=
    (line_eval us ((uy.ev (by decide)).add (.lit 8 (by decide)) (by omega)) (by omega) (by omega)).add (vx.ev (by decide)) (by omega)
  have low : Low 6 s u := done.low.trans (part.low.le (by decide))
  have flatw : y*(w*8) = 8*(y*w) := by rw [← Nat.mul_assoc];omega
  obtain ⟨o,st,m⟩ := unpack_exec u inp 0 (lineQ (q 6+8)+q 7) at_ (c+(y*w+x)) ((y+8)*(w+2)+1+x)
    (((Eval.zero (s := u)).add (Eval.mul (.lit 8 (by decide)) pos (by omega)) (by omega)).now.to (by omega))
    (fun v k => (mulN (EvN.lit 64 (by decide)) (at_ok v y x (low.trans (k.low (by decide))) (uy.stable k (by decide))
      (Val.stable vx k (by decide)) hy hx) (by omega)).to (by omega))
    (by rw [mu];omega) (by rw [zu];omega)
  have eq : expanded (word (u.bufs.get 1) ((y+8)*(w+2)+1+x)) = loadV (life (64*w) g) (8*((b+y)*w+x)) := by
    have l := h (y+8) (by omega) (by omega) (x+1) (by omega)
    have e : atW u 1 ((y+8)*(w+2)+1+x) = atW s 1 (0+(y+8)*(w+2)+(x+1)) := by
      unfold atW; rw [mu]; congr 1; omega
    change expanded (atW u 1 _) = _
    have at_ : wrapAt (64*w) b (y+8) = b+y := wrap_row (by omega)
    rw [e,l,folded,at_]; simpa [pad,show x ≠ w by omega] using packed_life bin (b+y) x (by omega) hx
  refine ⟨o.trans part.ok,st.low (by decide),?_⟩
  apply Span.copy _ m
  rw [show 8*c+y*(w*8)+x*8 = 8*(c+(y*w+x)) by omega]
  apply span_eight _ _ _ _ (by rw [zu];omega)
  intro l hl; rw [eq]; refine (Vector.getElem_ofFn ..).trans ?_
  change word _ (8*((b+y)*w+x)+l) = word _ _; congr 1; rw [Nat.add_mul];omega

#print axioms band_gens
#print axioms band_out
end LeanNative.Life
