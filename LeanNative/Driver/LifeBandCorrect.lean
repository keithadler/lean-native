import LeanNative.Driver.LifeBandGens

/-! The band kernel on one core computes `life`. -/

namespace LeanNative.Life
open Loop KRules

theorem Put.halo6 {s t : St} {p r n : Nat} {f : Nat → W} {inp : Nat → ByteArray} (h : Put s t 7 1 (p+r+1) n f)
    {base row len : Q} (bp : Eval t base (p*8)) (br : Eval t row (r+1)) (bn : Eval t len n) (hn : 0 < n)
    (room : p+r+(n+2) ≤ (t.bufs.get 1).size/8) (lim : (t.bufs.get 1).size < 2^64) :
    Put s ((haloQ base row len).exec inp t) 6 1 (p+r) (n+2) (pad n f) := h.halo bp br bn hn room lim (by decide)

variable {s t : St} {w p n : Nat} {f : Grid} {g : ByteArray}

/-- Rows from a run of rows, and back. -/
theorem lines_of (h : Has s 1 p (n*(w+2)) (flat (w+2) (fun y => pad w (f y)))) : Lines s p w 0 n f := by
  intro r _ h2 i hx
  have b := line_le h2 (w+2)
  rw [Nat.add_assoc,h _ (by omega),flat_at hx]

def tall128 (w : Nat) := (128+16)*(w+2)
structure Wide (w : Nat) : Prop where
  low : 32 ≤ w
  lim : 64*w < 2^31
theorem Wide.room (g : Wide w) : 64*w*(w+2) < 2^58 ∧ tall128 w < 2^34 ∧ 64*w*w < 2^57 := by
  have l := g.lim
  have a := Nat.mul_le_mul (show 64*w ≤ 2^31 by omega) (show w+2 ≤ 2^26 by omega)
  have b := Nat.mul_le_mul (show 64*w ≤ 2^31 by omega) (show w ≤ 2^25 by omega)
  unfold tall128; omega

theorem Wide.out (g : Wide w) : 64*(64*w*w) < 2^62 := by
  have l := g.lim
  have a := Nat.mul_le_mul (show 64*w ≤ 2^31-1 by omega) (show 64*w ≤ 2^31-1 by omega)
  rw [Nat.mul_left_comm (64*w) 64 w] at a; omega

theorem high_eval (j : Nat) (s : St) : Fine j s highQ 128 := .lit 128 (by decide)
theorem base_eval (g : Wide w) (size : Val s 0 (64*w)) : Fine 5 s baseQ (2*tall128 w) := by
  have r := g.room; have l := g.lim
  exact (Fine.num 2 (by decide)).mul (tall_eval size (high_eval 5 s) (by decide) (by omega) (by change tall128 w < _;omega)) (by change 2*tall128 w < _;omega)

set_option maxHeartbeats 1500000 in
theorem band_pack (inp : Nat → ByteArray) (wide : Wide w) (ok : s.ok = true) (size : Val s 0 (64*w))
    (sz : (inp 1).size = 64*cells w) (room : (s.bufs.get 1).size = 8*(2*tall128 w+64*w*(w+2))) :
    Put s (bandPack.exec inp s) 6 1 (2*tall128 w) (64*w*(w+2)) (flat (w+2) (fun y => pad w (packed w (inp 1) y))) := by
  have r0 := wide.room; have l := wide.lim; have wl := wide.low
  unfold cells at sz
  have r := put_rows (s := s) (j := 6) (inp := inp) (lo := 0) (hi := q 0) (a := 0) (z := 64*w)
    (body := block [.for_ 7 0 wQ 1 (pack (q 6*wQ+q 7) (baseQ+(lineQ (q 6)+q 7))),haloQ (8*baseQ) (lineQ (q 6)) wQ])
    1 (2*tall128 w) (w+2) (fun y => pad w (packed w (inp 1) y)) rfl size (by omega) ok ?_
  · simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero,Nat.zero_add] at r; exact r
  intro y t _ hy done ar vy
  have st := ar.size 1
  have ts := done.low.val size (by decide)
  have e1 := line_le hy w; have e2 := line_le hy (w+2)
  let u := (Stmt.for_ 7 0 wQ 1 (pack (q 6*wQ+q 7) (baseQ+(lineQ (q 6)+q 7)))).exec inp t
  have row : Put t u 7 1 (2*tall128 w+y*(w+2)+1) w (packed w (inp 1) y) := by
    have r := put_loop (s := t) (j := 7) (inp := inp) (lo := 0) (hi := wQ) (st := 1) (a := 0) (z := w) (d := 1)
      (body := pack (q 6*wQ+q 7) (baseQ+(lineQ (q 6)+q 7))) 1 (2*tall128 w+y*(w+2)+1) 1 (packed w (inp 1) y)
      rfl (dimensions ts).now rfl (by decide) (by omega) done.ok ?_
    · rwa [trip_to,Nat.sub_zero,Nat.mul_one] at r
    intro x v hx part ar' vx
    simp only [Nat.zero_add,Nat.mul_one] at hx vx
    have sv := (ar'.size 1).trans st
    have vs := part.low.val ts (by decide)
    have vy' := part.low.val vy (by decide)
    have X := Val.ev vx (by decide); have Y := vy'.ev (by decide)
    have idx : Eval v (q 6*wQ+q 7) (y*w+x) := (Y.mul (dimensions vs) (by omega)).add X (by omega)
    have pos : Eval v (baseQ+(lineQ (q 6)+q 7)) (2*tall128 w+(y*(w+2)+1+x)) :=
      ((base_eval wide vs).ev (by decide)).add ((line_eval vs Y (by omega) (by omega)).add X (by omega)) (by omega)
    obtain ⟨o,st',m⟩ := pack_exec v inp _ _ (y*w+x) (2*tall128 w+(y*(w+2)+1+x))
      ((mulN (EvN.lit 64 (by decide)) idx.now (by omega)).to (by omega))
      (fun t h => (mulN (EvN.lit 8 (by decide)) (pos t h) (by omega)).to (by omega)) (by omega) (by omega)
    refine ⟨o.trans part.ok,st'.low (by decide),?_⟩
    apply Span.copy _ m
    rw [show 2*tall128 w+y*(w+2)+1+x*1 = 2*tall128 w+(y*(w+2)+1+x) by omega]
    refine (span_one v 1 _ _ (by omega)).congr ?_
    intro i hi; obtain rfl : i=0 := by omega
    simp [packed]
  have su : (u.bufs.get 1).size = (s.bufs.get 1).size := (exec_size ..).trans st
  have us := row.low.val ts (by decide)
  exact row.halo6 (((Fine.num 8 (by decide)).mul (base_eval wide us) (by omega)).to (Nat.mul_comm ..) |>.ev (by decide))
    (line_eval us ((row.low.val vy (by decide)).ev (by decide)) (by omega) (by omega)) (dimensions us) (by omega)
    (by omega) (by omega)

def rowsFrom (w k : Nat) := if 64*w < k*128+128 then 64*w-128 else k*128
theorem from_eval {k : Nat} (wide : Wide w) (size : Val s 0 (64*w)) (vk : Val s 4 (k*128)) (hk : k*128 < 64*w) :
    Fine 5 s fromQ (rowsFrom w k) := by
  have l := wide.lim; have := wide.low
  have N := size.fine (j := 5) (by decide); have B := vk.fine (j := 5) (by decide)
  exact Fine.pick N (B.add (high_eval 5 s) (by omega)) (N.sub (high_eval 5 s) (by omega)) B

theorem cmp_ult {env : Env} {a b : Q} {p n : Nat} (ha : EvN env a p) (hb : EvN env b n) :
    truth ((Exp.cmp .ult a b).eval env) = decide (p < n) := by
  change truth (BitVec.ofBool ((a.eval env).ult (b.eval env))) = _
  have r : ∀ c, truth (BitVec.ofBool c) = c := by intro c; cases c <;> rfl
  unfold EvN at ha hb; rw [r,BitVec.ult,ha,hb]
theorem wrap_eval {b r j : Nat} {e : Q} (l : 64*w < 2^31) (N : Fine j s (q 0) (64*w)) (B : Fine j s e b) (R : Fine j s (q 6) r)
    (hb : b < 2^31) (hr : r < 2^31) (hn : 8 ≤ 64*w) : Fine j s (wrapQ e) (wrapAt (64*w) b r) := by
  have S := B.add R (by omega)
  have E : Fine j s 8 8 := .num 8 (by decide)
  by_cases h : b+r < 8
  · unfold wrapAt wrapQ; rw [ite_eq_left h]
    intro u k
    have c := cmp_ult (S u k) (E u k)
    unfold EvN; rw [Exp.eval,c,decide_eq_true h,ite_eq_left rfl]
    exact (S.add N (by omega)).sub E (by omega) u k
  · have M := S.sub E (by omega)
    unfold wrapAt wrapQ; rw [ite_eq_right h]
    by_cases h' : b+r-8 < 64*w
    · rw [ite_eq_left h']; intro u k
      have c := cmp_ult (S u k) (E u k); have c' := cmp_ult (M u k) (N u k)
      unfold EvN; rw [Exp.eval,c,decide_eq_false h,ite_eq_right (by decide),Exp.eval,c',decide_eq_true h',ite_eq_left rfl]
      exact M u k
    · rw [ite_eq_right h']; intro u k
      have c := cmp_ult (S u k) (E u k); have c' := cmp_ult (M u k) (N u k)
      unfold EvN; rw [Exp.eval,c,decide_eq_false h,ite_eq_right (by decide),Exp.eval,c',decide_eq_false h',ite_eq_right (by decide)]
      exact M.sub N (by omega) u k

set_option maxHeartbeats 1500000 in
/-- The rows of a band, from the packed grid to the first buffer. -/
theorem band_copy (inp : Nat → ByteArray) {b : Nat} (wide : Wide w) (ok : s.ok = true) (size : Val s 0 (64*w))
    (from_ : Fine 5 s fromQ b) (hb : b+128 ≤ 64*w) (room : (s.bufs.get 1).size = 8*(2*tall128 w+64*w*(w+2)))
    (h : Lines s (2*tall128 w) w 0 (64*w) f) :
    Put s (bandCopy.exec inp s) 6 1 0 (tall128 w) (flat (w+2) (fun r => pad w (f (wrapAt (64*w) b r)))) := by
  have r0 := wide.room; have l := wide.lim; have wl := wide.low
  have r := put_rows (s := s) (j := 6) (inp := inp) (lo := 0) (hi := highQ+16) (a := 0) (z := 128+16)
    (body := .for_ 7 0 pitchQ 1 (copyQ (8*(baseQ+(wrapQ fromQ*pitchQ+q 7))) (8*(q 6*pitchQ+q 7))))
    1 0 (w+2) (fun r => pad w (f (wrapAt (64*w) b r))) rfl rfl (by omega) ok ?_
  · simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero,Nat.zero_add] at r; exact r
  intro r t _ hr done ar vr
  rw [Nat.sub_zero] at done
  have st := ar.size 1
  have ts := done.low.val size (by decide)
  have wr : wrapAt (64*w) b r < 64*w := by
    unfold wrapAt; repeat' split
    all_goals omega
  have e1 := line_le wr (w+2); have e2 := line_le hr (w+2)
  change _ ≤ tall128 w at e2
  have pt : Eval t pitchQ (w+2) := (dimensions ts).add (.lit 2 (by decide)) (by omega)
  have r := put_loop (s := t) (j := 7) (inp := inp) (lo := 0) (hi := pitchQ) (st := 1) (a := 0) (z := w+2) (d := 1)
    (body := copyQ (8*(baseQ+(wrapQ fromQ*pitchQ+q 7))) (8*(q 6*pitchQ+q 7))) 1 (0+r*(w+2)) 1 (pad w (f (wrapAt (64*w) b r)))
    rfl pt.now rfl (by decide) (by omega) done.ok ?_
  · rw [trip_to,Nat.sub_zero,Nat.mul_one] at r; exact ⟨r.ok,r.low.le (by decide),r.span⟩
  intro x v hx part ar' vx
  simp only [Nat.zero_add,Nat.mul_one] at hx vx
  have sv := (ar'.size 1).trans st
  have low : Low 5 s v := (done.low.le (by decide)).trans (part.low.le (by decide))
  have vs := low.val size (by decide)
  have vr' := part.low.val vr (by decide)
  have X := Val.ev vx (by decide); have R := vr'.ev (by decide)
  have P : Eval v pitchQ (w+2) := (dimensions vs).add (.lit 2 (by decide)) (by omega)
  have W : Eval v (wrapQ fromQ) (wrapAt (64*w) b r) :=
    (wrap_eval l (vs.fine (by decide)) ((from_.next low).le (by decide)) (vr'.fine (j := 7) (by decide)) (by omega) (by omega) (by omega)).ev (by decide)
  have A : Eval v (baseQ+(wrapQ fromQ*pitchQ+q 7)) (2*tall128 w+(wrapAt (64*w) b r*(w+2)+x)) :=
    ((base_eval wide vs).ev (by decide)).add ((W.mul P (by omega)).add X (by omega)) (by omega)
  have B : Eval v (q 6*pitchQ+q 7) (r*(w+2)+x) := (R.mul P (by omega)).add X (by omega)
  obtain ⟨o,st',m⟩ := copy_exec v inp _ _ (2*tall128 w+(wrapAt (64*w) b r*(w+2)+x)) (r*(w+2)+x)
    ⟨fun t h => ((EvN.lit 8 (by decide)) |> (mulN · (A t h) (by omega))).to (by omega),by omega⟩
    ⟨fun t h => ((EvN.lit 8 (by decide)) |> (mulN · (B t h) (by omega))).to (by omega),by omega⟩
  refine ⟨o.trans part.ok,st'.low (by decide),?_⟩
  rw [show 0+r*(w+2)+x*1 = r*(w+2)+x by omega]
  refine m.congr ?_
  intro i hi; obtain rfl : i=0 := by omega
  rw [part.span.outside _ (by omega),done.span.outside _ (by omega),← Nat.add_assoc,h _ (by omega) wr _ hx]
  simp

/-- Where the loop over the bands is after `k` rounds: the packed grid is intact, the first rows are written. -/
structure Banded (w : Nat) (g : ByteArray) (s : St) (k : Nat) (t : St) : Prop where
  ok : t.ok = true
  low : Low 4 s t
  grid : Lines t (2*tall128 w) w 0 (64*w) (packed w g)
  out : ∀ i, i < k*128*(w*8) → i < cells w*8 → atW t 0 i = word (life (64*w) g) i

theorem Put.above {s t : St} {j p n q m : Nat} {f h : Nat → W} (a : Put s t j 1 p n f) (b : Has s 1 q m h) (l : p+n ≤ q) :
    Has t 1 q m h := a.span.keep b (.inr l)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem band_round (inp : Nat → ByteArray) {k : Nat} (wide : Wide w) (bin : Binary (64*w) g)
    (room : (t.bufs.get 1).size = 8*(2*tall128 w+64*w*(w+2))) (osz : (t.bufs.get 0).size = 64*cells w)
    (size : Val t 0 (64*w)) (h : Banded w g s k t) (vk : Val t 4 (k*128)) (hk : k*128 < 64*w) :
    Banded w g s (k+1) (bandOne.exec inp t) := by
  have r0 := wide.room; have l := wide.lim; have wl := wide.low
  have o0 := wide.out
  have hb : rowsFrom w k+128 ≤ 64*w := by unfold rowsFrom; split <;> omega
  have from_ := from_eval wide size vk hk
  have a := band_copy inp (s := t) wide h.ok size from_ hb room h.grid
  let u := bandCopy.exec inp t
  have su : (u.bufs.get 1).size = (t.bufs.get 1).size := exec_size ..
  have us := a.low.val size (by decide)
  have fu := from_.next (a.low.le (by decide))
  have lines : Lines u 0 w 0 (128+16) (folded w g (rowsFrom w k) 0) := lines_of a.span.inside
  have T : tall128 w = (128+16)*(w+2) := rfl
  obtain ⟨ok,low,ls,same⟩ := band_gens inp (s := u) (H := 128) (hq := highQ) (folded w g (rowsFrom w k)) a.ok us
    (high_eval 5 u) (by omega) (by rw [su,room];omega) (by rw [su,room];omega)
    (fun j r h1 h2 => later_folded g j (by omega) h1 (by omega)) lines
  let v := (bandGens highQ).exec inp u
  have sv : (v.bufs.get 1).size = (t.bufs.get 1).size := (exec_size ..).trans su
  have sv0 : (v.bufs.get 0).size = 64*cells w := ((exec_size ..).trans (exec_size ..)).trans osz
  have vs := low.val us (by decide)
  have fv := fu.next low
  have q1 : rowsFrom w k*w+128*w ≤ 64*w*w := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hb
  have o := band_out inp (s := v) (H := 128) (hq := highQ) (b := rowsFrom w k) (c := rowsFrom w k*w)
    (at_ := (fromQ+q 6)*wQ+q 7) ok vs (high_eval 5 v) (by omega) bin hb (by rw [sv,room];omega) (by rw [sv,room];omega)
    (by rw [sv0];unfold cells;omega) (by rw [sv0];unfold cells;omega) (by
      intro x y i low' vy vi hy hi
      have e := line_le hy w
      have F := fv.next (low'.le (by decide)) |>.now
      have D := (dimensions (low'.val vs (by decide))).now
      refine EvN.to ((mulN (F.add vy (by omega)) D (by rw [Nat.add_mul];omega)).add vi (by rw [Nat.add_mul];omega)) ?_
      rw [Nat.add_mul];omega) ls
  let x := (bandOut highQ ((fromQ+q 6)*wQ+q 7)).exec inp v
  have mv : x.bufs.get 1 = v.bufs.get 1 := exec_bufs _ _ (show 1 ∉ [0] by decide) _
  have m0 : v.bufs.get 0 = t.bufs.get 0 := (exec_bufs _ _ (show 0 ∉ (bandGens highQ).writes by decide +kernel) _).trans
    (exec_bufs _ _ (show 0 ∉ bandCopy.writes by decide +kernel) _)
  change Banded w g s (k+1) x
  refine ⟨o.ok,h.low.trans ((a.low.le (by decide)).trans ((low.le (by decide)).trans (o.low.le (by decide)))),?_,?_⟩
  · intro r h1 h2 i hi
    have e : atW x 1 (2*tall128 w+r*(w+2)+i) = atW t 1 (2*tall128 w+r*(w+2)+i) := by
      have e1 : atW x 1 (2*tall128 w+r*(w+2)+i) = atW v 1 (2*tall128 w+r*(w+2)+i) := by unfold atW; rw [mv]
      exact e1.trans ((same _ (by omega)).trans (a.span.outside _ (by omega)))
    rw [e]; exact h.grid r h1 h2 i hi
  · intro i h1 h2
    have c1 : k*128*(w*8) = 8*(k*128*w) := by rw [← Nat.mul_assoc];omega
    have c2 : (k+1)*128*(w*8) = 8*(k*128*w+128*w) := by rw [← Nat.mul_assoc,Nat.add_mul k 1 128,Nat.add_mul];omega
    have c3 : 128*(w*8) = 8*(128*w) := by omega
    unfold cells at h2
    by_cases lo : i < 8*(rowsFrom w k*w)
    · rw [o.span.outside i (.inl lo)]
      have e : atW v 0 i = atW t 0 i := by unfold atW; rw [m0]
      rw [e]; refine h.out i ?_ h2
      have : rowsFrom w k ≤ k*128 := by unfold rowsFrom; split <;> omega
      have := Nat.mul_le_mul_right w this
      omega
    · have hi : i < 8*(rowsFrom w k*w)+128*(w*8) := by
        unfold rowsFrom at *; split at lo
        · rw [ite_eq_left (by assumption)]
          have : (64*w-128)*w+128*w = 64*w*w := by rw [← Nat.add_mul]; congr 1; omega
          omega
        · rw [ite_eq_right (by assumption)]; omega
      have := o.span.inside (i-8*(rowsFrom w k*w)) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this

def bandInner := Stmt.seq bandPack (.for_ 4 0 (q 0) highQ bandOne)
set_option maxHeartbeats 1500000 in
theorem band_inner (inp : Nat → ByteArray) (wide : Wide w) (bin : Binary (64*w) (inp 1)) (ok : s.ok = true) (size : Val s 0 (64*w))
    (room : (s.bufs.get 1).size = 8*(2*tall128 w+64*w*(w+2))) (osz : (s.bufs.get 0).size = 64*cells w) :
    let t := bandInner.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) (inp 1) := by
  have l := wide.lim; have wl := wide.low
  have a := band_pack inp wide ok size (bin.1.trans (Nat.mul_left_comm ..)) room
  let u := bandPack.exec inp s
  have su := exec_size inp bandPack s
  have r := for_rule (inp := inp) (x := 4) (s := u) (lo := 0) (hi := q 0) (step := highQ) (l := 0) (h := 64*w) (d := 128)
    (body := bandOne) (Banded w (inp 1) u) rfl (a.low.val size (by decide)) rfl (by decide) (by omega) a.ok ?_ ?_ ?_
  · let v := (Stmt.for_ 4 0 (q 0) highQ bandOne).exec inp u
    have sv : (v.bufs.get 0).size = 64*cells w := ((exec_size ..).trans (su 0)).trans osz
    refine finish (s := v) (t := v) (j := 4) ⟨r.1,.refl _ _,?_,fun _ _ => rfl⟩ sv bin
    intro i hi; rw [Nat.zero_add]
    refine r.2.out i ?_ hi
    have cnt : 64*w ≤ trip 0 (64*w) 128*128 := by unfold trip; split <;> omega
    have := Nat.mul_le_mul_right (w*8) cnt
    unfold cells at hi; rw [Nat.mul_assoc] at hi; omega
  · intro k t v h; exact ⟨h.ok,h.low.set v,h.grid,h.out⟩
  · refine ⟨a.ok,.refl _ _,lines_of a.span.inside,?_⟩
    intro i h; simp at h
  · intro k t hk h _ ar vk
    simp only [Nat.zero_add] at hk vk
    have r := band_round inp wide bin ((ar.size 1).trans ((su 1).trans room)) ((ar.size 0).trans ((su 0).trans osz))
      (h.low.val (a.low.val size (by decide)) (by decide)) h vk hk
    exact ⟨r.ok,r⟩

theorem band_body (inp : Nat → ByteArray) (wide : Wide w) (bin : Binary (64*w) (inp 1))
    (init : s.ok = true ∧ Val s 0 (64*w) ∧ Val s 2 0 ∧ (s.bufs.get 0).size = 64*cells w ∧ s.used = 0) :
    let t := bandBody.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) (inp 1) ∧ t.used = allocCost (8*(2*tall128 w+64*w*(w+2))) := by
  obtain ⟨ok,size,_,sz,used⟩ := init
  have r := wide.room; have l := wide.lim
  have total : EvN s.vars (8*(baseQ+q 0*pitchQ)) (8*(2*tall128 w+64*w*(w+2))) := by
    have N := size.fine (j := 5) (by decide)
    exact ((Fine.num 8 (by decide)).mul ((base_eval wide size).add (N.mul (N.words.add (.num 2 (by decide)) (by omega)) (by omega)) (by omega)) (by omega)).now
  let u := s.push 1 (8*(2*tall128 w+64*w*(w+2)))
  have o := band_inner inp (s := u) wide bin
    (by change s.ok && decide (8*(2*tall128 w+64*w*(w+2)) < 2^63) = true; rw [ok,decide_eq_true (show 8*(2*tall128 w+64*w*(w+2)) < 2^63 by omega)];rfl) size
    (by simp only [u,St.push,Bufs.get_put_same,size_zeros])
    (by simp only [u,St.push,Bufs.get_put_ne _ _ (by decide : 0 ≠ 1)];exact sz)
  have us : (bandInner.exec inp u).used = u.used := exec_used inp bandInner (by decide +kernel) u
  let post := fun r : St => r.ok = true ∧ r.bufs.get 0 = life (64*w) (inp 1) ∧ r.used = allocCost (8*(2*tall128 w+64*w*(w+2)))
  change post (bandBody.exec inp s)
  rw [bandBody,Stmt.exec]; unfold EvN at total; rw [total]
  let v := bandInner.exec inp u
  change v.ok = true ∧ (v.bufs.put 1 (s.bufs.get 1)).get 0 = _ ∧ v.used = _
  rw [Bufs.get_put_ne _ _ (by decide)]
  refine ⟨o.1,o.2,us.trans ?_⟩
  change s.used + _ = _; rw [used,Nat.zero_add]

#print axioms band_body
end LeanNative.Life
