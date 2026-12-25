import LeanNative.Driver.LifeParK
import LeanNative.Driver.LifeBandCorrect

/-! One round of the bands on threads. -/

namespace LeanNative.Life
open Loop KRules

/-- `n = 64 w` cells a row, `H` rows in a slice. -/
structure Slab (w H : Nat) : Prop where
  low : 32 ≤ w
  lim : 64*w < 2^31
  area : H*w = 8192
  div : H ∣ 64*w
  fits : 2*((H+16)*(w+2)) ≤ slabAt
variable {s t : St} {w H k : Nat} {g : ByteArray}

theorem Slab.pos (a : Slab w H) : 0 < H := by
  have e := a.area; rcases Nat.eq_zero_or_pos H with h | h
  · subst h; omega
  · exact h
theorem Slab.few (a : Slab w H) : H ≤ 256 := by
  have e := a.area; have l := Nat.mul_le_mul_left H a.low; omega

theorem rows_div (a : Slab w H) {y : BitVec 64} (e : y.toNat = 64*w) : (BitVec.ofNat 64 sliceBytes/y).toNat = H := by
  have p := a.area; have lo := a.low
  rw [BitVec.toNat_udiv,e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide)]
  rw [show sliceBytes = H*(64*w) by rw [Nat.mul_left_comm,p];rfl]
  exact Nat.mul_div_cancel _ (by omega)
theorem rows_eval {j : Nat} (a : Slab w H) (size : Fine j s (q 0) (64*w)) : Fine j s rowsQ H := by
  exact fun t l => rows_div a (size t l)

theorem slab_line (a : Slab w H) {r : Nat} (h : r < H+16) : r*(w+2)+(w+2) ≤ 12288 := by
  have := line_le h (w+2); have f := a.fits; unfold slabAt at f; omega

set_option maxHeartbeats 1500000 in
theorem slab_pack (inp : Nat → ByteArray) (a : Slab w H) (ok : s.ok = true) (size : Val s 0 (64*w)) (vk : Val s 4 k)
    (hk : k*H+H ≤ 64*w) (sz : (inp 1).size = 64*cells w) (room : (s.bufs.get 1).size = roomBytes) :
    Put s (slabPack.exec inp s) 6 1 0 ((H+16)*(w+2)) (flat (w+2) (fun r => pad w (packed w (inp 1) (wrapAt (64*w) (k*H) r)))) := by
  have wl := a.low; have l := a.lim; have hf := a.few
  have cap := a.fits
  rw [show slabAt = 24576 from rfl] at cap; rw [show roomBytes = 262144 from rfl] at room
  have cl : 64*w*w < 2^57 := by
    have b := Nat.mul_le_mul (show 64*w ≤ 2^31 by omega) (show w ≤ 2^25 by omega); omega
  unfold cells at sz
  have six : Fine 6 s (16 : Q) 16 := .num 16 (by decide)
  have tall : Fine 6 s (rowsQ+16) (H+16) := (rows_eval a (size.fine (by decide))).add six (by omega)
  have r := put_rows (s := s) (j := 6) (inp := inp) (lo := 0) (hi := rowsQ+16) (a := 0) (z := H+16)
    (body := block [.for_ 7 0 wQ 1 (pack (wrapQ (q 4*rowsQ)*wQ+q 7) (lineQ (q 6)+q 7)),haloQ 0 (lineQ (q 6)) wQ])
    1 0 (w+2) (fun r => pad w (packed w (inp 1) (wrapAt (64*w) (k*H) r))) rfl
    (tall.now) (by omega) ok ?_
  · simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero,Nat.zero_add] at r; exact r
  intro r t _ hr done ar vr
  have st := ar.size 1
  have ts := done.low.val size (by decide)
  have tk := done.low.val vk (by decide)
  have wr : wrapAt (64*w) (k*H) r < 64*w := by
    unfold wrapAt; repeat' split
    all_goals omega
  have e1 := line_le wr w; have e2 := slab_line a hr
  let u := (Stmt.for_ 7 0 wQ 1 (pack (wrapQ (q 4*rowsQ)*wQ+q 7) (lineQ (q 6)+q 7))).exec inp t
  have row : Put t u 7 1 (0+r*(w+2)+1) w (packed w (inp 1) (wrapAt (64*w) (k*H) r)) := by
    have r' := put_loop (s := t) (j := 7) (inp := inp) (lo := 0) (hi := wQ) (st := 1) (a := 0) (z := w) (d := 1)
      (body := pack (wrapQ (q 4*rowsQ)*wQ+q 7) (lineQ (q 6)+q 7)) 1 (0+r*(w+2)+1) 1 (packed w (inp 1) (wrapAt (64*w) (k*H) r))
      rfl (dimensions ts).now rfl (by decide) (by omega) done.ok ?_
    · rwa [trip_to,Nat.sub_zero,Nat.mul_one] at r'
    intro x v hx part ar' vx
    simp only [Nat.zero_add,Nat.mul_one] at hx vx
    have sv := (ar'.size 1).trans st
    have vs := part.low.val ts (by decide)
    have vr' := part.low.val vr (by decide)
    have vk' := part.low.val tk (by decide)
    have X := Val.ev vx (by decide); have Y := vr'.ev (by decide)
    have B : Fine 7 v (q 4*rowsQ) (k*H) := (vk'.fine (by decide)).mul (rows_eval a (vs.fine (by decide))) (by omega)
    have W : Eval v (wrapQ (q 4*rowsQ)) (wrapAt (64*w) (k*H) r) :=
      (wrap_eval l (vs.fine (by decide)) B (vr'.fine (by decide)) (by omega) (by omega) (by omega)).ev (by decide)
    have idx : Eval v (wrapQ (q 4*rowsQ)*wQ+q 7) (wrapAt (64*w) (k*H) r*w+x) := (W.mul (dimensions vs) (by omega)).add X (by omega)
    have pos : Eval v (lineQ (q 6)+q 7) (r*(w+2)+1+x) := (line_eval vs Y (by omega) (by omega)).add X (by omega)
    obtain ⟨o,st',m⟩ := pack_exec v inp _ _ (wrapAt (64*w) (k*H) r*w+x) (r*(w+2)+1+x)
      ((mulN (EvN.lit 64 (by decide)) idx.now (by omega)).to (by omega))
      (fun t h => (mulN (EvN.lit 8 (by decide)) (pos t h) (by omega)).to (by omega)) (by omega) (by omega)
    refine ⟨o.trans part.ok,st'.low (by decide),?_⟩
    apply Span.copy _ m
    rw [show 0+r*(w+2)+1+x*1 = r*(w+2)+1+x by omega]
    refine (span_one v 1 _ _ (by omega)).congr ?_
    intro i hi; obtain rfl : i=0 := by omega
    simp [packed]
  have su : (u.bufs.get 1).size = (s.bufs.get 1).size := (exec_size ..).trans st
  have us := row.low.val ts (by decide)
  exact row.halo6 (fun _ _ => rfl) (line_eval us ((row.low.val vr (by decide)).ev (by decide)) (by omega) (by omega))
    (dimensions us) (by omega) (by omega) (by omega)

set_option maxHeartbeats 1500000 in
theorem slab_keep {f : Nat → Nat → W} (inp : Nat → ByteArray) (a : Slab w H) (ok : s.ok = true) (size : Val s 0 (64*w))
    (room : (s.bufs.get 1).size = roomBytes) (h : Lines s 0 w 8 (H+8) f) :
    Put s (slabKeep.exec inp s) 6 1 slabAt (H*w) (flat w (fun y => f (y+8))) := by
  have wl := a.low; have l := a.lim; have hf := a.few; have area := a.area
  have cap := a.fits
  rw [show slabAt = 24576 from rfl] at cap; rw [show roomBytes = 262144 from rfl] at room
  have r := put_rows (s := s) (j := 6) (inp := inp) (lo := 0) (hi := rowsQ) (a := 0) (z := H)
    (body := .for_ 7 0 wQ 1 (copyQ (8*(lineQ (q 6+8)+q 7)) (8*(lit slabAt+(q 6*wQ+q 7)))))
    1 slabAt w (fun y => f (y+8)) rfl (rows_eval a (size.fine (j := 6) (by decide))).now (by omega) ok ?_
  · simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero,Nat.zero_add] at r; exact r
  intro r t _ hr done ar vr
  rw [Nat.sub_zero,Nat.zero_mul,Nat.add_zero] at done
  have st := ar.size 1
  have ts := done.low.val size (by decide)
  have e1 := slab_line a (show r+8 < H+16 by omega); have e2 := line_le hr w
  have r' := put_loop (s := t) (j := 7) (inp := inp) (lo := 0) (hi := wQ) (st := 1) (a := 0) (z := w) (d := 1)
    (body := copyQ (8*(lineQ (q 6+8)+q 7)) (8*(lit slabAt+(q 6*wQ+q 7)))) 1 (slabAt+r*w) 1 (f (r+8))
    rfl (dimensions ts).now rfl (by decide) (by omega) done.ok ?_
  · rw [trip_to,Nat.sub_zero,Nat.mul_one] at r'; exact ⟨r'.ok,r'.low.le (by decide),r'.span⟩
  intro x v hx part ar' vx
  simp only [Nat.zero_add,Nat.mul_one] at hx vx
  have sv := (ar'.size 1).trans st
  have vs := part.low.val ts (by decide)
  have vr' := part.low.val vr (by decide)
  have X := Val.ev vx (by decide); have R := vr'.ev (by decide)
  have A : Eval v (lineQ (q 6+8)+q 7) ((r+8)*(w+2)+1+x) :=
    (line_eval vs (R.add (.lit 8 (by decide)) (by omega)) (by omega) (by omega)).add X (by omega)
  have B : Eval v (lit slabAt+(q 6*wQ+q 7)) (slabAt+(r*w+x)) :=
    (Eval.lit slabAt (by decide)).add ((R.mul (dimensions vs) (by omega)).add X (by omega)) (by unfold slabAt;omega)
  have cs : slabAt = 24576 := rfl
  obtain ⟨o,st',m⟩ := copy_exec v inp _ _ ((r+8)*(w+2)+1+x) (slabAt+(r*w+x))
    ⟨fun t h => ((EvN.lit 8 (by decide)) |> (mulN · (A t h) (by omega))).to (by omega),by omega⟩
    ⟨fun t h => ((EvN.lit 8 (by decide)) |> (mulN · (B t h) (by omega))).to (by omega),by omega⟩
  refine ⟨o.trans part.ok,st'.low (by decide),?_⟩
  rw [show slabAt+r*w+x*1 = slabAt+(r*w+x) by omega]
  refine m.congr ?_
  intro i hi; obtain rfl : i=0 := by omega
  have e := h (r+8) (by omega) (by omega) (x+1) (by omega)
  rw [part.span.outside _ (by omega),done.span.outside _ (by omega),show (r+8)*(w+2)+1+x = 0+(r+8)*(w+2)+(x+1) by omega,e]
  simp [pad,show x ≠ w by omega]

set_option maxHeartbeats 1500000 in
/-- The part of a round in its room: the packed rows of the band, eight generations later. -/
theorem slab_room (inp : Nat → ByteArray) (a : Slab w H) (ok : s.ok = true) (size : Val s 0 (64*w)) (vk : Val s 4 k)
    (hk : k*H+H ≤ 64*w) (sz : (inp 1).size = 64*cells w) (room : (s.bufs.get 1).size = roomBytes) :
    let t := slabRoom.exec inp s
    t.ok = true ∧ ∀ y x, y < H → x < w → atW t 1 (slabAt+(y*w+x)) = passes w (inp 1) 8 (k*H+y) x := by
  have wl := a.low; have l := a.lim; have hf := a.few; have hp := a.pos
  have cap := a.fits
  have rb : roomBytes = 262144 := rfl
  have cs : slabAt = 24576 := rfl
  have p := slab_pack inp a ok size vk hk sz room
  let u := slabPack.exec inp s
  have su : (u.bufs.get 1).size = roomBytes := (exec_size ..).trans room
  have us := p.low.val size (by decide)
  obtain ⟨ok',low,ls,_⟩ := band_gens inp (s := u) (H := H) (hq := rowsQ) (folded w (inp 1) (k*H)) p.ok us
    (rows_eval a (us.fine (by decide))) (by omega) (by omega) (by omega)
    (fun j r h1 h2 => later_folded (inp 1) j (by omega) h1 (by omega)) (lines_of p.span.inside)
  let v := (bandGens rowsQ).exec inp u
  have o := slab_keep inp (s := v) a ok' (low.val us (by decide)) ((exec_size ..).trans su) ls
  refine ⟨o.ok,?_⟩
  intro y x hy hx
  have e := line_le hy w
  refine (o.span.inside _ (by omega)).trans ?_
  rw [flat_at hx,folded,wrap_row (by omega)]

/-! ## The cells over the packed words -/

set_option maxRecDepth 4096 in
theorem one_exec (inp : Nat → ByteArray) {i p : Nat} (sl : Fine 6 s sliceQ (p*8)) (vi : Val s 6 i) (hi : i < 8192)
    (lim : (s.bufs.get 0).size < 2^63) (fit : p+65536 ≤ (s.bufs.get 0).size/8) :
    let t := slabOne.exec inp s
    t.ok = s.ok ∧ Stable s t ∧ t.bufs = (storeV s 0 (p+8*i) (expanded (atW s 0 (p+57337+i)))).bufs := by
  let x := atW s 0 (p+57337+i)
  let a := s.setVar (.i64,21) x
  let t := a.setVar (.vec 8 .i64,82) (shiftE.eval a.vars)
  have st : Stable s t := by
    intro j hj; unfold t a; rw [setVar_ne _ _ (by simp)]
    exact setVar_ne s _ (by simp; omega)
  have v : expandE.eval t.vars = expanded x := by
    apply Vector.ext; intro j hj
    rw [expand_eval t.vars ⟨j,hj⟩]
    have et : (VExp.var 82 : V).eval t.vars = shiftE.eval a.vars := setVar_same ..
    have ea : (q 21).eval a.vars = x := setVar_same ..
    rw [et,shift_eval a.vars ⟨j,hj⟩,ea]; symm; unfold expanded; apply Vector.getElem_ofFn
  have I : Eval s (q 6) i := vi.ev (by decide)
  have S : Eval s sliceQ (p*8) := sl.ev (by decide)
  have ha : EvN s.vars (.bin .add sliceQ (.bin .add (.lit (BitVec.ofNat 64 (roomAt+8*slabAt))) (8*q 6))) ((p+57337+i)*8) := by
    have b : EvN s.vars (.lit (BitVec.ofNat 64 (roomAt+8*slabAt))) 458696 := rfl
    exact (S.now.add (b.add (mulN (EvN.lit 8 (by decide)) I.now (by omega)) (by omega)) (by omega)).to (by omega)
  have ho : EvN t.vars (.bin .add sliceQ (64*q 6)) ((p+8*i)*8) :=
    ((S t st).add (mulN (EvN.lit 64 (by decide)) (I t st) (by omega)) (by omega)).to (by omega)
  let post := fun u : St => u.ok = s.ok ∧ Stable s u ∧ u.bufs = (storeV s 0 (p+8*i) (expanded x)).bufs
  change post ((Stmt.vstore 8 .i64 0 (.bin .add sliceQ (64*q 6)) expandE).exec inp
    ((Stmt.vset 8 .i64 82 shiftE).exec inp ((Stmt.load .i64 21 (.priv 0)
      (.bin .add sliceQ (.bin .add (.lit (BitVec.ofNat 64 (roomAt+8*slabAt))) (8*q 6)))).exec inp s)))
  rw [exec_load (i := p+57337+i) ha (by change (p+57337+i)*8+8 ≤ (s.bufs.get 0).size; omega)]
  change post ((Stmt.vstore 8 .i64 0 (.bin .add sliceQ (64*q 6)) expandE).exec inp t)
  rw [vstore_exec ho (by change p+8*i+8 ≤ (s.bufs.get 0).size/8;omega),v]; exact ⟨rfl,st,rfl⟩

theorem slab_out (inp : Nat → ByteArray) {p : Nat} {o : ByteArray} (ok : s.ok = true) (sl : Fine 6 s sliceQ (p*8))
    (lim : (s.bufs.get 0).size < 2^63) (fit : p+65536 ≤ (s.bufs.get 0).size/8)
    (h : ∀ i, i < 8192 → expanded (atW s 0 (p+57337+i)) = loadV o (p+8*i)) :
    Put s (slabOut.exec inp s) 6 0 p 65536 (fun j => word o (p+j)) := by
  have r := put_loop (s := s) (j := 6) (inp := inp) (lo := 0) (hi := lit 8192) (st := 1) (a := 0) (z := 8192) (d := 1)
    (body := slabOne) 0 p 8 (fun j => word o (p+j)) rfl (EvN.lit 8192 (by decide)) rfl (by decide) (by decide) ok ?_
  · rwa [trip_to] at r
  intro i t hi done ar vi
  simp only [Nat.zero_add,Nat.mul_one] at hi vi
  have st := ar.size 0
  obtain ⟨o1,s1,m⟩ := one_exec inp (sl.next done.low) vi hi (by rw [st];exact lim) (by rw [st];exact fit)
  refine ⟨o1.trans done.ok,s1.low (by decide),?_⟩
  apply Span.copy _ m
  rw [show p+8*i = p+i*8 by omega]
  apply span_eight _ _ _ _ (by rw [st];omega)
  intro l hl
  rw [done.span.outside _ (by omega),h i hi]
  refine (Vector.getElem_ofFn ..).trans ?_
  change word o (p+8*i+l) = word o (p+(i*8+l)); congr 1; omega

/-! ## A whole round -/

theorem read_same {b d : ByteArray} {n o : Nat} (h : ∀ i, o ≤ i → i < o+n → getB b i = getB d i) : readLE b o n = readLE d o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => rw [readLE,readLE,h o (by omega) (by omega),ih (fun i h1 h2 => h i (by omega) (by omega))]

/-- `n` bytes from `a` on, as a buffer of their own. -/
def cutOut (n : Nat) (b : ByteArray) (a : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin n => getB b (a+i.val)⟩
theorem cutOut_size (n : Nat) (b : ByteArray) (a : Nat) : (cutOut n b a).size = n := Array.size_ofFn
theorem cutOut_get (n : Nat) (b : ByteArray) (a i : Nat) (h : i < n) : getB b (a+i) = getB (cutOut n b a) i := by
  have l : i < (cutOut n b a).size := by rw [cutOut_size];exact h
  refine Eq.trans ?_ (dite_eq_left l).symm
  exact (Array.getElem_ofFn (f := fun i : Fin n => getB b (a+i.val)) (i := i) l).symm

theorem slice_eval {env : Env} (h : env.get (.i64,4) = BitVec.ofNat 64 k) (sl : (k+1)*sliceBytes < 2^63) :
    (sliceQ.eval env).toNat = k*sliceBytes := slice_mul h sl

theorem index_lt (h : (k+1)*sliceBytes < 2^63) : k < 2^64 := by
  rw [show sliceBytes = 524288 from rfl] at h; omega
theorem room_in {c : Nat} (h : (k+1)*sliceBytes ≤ c) : k*sliceBytes+roomAt+roomBytes ≤ c := by
  rw [show sliceBytes = 524288 from rfl] at *; rw [show roomAt = 262088 from rfl,show roomBytes = 262144 from rfl]; omega
theorem words_room {c : Nat} (h : k*524288+524288 ≤ c) : k*65536+65536 ≤ c/8 := by
  rw [Nat.le_div_iff_mul_le (by decide),Nat.add_mul,Nat.mul_assoc]; exact h

theorem slab_emb (idx : Val t 4 k) (sz : (k+1)*sliceBytes ≤ (t.bufs.get 0).size) (lim : (t.bufs.get 0).size < 2^63) (ok : t.ok = true) :
    Emb k (t.bufs.get 0) {t with bufs := t.bufs.put 1 (cutOut roomBytes (t.bufs.get 0) (k*sliceBytes+roomAt))} t := by
  have f := room_in sz
  refine ⟨rfl,ok,?_,by omega,?_⟩
  · apply BitVec.eq_of_toNat_eq
    have e : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (index_lt (Nat.lt_of_le_of_lt sz lim))
    exact Eq.trans idx e.symm
  · change Room _ _ (Bufs.get (Bufs.put t.bufs 1 _) 1) _
    rw [Bufs.get_put_same]
    exact ⟨cutOut_size ..,rfl,f,fun i hi => cutOut_get _ _ _ _ hi,fun _ _ => rfl⟩

set_option maxHeartbeats 1500000 in
theorem slab_round (inp : Nat → ByteArray) (a : Slab w H) (ok : t.ok = true) (size : Val t 0 (64*w)) (vk : Val t 4 k)
    (hk : k*H+H ≤ 64*w) (bin : Binary (64*w) (inp 1)) (sz : (t.bufs.get 0).size = 64*cells w) (lim : 64*cells w < 2^63) :
    let u := slabs.elem.exec inp t
    u.ok = true ∧ ∀ x, atW u 0 x = if k*65536 ≤ x ∧ x < k*65536+65536 then word (life (64*w) (inp 1)) x else atW t 0 x := by
  have area := a.area; have wl := a.low
  have en : (k+1)*sliceBytes ≤ 64*cells w := by
    have e := Nat.mul_le_mul_right (64*w) (show (k+1)*H ≤ 64*w by rw [Nat.succ_mul];exact hk)
    rw [Nat.mul_assoc,show H*(64*w) = sliceBytes by rw [Nat.mul_left_comm,area];rfl] at e
    refine Nat.le_trans e (Nat.le_of_eq ?_)
    unfold cells; rw [Nat.mul_left_comm (64*w) 64 w]
  have E := slab_emb vk (by rw [sz];exact en) (by rw [sz];exact lim) ok
  let s : St := {t with bufs := t.bufs.put 1 (cutOut roomBytes (t.bufs.get 0) (k*sliceBytes+roomAt))}
  have r := slab_room inp (s := s) a ok size vk hk (bin.1.trans (Nat.mul_left_comm ..)) E.room.size
  have E' := housed_exec inp slabRoom room_fits E r.1
  let v := (housed slabRoom).exec inp t
  have sb : sliceBytes = 524288 := rfl
  have ra : roomAt = 262088 := rfl
  have rb : roomBytes = 262144 := rfl
  have cs : slabAt = 24576 := rfl
  have en' : k*524288+524288 ≤ 64*cells w := by rw [Nat.succ_mul] at en; exact en
  have room0 : k*65536+65536 ≤ 64*cells w/8 := words_room en'
  have ks' : (k+1)*sliceBytes = k*524288+524288 := Nat.succ_mul ..
  have ks : k*sliceBytes = k*524288 := rfl
  have vz : (v.bufs.get 0).size = 64*cells w := (exec_size ..).trans sz
  have at_ : ∀ j, j < 32768 → atW v 0 (k*65536+32761+j) = atW (slabRoom.exec inp s) 1 j := by
    intro j hj
    change BitVec.ofNat 64 (readLE _ ((k*65536+32761+j)*8) 8) = BitVec.ofNat 64 (readLE _ (j*8) 8)
    rw [show (k*65536+32761+j)*8 = k*sliceBytes+roomAt+j*8 by omega,E'.room.read (by omega)]
  have sl : Fine 6 v sliceQ (k*65536*8) := by
    intro z l
    have e4 : (z.vars.get (.i64,4)) = BitVec.ofNat 64 k := by
      refine (l 4 (by decide)).trans ?_
      change v.vars.get (.i64,4) = _
      rw [show v.vars = _ from E'.vars]; exact E'.idx
    have m := slice_eval (k := k) e4 (by omega)
    exact Eq.trans m (by omega)
  have o := slab_out inp (s := v) (p := k*65536) (o := life (64*w) (inp 1)) E'.ok sl (by rw [vz];exact lim)
    (by rw [vz];exact room0) (by
      intro i hi
      have hx : i%w < w := Nat.mod_lt _ (by omega)
      have hy : i/w < H := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [area];exact hi)
      have e : i/w*w+i%w = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i w
      have b := r.2 (i/w) (i%w) hy hx
      rw [e] at b
      rw [show k*65536+57337+i = k*65536+32761+(slabAt+i) by omega,at_ _ (by omega),b,packed_life bin _ _ (by omega) hx]
      congr 1
      have : k*H*w = k*8192 := by rw [Nat.mul_assoc,area]
      rw [Nat.add_mul,this]; omega)
  refine ⟨o.ok,?_⟩
  intro x
  change atW (slabOut.exec inp v) 0 x = _
  by_cases c : k*65536 ≤ x ∧ x < k*65536+65536
  · rw [ite_eq_left c]
    have := o.span.inside (x-k*65536) (by omega)
    rw [Nat.add_sub_of_le c.1] at this; exact this
  · rw [ite_eq_right c,o.span.outside x (by omega)]
    change BitVec.ofNat 64 (readLE _ (x*8) 8) = BitVec.ofNat 64 (readLE _ (x*8) 8)
    rw [read_same (fun i h1 h2 => E'.room.outside i (by omega))]

#print axioms slab_round
end LeanNative.Life
