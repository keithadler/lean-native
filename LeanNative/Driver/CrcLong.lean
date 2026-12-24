import LeanNative.Driver.CrcTail
import LeanNative.Driver.CrcFar

/-!
# `longKernel`: 16 vectors for long inputs

Four groups of four vectors hold the digests `d0` to `d3`. `Groups b n s` says that folding them together over 256 bytes
each gives the CRC state after `n` bytes. A step folds every group over 1024 bytes; `join4` gives `Inv` back, and the
rest of the proof is that of `tailKernel`.
-/

namespace LeanNative.CrcFold
open Loop
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

/-! ## Digests -/

/-- 256 bytes further. -/
def far (x : B) := advance 2048 x
theorem far_xor (x y : B) : far (x ^^^ y) = far x ^^^ far y := advance_linear _ _ _
theorem far_far (x : B) : advance (8*1024) x = far (far (far (far x))) := by
  unfold far; rw [← plus,← plus,← plus]
/-- The 256 bytes at `n`. -/
def part (b : ByteArray) (n : Nat) := digest (chunk b n) 16
theorem pref_part (b : ByteArray) (n : Nat) : pref b (n+256) = far (pref b n) ^^^ part b n := by
  have z : seed (chunk b n) 0 = chunk b n := by
    funext i; simp [seed,show emb 0 = 0 by rfl]
  unfold part; rw [← z,dig_scan _ _ _ _ (by decide)]
  unfold pref; rw [scan_add,scan_linear _ 256 (scan _ n _)]; rfl

def joined (d0 d1 d2 d3 : B) := far (far (far d0 ^^^ d1) ^^^ d2) ^^^ d3
theorem joined_first (b : ByteArray) (n : Nat) :
    joined (pref b n) (part b n) (part b (n+256)) (part b (n+512)) = pref b (n+768) := by
  unfold joined
  rw [← pref_part,← pref_part b (n+256),← pref_part b (n+512)]
theorem joined_next (b : ByteArray) (n : Nat) (d0 d1 d2 d3 : B) (h : joined d0 d1 d2 d3 = pref b n) :
    joined (part b n ^^^ advance (8*1024) d0) (part b (n+256) ^^^ advance (8*1024) d1)
      (part b (n+512) ^^^ advance (8*1024) d2) (part b (n+768) ^^^ advance (8*1024) d3) = pref b (n+1024) := by
  rw [pref_part b (n+768),pref_part b (n+512),pref_part b (n+256),pref_part b n,← h]
  simp only [joined,far_far,far_xor]
  ac_rfl

/-! ## Groups of four vectors -/

def Grp (s : St) (a : Nat) (d : B) := ∃ t, Four (reg s a) (reg s (a+1)) (reg s (a+2)) (reg s (a+3)) t ∧ digest t 16 = d
/-- The parts of the state which a vector statement leaves alone. -/
def Keep (s t : St) := t.ok = s.ok ∧ t.used = s.used ∧ ∀ k, scalar t k = scalar s k
theorem Keep.trans {s t u : St} (h : Keep s t) (g : Keep t u) : Keep s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun k => (g.2.2 k).trans (h.2.2 k)⟩
theorem grp_of {s t : St} {a : Nat} {d : B} (h : Grp s a d) (e : ∀ j, j < 4 → reg t (a+j) = reg s (a+j)) : Grp t a d := by
  unfold Grp; rw [show reg t a = reg s a from e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]; exact h

theorem ex_at (s : St) (i k : Nat) : ((at_ i k).eval s.vars).toNat = ((scalar s i).toNat + k) % (2^64) := by
  change (scalar s i + BitVec.ofNat 64 k).toNat = _
  simp [BitVec.toNat_add]
theorem ex_far (s : St) (x y : V) : (foldFar x y).eval s.vars = foldVec 1024 (x.eval s.vars) (y.eval s.vars) := by
  rw [← ex_fold]; unfold foldFar foldV; rw [← far_low,← far_high]
theorem ex_vload (b : ByteArray) (s : St) (j : Nat) (o : Q) :
    (Stmt.vload 8 .i64 j (.inp 0) o).exec (inp b) s = readV b s j (o.eval s.vars).toNat := ex_load b s j o

/-- The state after four loads. -/
def loaded (b : ByteArray) (s : St) (o a : Nat) :=
  readV b (readV b (readV b (readV b s a o) (a+1) (o+64)) (a+2) (o+128)) (a+3) (o+192)
theorem load4_eq (b : ByteArray) (s : St) (i r a n : Nat) (h : (scalar s i).toNat + r = n) (hn : n+256 < 2^64) :
    (load4 i r a).exec (inp b) s = loaded b s n a := by
  have e (k : Nat) (hk : k < 256) : ((scalar s i).toNat + (r+k)) % 2^64 = n+k := by
    rw [← Nat.add_assoc,h]; exact Nat.mod_eq_of_lt (by omega)
  have e0 : ((scalar s i).toNat + r) % 2^64 = n := by rw [h]; exact Nat.mod_eq_of_lt (by omega)
  simp only [load4,block,show List.range 4 = [0,1,2,3] by rfl,List.map,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,
    ex_vload,ex_at,readV,sc_emit,sc_need,Nat.mul_zero,Nat.add_zero,Nat.mul_one,e0,
    e 64 (by decide),e (64*2) (by decide),e (64*3) (by decide)]
  rfl
theorem loaded_reg (b : ByteArray) (s : St) (o a k : Nat) (h : k < a ∨ a+4 ≤ k) : reg (loaded b s o a) k = reg s k := by
  simp only [loaded,readV,reg_emit,reg_need,show ¬k=a by omega,show ¬k=a+1 by omega,show ¬k=a+2 by omega,
    show ¬k=a+3 by omega,ite_false]
theorem loaded_keep (b : ByteArray) (s : St) (o a : Nat) (h : o+256 ≤ b.size) : Keep s (loaded b s o a) := by
  refine ⟨?_,rfl,fun k => by simp only [loaded,readV,sc_emit,sc_need]⟩
  simp only [loaded,readV,ok_emit,ok_need,show o+64 ≤ b.size by omega,show o+64+64 ≤ b.size by omega,
    show o+128+64 ≤ b.size by omega,show o+192+64 ≤ b.size by omega,decide_true,Bool.and_true]
theorem loaded_vals (b : ByteArray) (s : St) (o a : Nat) :
    reg (loaded b s o a) a = loadVec b o ∧ reg (loaded b s o a) (a+1) = loadVec b (o+64) ∧
    reg (loaded b s o a) (a+2) = loadVec b (o+128) ∧ reg (loaded b s o a) (a+3) = loadVec b (o+192) := by
  simp [loaded,readV,reg_emit,reg_need]
theorem four_chunk (b : ByteArray) (o : Nat) :
    Four (loadVec b o) (loadVec b (o+64)) (loadVec b (o+128)) (loadVec b (o+192)) (chunk b o) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro i hi; rw [pl]; simp only [chunk]
    congr 1; funext j; congr 1; omega
theorem loaded_grp (b : ByteArray) (s : St) (o a : Nat) : Grp (loaded b s o a) a (part b o) := by
  obtain ⟨h0,h1,h2,h3⟩ := loaded_vals b s o a
  unfold Grp; rw [h0,h1,h2,h3]; exact ⟨_,four_chunk b o,rfl⟩

theorem four_mix (d : Nat) {x y z w x' y' z' w' : Vec} {a a' : Stream} (h : Four x y z w a) (h' : Four x' y' z' w' a') :
    Four (foldVec d x x') (foldVec d y y') (foldVec d z z') (foldVec d w w') (mix d a a') := by
  obtain ⟨hx,hy,hz,hw⟩ := h
  obtain ⟨hx',hy',hz',hw'⟩ := h'
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro i hi; rw [pf]; simp only [mix,hx i hi,hy i hi,hz i hi,hw i hi,hx' i hi,hy' i hi,hz' i hi,hw' i hi]

/-- The state after the vectors from `a` on are folded over `d` bytes onto those from `e` on, into `a`. -/
def foldedTo (d : Nat) (s : St) (a e : Nat) :=
  let f := fun j => foldVec d (reg s (a+j)) (reg s (e+j))
  emit (emit (emit (emit s a (f 0)) (a+1) (f 1)) (a+2) (f 2)) (a+3) (f 3)
theorem folded_reg (d : Nat) (s : St) (a e k : Nat) (h : k < a ∨ a+4 ≤ k) : reg (foldedTo d s a e) k = reg s k := by
  simp only [foldedTo,reg_emit,show ¬k=a by omega,show ¬k=a+1 by omega,show ¬k=a+2 by omega,
    show ¬k=a+3 by omega,ite_false]
theorem folded_keep (d : Nat) (s : St) (a e : Nat) : Keep s (foldedTo d s a e) :=
  ⟨rfl,rfl,fun k => by simp only [foldedTo,sc_emit]⟩
theorem folded_grp {d : Nat} (cd : Cert d) (s : St) (a e : Nat) (x y : B) (h : Grp s a x) (g : Grp s e y) :
    Grp (foldedTo d s a e) a (y ^^^ advance (8*d) x) := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := g
  refine ⟨mix d t u,?_,dig_mix t u cd 16⟩
  simpa [foldedTo,reg_emit] using four_mix d ht hu

theorem far4_eq (b : ByteArray) (s : St) (r a n : Nat) (ha : a = 0 ∨ 8 ≤ a) (h : (scalar s 1).toNat + r = n)
    (hn : n+256 < 2^64) : (far4 r a).exec (inp b) s = foldedTo 1024 (loaded b s n 4) a 4 := by
  unfold far4; rw [Stmt.exec,load4_eq b s 1 r 4 n h hn]
  generalize loaded b s n 4 = t
  simp only [block,show List.range 4 = [0,1,2,3] by rfl,List.map,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,
    ex_set,ex_far,ex_v,reg_emit,foldedTo,Nat.add_zero]
  simp [show ¬a+1=a by omega,show ¬4=a by omega,show ¬5=a by omega,show ¬6=a by omega,show ¬7=a by omega,
    show ¬5=a+1 by omega,show ¬6=a+1 by omega,show ¬7=a+1 by omega,show ¬6=a+2 by omega,show ¬7=a+2 by omega,
    show ¬4=a+1 by omega,show ¬4=a+2 by omega,show ¬5=a+2 by omega]
theorem join4_eq (b : ByteArray) (s : St) (a : Nat) (ha : 8 ≤ a) : (join4 a).exec (inp b) s = foldedTo 256 s 0 a := by
  simp only [join4,block,show List.range 4 = [0,1,2,3] by rfl,List.map,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,
    ex_set,ex_fold,ex_v,reg_emit,foldedTo,Nat.add_zero,Nat.zero_add]
  simp [show ¬a=0 by omega,show ¬a+1=0 by omega,show ¬a+1=1 by omega,show ¬a+2=0 by omega,show ¬a+2=1 by omega,
    show ¬a+2=2 by omega,show ¬a+3=0 by omega,show ¬a+3=1 by omega,show ¬a+3=2 by omega]

/-! ## One step of 1024 bytes -/

def Groups (b : ByteArray) (n : Nat) (s : St) := s.ok = true ∧ s.used = 0 ∧ scalar s 0 = BitVec.ofNat 64 b.size ∧
  ∃ d0 d1 d2 d3, Grp s 0 d0 ∧ Grp s 8 d1 ∧ Grp s 12 d2 ∧ Grp s 16 d3 ∧ joined d0 d1 d2 d3 = pref b n

theorem far4_ok (b : ByteArray) (s : St) (r a n : Nat) (d : B) (ha : a = 0 ∨ 8 ≤ a) (h : (scalar s 1).toNat + r = n)
    (hn : n+256 ≤ b.size) (hb : b.size < 2^63) (g : Grp s a d) : let t := (far4 r a).exec (inp b) s
    Keep s t ∧ Grp t a (part b n ^^^ advance (8*1024) d) ∧
    ∀ k, (k < 4 ∨ 8 ≤ k) → (k < a ∨ a+4 ≤ k) → reg t k = reg s k := by
  dsimp only
  rw [far4_eq b s r a n ha h (by omega)]
  refine ⟨(loaded_keep b s n 4 hn).trans (folded_keep ..),folded_grp cert1024 _ _ _ _ _ ?_ (loaded_grp b s n 4),?_⟩
  · exact grp_of g fun j hj => loaded_reg _ _ _ _ _ (by omega)
  · intro k h1 h2; rw [folded_reg _ _ _ _ _ h2,loaded_reg _ _ _ _ _ (by omega)]

theorem step_ok (b : ByteArray) (n : Nat) (s : St) (h : Groups b n s) (h1 : (scalar s 1).toNat = n)
    (hn : n+1024 ≤ b.size) (hb : b.size < 2^63) :
    Groups b (n+1024) (longStep.exec (inp b) s) ∧ scalar (longStep.exec (inp b) s) 5 = scalar s 5 := by
  obtain ⟨ho,hu,hs,d0,d1,d2,d3,g0,g1,g2,g3,hd⟩ := h
  unfold longStep; rw [Stmt.exec,Stmt.exec,Stmt.exec]
  obtain ⟨k0,e0,r0⟩ := far4_ok b s 0 0 n d0 (.inl rfl) h1 (by omega) hb g0
  generalize (far4 0 0).exec (inp b) s = s0 at *
  obtain ⟨k1,e1,r1⟩ := far4_ok b s0 256 8 (n+256) d1 (.inr (by decide)) (by rw [k0.2.2,h1]) (by omega) hb
    (grp_of g1 fun j hj => r0 _ (by omega) (by omega))
  generalize (far4 256 8).exec (inp b) s0 = s1 at *
  obtain ⟨k2,e2,r2⟩ := far4_ok b s1 512 12 (n+512) d2 (.inr (by decide)) (by rw [k1.2.2,k0.2.2,h1]) (by omega) hb
    (grp_of (grp_of g2 fun j hj => r0 _ (by omega) (by omega)) fun j hj => r1 _ (by omega) (by omega))
  generalize (far4 512 12).exec (inp b) s1 = s2 at *
  obtain ⟨k3,e3,r3⟩ := far4_ok b s2 768 16 (n+768) d3 (.inr (by decide)) (by rw [k2.2.2,k1.2.2,k0.2.2,h1]) (by omega) hb
    (grp_of (grp_of (grp_of g3 fun j hj => r0 _ (by omega) (by omega)) fun j hj => r1 _ (by omega) (by omega))
      fun j hj => r2 _ (by omega) (by omega))
  generalize (far4 768 16).exec (inp b) s2 = s3 at *
  have k := ((k0.trans k1).trans k2).trans k3
  refine ⟨⟨k.1.trans ho,k.2.1.trans hu,(k.2.2 0).trans hs,_,_,_,_,?_,?_,?_,e3,joined_next b n _ _ _ _ hd⟩,k.2.2 5⟩
  · exact grp_of (grp_of (grp_of e0 fun j hj => r1 _ (by omega) (by omega)) fun j hj => r2 _ (by omega) (by omega))
      fun j hj => r3 _ (by omega) (by omega)
  · exact grp_of (grp_of e1 fun j hj => r2 _ (by omega) (by omega)) fun j hj => r3 _ (by omega) (by omega)
  · exact grp_of e2 fun j hj => r3 _ (by omega) (by omega)

theorem groups_put {b n s} (h : Groups b n s) (j : Nat) (hj : j ≠ 0) (x : W) : Groups b n (put s j x) := by
  simp only [Groups,Grp,sc_put,reg_put,op_put,up_put,Ne.symm hj,ite_false]; exact h
def longRound (b : ByteArray) (i : Nat) (s : St) := longStep.exec (inp b) (put s 1 (BitVec.ofNat 64 i))
theorem steps_ok (b : ByteArray) (hb : b.size < 2^63) (x : W) (m n : Nat) (s : St) (h : Groups b n s)
    (h5 : scalar s 5 = x) (hn : n+1024*m ≤ b.size) :
    Groups b (n+1024*m) (loop (longRound b) 1024 m n s) ∧ scalar (loop (longRound b) 1024 m n s) 5 = x := by
  induction m generalizing n s with
  | zero => exact ⟨h,h5⟩
  | succ m ih =>
    rw [loop,show n+1024*(m+1) = n+1024+1024*m by omega]
    have r := step_ok b n _ (groups_put h 1 (by decide) (BitVec.ofNat 64 n))
      (by rw [sc_put]; simp; omega) (by omega) hb
    exact ih _ _ r.1 (r.2.trans (by rw [sc_put]; exact h5)) (by omega)

/-! ## One block -/

theorem first_ok (b : ByteArray) (n : Nat) (s : St) (h : Inv b n s) (h5 : (scalar s 5).toNat = n)
    (hn : n+768 ≤ b.size) (hb : b.size < 2^63) :
    let t := (load4 5 512 16).exec (inp b) ((load4 5 256 12).exec (inp b) ((load4 5 0 8).exec (inp b) s))
    Groups b (n+768) t ∧ scalar t 5 = scalar s 5 := by
  obtain ⟨ho,hu,hs,g0⟩ := h
  dsimp only
  rw [load4_eq b s 5 0 8 n h5 (by omega)]
  have k0 := loaded_keep b s n 8 (by omega)
  have r0 := loaded_reg b s n 8
  have e0 := loaded_grp b s n 8
  generalize loaded b s n 8 = s0 at *
  rw [load4_eq b s0 5 256 12 (n+256) (by rw [k0.2.2,h5]) (by omega)]
  have k1 := loaded_keep b s0 (n+256) 12 (by omega)
  have r1 := loaded_reg b s0 (n+256) 12
  have e1 := loaded_grp b s0 (n+256) 12
  generalize loaded b s0 (n+256) 12 = s1 at *
  rw [load4_eq b s1 5 512 16 (n+512) (by rw [k1.2.2,k0.2.2,h5]) (by omega)]
  have k2 := loaded_keep b s1 (n+512) 16 (by omega)
  have r2 := loaded_reg b s1 (n+512) 16
  have e2 := loaded_grp b s1 (n+512) 16
  generalize loaded b s1 (n+512) 16 = s2 at *
  have k := (k0.trans k1).trans k2
  refine ⟨⟨k.1.trans ho,k.2.1.trans hu,(k.2.2 0).trans hs,_,_,_,_,?_,?_,?_,e2,joined_first b n⟩,k.2.2 5⟩
  · exact grp_of (grp_of (grp_of g0 fun j hj => r0 _ (by omega)) fun j hj => r1 _ (by omega)) fun j hj => r2 _ (by omega)
  · exact grp_of (grp_of e0 fun j hj => r1 _ (by omega)) fun j hj => r2 _ (by omega)
  · exact grp_of e1 fun j hj => r2 _ (by omega)

theorem last_ok (b : ByteArray) (n : Nat) (s : St) (h : Groups b n s) :
    Inv b n ((join4 16).exec (inp b) ((join4 12).exec (inp b) ((join4 8).exec (inp b) s))) := by
  obtain ⟨ho,hu,hs,d0,d1,d2,d3,g0,g1,g2,g3,hd⟩ := h
  rw [join4_eq b _ 8 (by decide),join4_eq b _ 12 (by decide),join4_eq b _ 16 (by decide)]
  have r (t : St) (e k : Nat) (hk : 8 ≤ k) := folded_reg 256 t 0 e k (.inr (by omega))
  have k := ((folded_keep 256 s 0 8).trans (folded_keep 256 _ 0 12)).trans (folded_keep 256 _ 0 16)
  have f1 := folded_grp cert256 s 0 8 _ _ g0 g1
  have f2 := folded_grp cert256 _ 0 12 _ _ f1 (grp_of g2 fun j _ => r s 8 _ (by omega))
  have f3 := folded_grp cert256 _ 0 16 _ _ f2
    (grp_of (grp_of g3 fun j _ => r s 8 _ (by omega)) fun j _ => r _ 12 _ (by omega))
  refine ⟨k.1.trans ho,k.2.1.trans hu,(k.2.2 0).trans hs,?_⟩
  obtain ⟨t,ht,e⟩ := f3
  refine ⟨t,ht,e.trans ?_⟩
  rw [← hd]; unfold joined; change d3 ^^^ far (d2 ^^^ far (d1 ^^^ far d0)) = _
  rw [BitVec.xor_comm d1,BitVec.xor_comm d2,BitVec.xor_comm d3]

theorem steps_for (b : ByteArray) (hb : b.size < 2^63) (m n : Nat) (s : St) (g : Groups b n s) (lo hi : Q)
    (hlo : (lo.eval s.vars).toNat = n) (hhi : (hi.eval s.vars).toNat = n+1024*m) (hm : n+1024*m ≤ b.size) :
    Groups b (n+1024*m) ((Stmt.for_ 1 lo hi (c 1024) longStep).exec (inp b) s) := by
  rw [Stmt.exec,hlo,hhi,ex_c,Nat.mod_eq_of_lt (show 1024 < 2^64 by decide)]
  have hz : s.need (decide (1024 ≠ 0 ∧ n+1024*m+1024 ≤ 2^64)) = s := by
    simp [St.need,show n+1024*m+1024 ≤ 2^64 by omega]
  have g' : Groups b n (s.need (decide (1024 ≠ 0 ∧ n+1024*m+1024 ≤ 2^64))) := by rw [hz]; exact g
  have t : trip n (n+1024*m) 1024 = m := by simp [trip]; omega
  rw [t]
  exact groups_put (steps_ok b hb _ m n _ g' rfl hm).1 1 (by decide) _

theorem block_ok (b : ByteArray) (n : Nat) (s : St) (h : Inv b n s) (h5 : scalar s 5 = BitVec.ofNat 64 n)
    (hn : n+longBlock ≤ b.size) (hb : b.size < 2^63) : Inv b (n+longBlock) (longBody.exec (inp b) s) := by
  have size : longBlock = 768+1024*1023 := by decide
  have e : n+longBlock = n+768+1024*1023 := by omega
  have n5 : (scalar s 5).toNat = n := by rw [h5,BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨g,g5⟩ := first_ok b n s h n5 (by omega) hb
  unfold longBody; rw [Stmt.exec,Stmt.exec,Stmt.exec,Stmt.exec,Stmt.exec,Stmt.exec]
  refine last_ok b _ _ ?_
  generalize (load4 5 512 16).exec (inp b) ((load4 5 256 12).exec (inp b) ((load4 5 0 8).exec (inp b) s)) = t at g g5 ⊢
  have lo : ((at_ 5 768).eval t.vars).toNat = n+768 := by
    rw [ex_at,g5,n5]; exact Nat.mod_eq_of_lt (by omega)
  have hi : ((at_ 5 longBlock).eval t.vars).toNat = n+768+1024*1023 := by
    rw [ex_at,g5,n5,e]; exact Nat.mod_eq_of_lt (by omega)
  rw [e] at hn ⊢
  exact steps_for b hb 1023 _ _ g _ _ lo hi hn

/-! ## All blocks, and the rest as before -/

theorem inv_put5 {b n s} (h : Inv b n s) (x : W) : Inv b n (put s 5 x) := by
  simp only [Inv,sc_put,reg_put,op_put,up_put]; simpa [Inv] using h
def blockRound (b : ByteArray) (body : Stmt) (i : Nat) (s : St) := body.exec (inp b) (put s 5 (BitVec.ofNat 64 i))
/-- A loop of blocks, for any size of the block: the kernel must not compute with the numeral. -/
theorem blocks_ok (b : ByteArray) (body : Stmt) (l : Nat)
    (step : ∀ n s, Inv b n s → scalar s 5 = BitVec.ofNat 64 n → n+l ≤ b.size → Inv b (n+l) (body.exec (inp b) s))
    (m n : Nat) (s : St) (h : Inv b n s) (hn : n+l*m ≤ b.size) : Inv b (n+l*m) (loop (blockRound b body) l m n s) := by
  induction m generalizing n s with
  | zero => exact h
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (l*m),← Nat.add_assoc] at hn ⊢
    rw [loop]
    exact ih _ _ (step n _ (inv_put5 h _) (by rw [sc_put]; rfl) (Nat.le_trans (Nat.le_add_right _ _) hn)) hn
theorem blocks_for (b : ByteArray) (body : Stmt) (l m : Nat) (hl : 0 < l) (hl' : l < 2^63) (hb : b.size < 2^63)
    (step : ∀ n s, Inv b n s → scalar s 5 = BitVec.ofNat 64 n → n+l ≤ b.size → Inv b (n+l) (body.exec (inp b) s))
    (s : St) (h : Inv b 256 s) (e : Q) (he : (e.eval s.vars).toNat = 256+l*m) (hm : 256+l*m ≤ b.size) :
    Inv b (256+l*m) ((Stmt.for_ 5 (c 256) e (c l) body).exec (inp b) s) := by
  rw [Stmt.exec,he,ex_c,ex_c,Nat.mod_eq_of_lt (show 256 < 2^64 by decide),Nat.mod_eq_of_lt (show l < 2^64 by omega)]
  have hz : s.need (decide (l ≠ 0 ∧ 256+l*m+l ≤ 2^64)) = s := by
    simp [St.need,show 256+l*m+l ≤ 2^64 by omega,show l ≠ 0 by omega]
  have h' : Inv b 256 (s.need (decide (l ≠ 0 ∧ 256+l*m+l ≤ 2^64))) := by rw [hz]; exact h
  have t : trip 256 (256+l*m) l = m := by
    unfold trip
    rw [ite_eq_right (by omega),show 256+l*m-256+l-1 = (l-1)+l*m by omega,Nat.add_mul_div_left _ _ hl,
      Nat.div_eq_of_lt (by omega),Nat.zero_add]
  rw [t]
  exact inv_put5 (blocks_ok b body l step m 256 _ h' hm) _

def middle (b : ByteArray) := b.size - (b.size-256)%1048320
theorem mid_eval (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) (s : St)
    (h : scalar s 0 = BitVec.ofNat 64 b.size) : (longBytes.eval s.vars).toNat = middle b := by
  change (scalar s 0 - (scalar s 0 - 256#64) % 1048320#64).toNat = _
  have lt : b.size < 2^64 := by omega
  have e : (BitVec.ofNat 64 b.size - 256#64).toNat = b.size-256 := by
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega
  rw [h,BitVec.toNat_sub,BitVec.toNat_umod,e,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (show 1048320 < 2^64 by decide)]
  unfold middle; omega

theorem long_inv (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) (s : St) (h : Inv b 256 s) :
    Inv b (middle b) ((Stmt.for_ 5 (c 256) longBytes (c longBlock) longBody).exec (inp b) s) := by
  have e : middle b = 256+longBlock*((b.size-256)/1048320) := by unfold middle longBlock; omega
  have m := mid_eval b hn hb s h.2.2.1
  have le : middle b ≤ b.size := Nat.sub_le _ _
  rw [e] at m le ⊢
  exact blocks_for b longBody longBlock _ (by unfold longBlock; omega) (by unfold longBlock; omega) hb
    (fun n t i j k => block_ok b n t i j k hb) s h longBytes m le

theorem rest_inv (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) (s : St) (h : Inv b (middle b) s) :
    Inv b (boundary b) ((Stmt.for_ 1 longBytes fullBytes (c 256) body).exec (inp b) s) := by
  rw [Stmt.exec,mid_eval b hn hb s h.2.2.1,(bounds_eval b hb s h.2.2.1).1,ex_c,Nat.mod_eq_of_lt (show 256 < 2^64 by decide)]
  have le : boundary b ≤ b.size := Nat.sub_le _ _
  have hz : s.need (decide (256 ≠ 0 ∧ boundary b+256 ≤ 2^64)) = s := by
    simp [St.need,show boundary b+256 ≤ 2^64 by omega]
  have h' : Inv b (middle b) (s.need (decide (256 ≠ 0 ∧ boundary b+256 ≤ 2^64))) := by rw [hz]; exact h
  have t : middle b+256*trip (middle b) (boundary b) 256 = boundary b := by simp [trip,middle,boundary]; omega
  have r := loop_inv b hb (trip (middle b) (boundary b) 256) _ _ h' (by omega)
  rw [t] at r; exact inv_put r _

theorem long_body : longPlain.body = .seq setup (.seq (.for_ 5 (c 256) longBytes (c longBlock) longBody)
    (.seq (.for_ 1 longBytes fullBytes (c 256) body) (.seq finish (.for_ 1 fullBytes (q 0) (c 1) tailByte)))) := rfl
theorem long_start (b : ByteArray) : longPlain.start [.bytes b] = start b := rfl
/-- The parts in order; without it the kernel unfolds the whole run to compare the two sides. -/
theorem long_run (b : ByteArray) : longPlain.run [.bytes b] =
    (Stmt.for_ 1 fullBytes (q 0) (c 1) tailByte).exec (inp b) (finish.exec (inp b)
      ((Stmt.for_ 1 longBytes fullBytes (c 256) body).exec (inp b)
        ((Stmt.for_ 5 (c 256) longBytes (c longBlock) longBody).exec (inp b) (setup.exec (inp b) (start b))))) := by
  rw [K.run,long_body,long_start,Stmt.exec.eq_2,Stmt.exec.eq_2,Stmt.exec.eq_2,Stmt.exec.eq_2]; rfl
theorem long_denote (b : ByteArray) : longPlain.denote [.bytes b] = output (longPlain.run [.bytes b]) := by
  unfold K.denote; generalize longPlain.run [.bytes b] = s; rfl

theorem long_sized (b : ByteArray) (hb : b.size < 2^64) :
    Sized longPlain.inputs (inputBuf [.bytes b]) (longPlain.start [.bytes b]) := by
  have e : longPlain.inputs = [0] := by decide +kernel
  intro j hj
  rw [e] at hj
  obtain rfl := List.mem_singleton.mp hj
  change (BitVec.ofNat 64 b.size).toNat = b.size
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb

theorem crcLong_correct (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) :
    longKernel.denote [.bytes b] = .word .i32 (run b).toBitVec ∧ longKernel.inBounds [.bytes b] = true ∧
    longKernel.used [.bytes b] = 0 := by
  obtain ⟨e1,e2,e3⟩ := longPlain.ahead_eq Loop.eightSteps (long_sized b (Nat.lt_of_lt_of_le hb (by decide)))
  unfold longKernel; rw [e1,e2,e3]
  have m := rest_inv b hn hb _ (long_inv b hn hb _ (setup_inv b hn))
  have r := tail_correct b hb _ (finish_ok _ _ _ m)
  rw [← long_run] at r
  rw [long_denote,K.inBounds,K.used]
  exact ⟨output_ok _ _ r,r.1,r.2.1⟩
#print axioms crcLong_correct
end LeanNative.CrcFold
