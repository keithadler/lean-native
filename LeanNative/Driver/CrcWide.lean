import LeanNative.Driver.CrcTail

/-!
# `wideKernel`: two streams 8 KiB apart

Between the first 256 bytes and the loop of `tailKernel`, blocks of 16 KiB are folded by two streams of four vectors.
The first goes on from the bytes before the block (`Inv`), the second starts from zero in the middle of the block
(`Second`). One fold over 8 KiB joins them, and `Inv` holds again.
-/

namespace LeanNative.CrcFold
open Loop
set_option maxHeartbeats 4000000

/-! ## The fold over 8 KiB -/

theorem advance_mul (n m : Nat) (x : B) : advance (n*m) x = Nat.fold m (fun _ _ y => advance n y) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,plus,ih,Nat.fold_succ]

def powerFrom (n x : Nat) := Nat.fold n (fun _ _ x => (x >>> 1) ^^^ (if x%2=1 then 0x82f63b78 else 0)) x
theorem power_plus (n m x : Nat) : powerFrom (n+m) x = powerFrom m (powerFrom n x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc]; unfold powerFrom at *; rw [Nat.fold_succ,ih,Nat.fold_succ]
theorem power_mul (n m x : Nat) : powerFrom (n*m) x = Nat.fold m (fun _ _ y => powerFrom n y) x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,power_plus,ih,Nat.fold_succ]

theorem power_low : power (8*8192+63) <<< 32 = farLow := by
  have e : power (8*8192+63) = powerFrom 63 (Nat.fold 256 (fun _ _ y => powerFrom 256 y) 0x80000000) := by
    rw [← power_mul,← power_plus]; rfl
  rw [e]; decide +kernel
theorem power_high : power (8*8192-1) <<< 32 = farHigh := by
  have e : power (8*8192-1) = powerFrom 255 (Nat.fold 255 (fun _ _ y => powerFrom 256 y) 0x80000000) := by
    rw [← power_mul,← power_plus]; rfl
  rw [e]; decide +kernel

theorem cert8192 : Cert 8192 := by
  refine certify _ ?_
  unfold atBit
  rw [power_low,power_high,show 128+8*8192 = 256*256+128 by rfl,plus,plus,advance_mul,advance_mul]
  decide +kernel

/-! ## Streams -/

theorem mid_next (b : ByteArray) (o n : Nat) (a : Stream)
    (h : digest a 16 = emb (scan (fun j => get b (o+j)) n 0)) :
    digest (mix 256 a (chunk b (o+n))) 16 = emb (scan (fun j => get b (o+j)) (n+256) 0) := by
  have z : seed (chunk b (o+n)) 0 = chunk b (o+n) := by
    funext i; simp [seed,show emb 0 = 0 by rfl]
  rw [dig_mix _ _ cert256,h,← z,dig_scan _ _ _ _ (by decide),BitVec.xor_comm,scan_add,scan_linear _ 256 (scan _ n _)]
  simp only [Nat.add_assoc]

theorem streams_join (b : ByteArray) (n : Nat) (a a' : Stream) (h : digest a 16 = pref b (n+8192))
    (h' : digest a' 16 = emb (scan (fun j => get b (n+8192+j)) 8192 0)) :
    digest (mix 8192 a a') 16 = pref b (n+16384) := by
  rw [dig_mix _ _ cert8192,h,h',BitVec.xor_comm]
  unfold pref; rw [show n+16384 = n+8192+8192 by omega,scan_add _ (n+8192),scan_linear _ 8192 (scan _ (n+8192) _)]

theorem four_mix (d : Nat) {x y z w x' y' z' w' : Vec} {a a' : Stream} (h : Four x y z w a) (h' : Four x' y' z' w' a') :
    Four (foldVec d x x') (foldVec d y y') (foldVec d z z') (foldVec d w w') (mix d a a') := by
  obtain ⟨hx,hy,hz,hw⟩ := h
  obtain ⟨hx',hy',hz',hw'⟩ := h'
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro i hi; rw [pf]; simp only [mix,hx i hi,hy i hi,hz i hi,hw i hi,hx' i hi,hy' i hi,hz' i hi,hw' i hi]

def zeroV : Vec := Vector.replicate 8 0
theorem four_zero : Four zeroV zeroV zeroV zeroV (fun _ => 0) := by
  have z (i : Nat) (h : i < 4) : pair zeroV i h = 0 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide +kernel +revert
  exact ⟨fun i h => z i h,fun i h => z i h,fun i h => z i h,fun i h => z i h⟩

/-- The second stream after `n` bytes from `o` on. -/
def Second (b : ByteArray) (o n : Nat) (s : St) :=
  ∃ a, Four (reg s 8) (reg s 9) (reg s 10) (reg s 11) a ∧ digest a 16 = emb (scan (fun j => get b (o+j)) n 0)

/-! ## The inner loop -/

theorem ex_zero (s : St) : (spl 0).eval s.vars = zeroV := by simp only [spl,c,VExp.eval,Exp.eval]; rfl
theorem ex_foldC (s : St) (x y : V) :
    (foldC farLow farHigh x y).eval s.vars = foldVec 8192 (x.eval s.vars) (y.eval s.vars) := by
  rw [← ex_fold]; unfold foldC foldV; rw [← power_low,← power_high]

theorem body_keeps (b : ByteArray) (s : St) : let t := body.exec (inp b) s
    scalar t 1 = scalar s 1 ∧ scalar t 5 = scalar s 5 ∧
    reg t 8 = reg s 8 ∧ reg t 9 = reg s 9 ∧ reg t 10 = reg s 10 ∧ reg t 11 = reg s 11 := by
  simp only [body,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_load,ex_set,readV,reg_emit,reg_need,
    sc_emit,sc_need,Nat.reduceEqDiff,ite_false,and_self]

theorem far_ok (b : ByteArray) (n k : Nat) (s : St) (h : Inv b (n+k+256) s) (g : Second b (n+8192) k s)
    (h1 : (scalar s 1).toNat = n+k) (hk : k+256 ≤ 8192) (hn : n+16384 ≤ b.size) (hb : b.size < 2^63) :
    let t := farBody.exec (inp b) s
    Inv b (n+k+256) t ∧ Second b (n+8192) (k+256) t ∧ scalar t 5 = scalar s 5 := by
  obtain ⟨ho,hu,hs,a,ha,hd⟩ := h
  obtain ⟨a',ga,gd⟩ := g
  have e (j : Nat) (hj : j ≤ 8384) : (n+k+j) % 2^64 = n+k+j := Nat.mod_eq_of_lt (by omega)
  simp only [Inv,Second,farBody,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_load,ex_set,ex_fold,ex_v,ex_addr,
    readV,reg_emit,reg_need,sc_emit,sc_need,ok_emit,used_emit,ok_need,used_need,ho,hu,hs,h1,
    e 8192 (by decide),e 8256 (by decide),e 8320 (by decide),e 8384 (by decide),Nat.reduceEqDiff,ite_false,ite_true]
  refine ⟨⟨by simp; omega,trivial,trivial,a,ha,hd⟩,⟨_,?_,mid_next b (n+8192) k a' gd⟩,trivial⟩
  have r := next_four b (n+8192+k) a' _ _ _ _ ga
  simpa only [show n+8192+k+0 = n+k+8192 by omega,show n+8192+k+64 = n+k+8256 by omega,
    show n+8192+k+128 = n+k+8320 by omega,show n+8192+k+192 = n+k+8384 by omega] using r

def Both (b : ByteArray) (n k : Nat) (x : W) (s : St) :=
  Inv b (n+k) s ∧ Second b (n+8192) k s ∧ scalar s 5 = x
def pairRound (b : ByteArray) (i : Nat) (s : St) := (Stmt.seq body farBody).exec (inp b) (put s 1 (BitVec.ofNat 64 i))

theorem second_put {b o n s} (h : Second b o n s) (x : W) (j : Nat) : Second b o n (put s j x) := by
  simpa only [Second,reg_put] using h

theorem pair_ok (b : ByteArray) (n k : Nat) (x : W) (s : St) (h : Both b n k x s) (hk : k+256 ≤ 8192)
    (hn : n+16384 ≤ b.size) (hb : b.size < 2^63) : Both b n (k+256) x (pairRound b (n+k) s) := by
  obtain ⟨hi,hg,hx⟩ := h
  have one : (scalar (put s 1 (BitVec.ofNat 64 (n+k))) 1).toNat = n+k := by
    simp [sc_put,Nat.mod_eq_of_lt (show n+k < 2^64 by omega)]
  have r := body_inv b (n+k) _ (inv_put hi (BitVec.ofNat 64 (n+k))) one (by omega) hb
  obtain ⟨k1,k5,k8,k9,k10,k11⟩ := body_keeps b (put s 1 (BitVec.ofNat 64 (n+k)))
  have g : Second b (n+8192) k (body.exec (inp b) (put s 1 (BitVec.ofNat 64 (n+k)))) := by
    unfold Second; rw [k8,k9,k10,k11]; exact second_put hg _ 1
  obtain ⟨u,v,w⟩ := far_ok b n k _ r g (by rw [k1]; exact one) hk hn hb
  unfold pairRound; rw [Stmt.exec]
  refine ⟨u,v,w.trans (k5.trans ?_)⟩
  rw [sc_put]; exact hx

theorem pair_loop (b : ByteArray) (n : Nat) (x : W) (hn : n+16384 ≤ b.size) (hb : b.size < 2^63) (m k : Nat) (s : St)
    (h : Both b n k x s) (hk : k+256*m ≤ 8192) : Both b n (k+256*m) x (loop (pairRound b) 256 m (n+k) s) := by
  induction m generalizing k s with
  | zero => exact h
  | succ m ih =>
    rw [loop,show k+256*(m+1) = k+256+256*m by omega,Nat.add_assoc n k 256]
    exact ih (k+256) _ (pair_ok b n k x s h (by omega) hn hb) (by omega)

/-! ## One block -/

theorem clear_ok (b : ByteArray) (n : Nat) (s : St) (h : Inv b n s) :
    Both b n 0 (scalar s 5) (clear.exec (inp b) s) := by
  simp only [Both,Inv,Second,clear,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_set,ex_zero,
    reg_emit,sc_emit,ok_emit,used_emit,Nat.reduceEqDiff,ite_false,ite_true]
  exact ⟨h,⟨_,four_zero,by decide +kernel⟩,trivial⟩

theorem join_ok (b : ByteArray) (n : Nat) (x : W) (s : St) (h : Both b n 8192 x s) :
    Inv b (n+16384) (joinBody.exec (inp b) s) := by
  obtain ⟨⟨ho,hu,hs,a,ha,hd⟩,⟨a',ga,gd⟩,_⟩ := h
  simp only [Inv,joinBody,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_set,ex_foldC,ex_v,
    reg_emit,sc_emit,ok_emit,used_emit,ho,hu,hs,Nat.reduceEqDiff,ite_false,ite_true]
  exact ⟨trivial,trivial,trivial,_,four_mix 8192 ha ga,streams_join b n a a' hd gd⟩

theorem wide_ok (b : ByteArray) (n : Nat) (s : St) (h : Inv b n s) (h5 : scalar s 5 = BitVec.ofNat 64 n)
    (hn : n+16384 ≤ b.size) (hb : b.size < 2^63) : Inv b (n+16384) (wideBody.exec (inp b) s) := by
  have k := clear_ok b n s h
  rw [h5] at k
  unfold wideBody; rw [Stmt.exec,Stmt.exec]
  refine join_ok b n (BitVec.ofNat 64 n) _ ?_
  generalize clear.exec (inp b) s = t at k ⊢
  have lo : ((q 5).eval t.vars).toNat = n := by
    change (scalar t 5).toNat = n; rw [k.2.2,BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hi : ((Exp.bin .add (q 5) (c 8192)).eval t.vars).toNat = n+8192 := by
    change (scalar t 5 + BitVec.ofNat 64 8192).toNat = _
    rw [BitVec.toNat_add,k.2.2,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega
  have st : ((c 256).eval t.vars).toNat = 256 := ex_c t 256
  rw [Stmt.exec,lo,hi,st]
  have hz : t.need (decide (256 ≠ 0 ∧ n+8192+256 ≤ 2^64)) = t := by simp [St.need,show n+8192+256 ≤ 2^64 by omega]
  have k' : Both b n 0 (BitVec.ofNat 64 n) (t.need (decide (256 ≠ 0 ∧ n+8192+256 ≤ 2^64))) := by rw [hz]; exact k
  have r := pair_loop b n _ hn hb (trip n (n+8192) 256) 0 _ k' (by simp [trip]; omega)
  rw [show 0+256*trip n (n+8192) 256 = 8192 by simp [trip]; omega] at r
  exact ⟨inv_put r.1 _,second_put r.2.1 _ 1,by rw [sc_put]; exact r.2.2⟩

/-! ## All blocks, and the rest as before -/

theorem inv_put5 {b n s} (h : Inv b n s) (x : W) : Inv b n (put s 5 x) := by
  simp only [Inv,sc_put,reg_put,op_put,up_put]; simpa [Inv] using h
def wideRound (b : ByteArray) (i : Nat) (s : St) := wideBody.exec (inp b) (put s 5 (BitVec.ofNat 64 i))
theorem wide_loop (b : ByteArray) (hb : b.size < 2^63) (m n : Nat) (s : St) (h : Inv b n s)
    (hn : n+16384*m ≤ b.size) : Inv b (n+16384*m) (loop (wideRound b) 16384 m n s) := by
  induction m generalizing n s with
  | zero => exact h
  | succ m ih =>
    rw [loop,show n+16384*(m+1) = n+16384+16384*m by omega]
    exact ih _ _ (wide_ok b n _ (inv_put5 h _) (by simp [sc_put]) (by omega) hb) (by omega)

def middle (b : ByteArray) := b.size - (b.size-256)%16384
theorem mid_eval (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) (s : St)
    (h : scalar s 0 = BitVec.ofNat 64 b.size) : (wideBytes.eval s.vars).toNat = middle b := by
  change (scalar s 0 - (scalar s 0 - 256#64) % 16384#64).toNat = _
  have lt : b.size < 2^64 := by omega
  rw [h,BitVec.toNat_sub,BitVec.toNat_umod,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  unfold middle; simp; omega

theorem wide_inv (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) (s : St) (h : Inv b 256 s) :
    Inv b (middle b) ((Stmt.for_ 5 (c 256) wideBytes (c 16384) wideBody).exec (inp b) s) := by
  rw [Stmt.exec,mid_eval b hn hb s h.2.2.1,ex_c,ex_c,Nat.mod_eq_of_lt (show 256 < 2^64 by decide),
    Nat.mod_eq_of_lt (show 16384 < 2^64 by decide)]
  have le : middle b ≤ b.size := Nat.sub_le _ _
  have hz : s.need (decide (16384 ≠ 0 ∧ middle b+16384 ≤ 2^64)) = s := by
    simp [St.need,show middle b+16384 ≤ 2^64 by omega]
  have h' : Inv b 256 (s.need (decide (16384 ≠ 0 ∧ middle b+16384 ≤ 2^64))) := by rw [hz]; exact h
  have t : 256+16384*trip 256 (middle b) 16384 = middle b := by simp [trip,middle]; omega
  have r := wide_loop b hb (trip 256 (middle b) 16384) 256 _ h' (by omega)
  rw [t] at r; exact inv_put5 r _

theorem rest_inv (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) (s : St) (h : Inv b (middle b) s) :
    Inv b (boundary b) ((Stmt.for_ 1 wideBytes fullBytes (c 256) body).exec (inp b) s) := by
  rw [Stmt.exec,mid_eval b hn hb s h.2.2.1,(bounds_eval b hb s h.2.2.1).1,ex_c,Nat.mod_eq_of_lt (show 256 < 2^64 by decide)]
  have le : boundary b ≤ b.size := Nat.sub_le _ _
  have hz : s.need (decide (256 ≠ 0 ∧ boundary b+256 ≤ 2^64)) = s := by
    simp [St.need,show boundary b+256 ≤ 2^64 by omega]
  have h' : Inv b (middle b) (s.need (decide (256 ≠ 0 ∧ boundary b+256 ≤ 2^64))) := by rw [hz]; exact h
  have t : middle b+256*trip (middle b) (boundary b) 256 = boundary b := by simp [trip,middle,boundary]; omega
  have r := loop_inv b hb (trip (middle b) (boundary b) 256) _ _ h' (by omega)
  rw [t] at r; exact inv_put r _

theorem wide_correct (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) :
    wideKernel.denote [.bytes b] = .word .i32 (run b).toBitVec ∧ wideKernel.inBounds [.bytes b] = true ∧
    wideKernel.used [.bytes b] = 0 := by
  have m := rest_inv b hn hb _ (wide_inv b hn hb _ (setup_inv b hn))
  have r := tail_correct b hb _ (finish_ok _ _ _ m)
  exact ⟨output_ok _ _ r,r.1,r.2.1⟩
#print axioms wide_correct
end LeanNative.CrcFold
