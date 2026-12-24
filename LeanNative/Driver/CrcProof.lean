import LeanNative.Driver.CrcExec
namespace LeanNative.CrcFold
open Loop
set_option maxHeartbeats 2000000
def put (s : St) (j : Nat) (x : W) := s.setVar (.i64,j) x
theorem sc_put (s : St) (j : Nat) (x : W) (k : Nat) : scalar (put s j x) k = if k=j then x else scalar s k := by
  by_cases e : k=j
  · subst k; simp; exact Env.get_set_same s.vars (.i64,j) x
  · simp [e]; exact Env.get_set_ne (v:=(.i64,j)) (u:=(.i64,k)) _ _ (by simp [e])
theorem reg_put (s : St) (j : Nat) (x : W) (k : Nat) : reg (put s j x) k = reg s k :=
  Env.get_set_ne _ _ (by simp)
theorem inv_put {b n s} (h : Inv b n s) (x : W) : Inv b n (put s 1 x) := by
  simp only [Inv,sc_put,reg_put,show (put s 1 x).ok = s.ok by rfl,show (put s 1 x).used = s.used by rfl]
  simpa [Inv] using h
def rounds (b : ByteArray) (i : Nat) (s : St) := body.exec (inp b) (put s 1 (BitVec.ofNat 64 i))
theorem loop_inv (b : ByteArray) (hb : b.size < 2^63) (m n : Nat) (s : St) (h : Inv b n s)
    (hn : n+256*m ≤ b.size) : Inv b (n+256*m) (loop (rounds b) 256 m n s) := by
  induction m generalizing n s with
  | zero => exact h
  | succ m ih =>
    rw [loop,show n+256*(m+1)=n+256+256*m by omega]
    rw [Nat.mul_succ,Nat.add_comm (256*m),← Nat.add_assoc] at hn
    have hn' : n+256 ≤ b.size := Nat.le_trans (Nat.le_add_right _ _) hn
    refine ih (n+256) (rounds b n s) ?_ hn
    refine body_inv b n _ (inv_put h (BitVec.ofNat 64 n)) ?_ hn' hb
    have lt : n < 2^64 := by clear h ih; omega
    simp [sc_put,Nat.mod_eq_of_lt lt]
def mainLoop (bound : Q) := Stmt.for_ 1 (c 256) bound (c 256) body
theorem main_inv (b : ByteArray) (hb : b.size < 2^63) (s : St) (h : Inv b 256 s) (bound : Q)
    (n : Nat) (e : (bound.eval s.vars).toNat = n) (hn : 256 ≤ n) (he : n ≤ b.size) (hm : n%256=0) :
    Inv b n ((mainLoop bound).exec (inp b) s) := by
  unfold mainLoop; rw [Stmt.exec,e]
  change Inv b n (put (loop (rounds b) 256 (trip 256 n 256) 256 (s.need (decide (256 ≠ 0 ∧ n+256 ≤ 2^64)))) 1 _)
  have t : 256+256*trip 256 n 256 = n := by simp [trip]; omega
  apply inv_put
  have hs : s.need (decide (256 ≠ 0 ∧ n+256 ≤ 2^64)) = s := by
    simp [St.need,show n+256 ≤ 2^64 by omega]
  have h' : Inv b 256 (s.need (decide (256 ≠ 0 ∧ n+256 ≤ 2^64))) := hs.symm ▸ h
  have r := loop_inv b hb _ 256 _ h' (show 256+256*trip 256 n 256 ≤ b.size by omega)
  rw [t] at r; exact r
def maskE : V := .shuffle [0,8,0,8,0,8,0,8] (spl (2^64-1)) (spl 0)
def finish := block [set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
  set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
  set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reduce64 (v 3)),
  set 3 (.bin .and_ (v 3) maskE),set 3 (reduce64 (v 3)),.lane 8 .i64 2 (v 3) 0]
theorem ex_slide (s : St) (j : Nat) (x : V) : (slide j x).eval s.vars = rot j (x.eval s.vars) := by
  unfold slide; rw [VExp.eval]; rfl
theorem ex_red (s : St) (x : V) : (reduce64 x).eval s.vars = rv (x.eval s.vars) := by
  simp only [reduce64,ex_slide,VExp.eval,spl,c,Exp.eval]; rfl
theorem ex_mask (s : St) : (VExp.bin .and_ (v 3) maskE).eval s.vars = masked (reg s 3) := by
  simp only [maskE,VExp.eval,spl,c,Exp.eval,ex_v]; rfl
theorem ex_lane (s : St) (b : ByteArray) : (Stmt.lane 8 .i64 2 (v 3) 0).exec (inp b) s = put s 2 (reg s 3)[0] := by
  have get0 (v : Vec) : v.toArray.getD 0 0 = v[0] := by simp [Array.getD]
  rw [Stmt.exec,ex_v]; exact congrArg (put s 2) (get0 _)
def Result (b : ByteArray) (n : Nat) (s : St) := s.ok = true ∧ s.used = 0 ∧ scalar s 0 = BitVec.ofNat 64 b.size ∧
  wide (scalar s 2) = pref b n
theorem finish_ok (b : ByteArray) (n : Nat) (s : St) (h : Inv b n s) : Result b n (finish.exec (inp b) s) := by
  obtain ⟨ho,hu,hs,a,ha,hd⟩ := h
  have op (t : St) (x : W) : (put t 2 x).ok = t.ok := rfl
  have up (t : St) (x : W) : (put t 2 x).used = t.used := rfl
  simp only [Result,finish,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_lane,ex_set,ex_red,ex_mask,
    ex_fold,ex_slide,ex_v,sc_put,reg_emit,sc_emit,ok_emit,used_emit,op,up,ho,hu,hs]
  simp only [reduceCtorEq,Nat.reduceEqDiff,ite_false,ite_true,true_and,finish_lane]
  exact (collapsed _ _ _ _ a ha).trans hd
def output (s : St) := Res.word .i32 ((scalar s 2 ^^^ BitVec.ofNat 64 0xffffffff).setWidth 32)
theorem output_ok (b : ByteArray) (s : St) (h : Result b b.size s) : output s = .word .i32 (run b).toBitVec := by
  have e := congrArg (fun x : B => x.setWidth 32) h.2.2.2
  simp [pref,wide,emb,BitVec.zeroExtend] at e
  rw [run_scan]; unfold output; congr 1
  change _ = (~~~(scan (get b) b.size 0xffffffff)).toBitVec
  rw [UInt32.toBitVec_not,← e]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (BitVec.ofNat 64 0xffffffff).getLsbD i = true := by
    change (BitVec.zeroExtend 64 (BitVec.allOnes 32)).getLsbD i = _
    rw [BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]; simp [hi,show i<64 by omega]
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_xor,m,BitVec.getLsbD_not]; simp [hi]
theorem crcK_correct (b : ByteArray) (hn : 256 ≤ b.size) (hm : b.size%256=0) (hb : b.size < 2^63) :
    kernel.denote [.bytes b] = .word .i32 (run b).toBitVec ∧ kernel.inBounds [.bytes b] = true ∧ kernel.used [.bytes b] = 0 := by
  have h := setup_inv b hn
  have e : ((q 0).eval (setup.exec (inp b) (start b)).vars).toNat = b.size := by
    change (scalar _ 0).toNat = _
    rw [h.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have r := finish_ok _ _ _ (main_inv b hb _ h _ _ e hn (by omega) hm)
  exact ⟨output_ok _ _ r,r.1,r.2.1⟩
#print axioms crcK_correct
end LeanNative.CrcFold
