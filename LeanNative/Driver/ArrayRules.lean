import LeanNative.Driver.WalshGuard

namespace LeanNative.LoopABI
open Backend.TargetIR Backend.LLVMAst Loop KRules

theorem binary_safe (b : ByteArray) (small : b.size < 2^63) :
    let xs := [Arg.bytes b]
    Safe (inputBuf xs) binary.body (binary.start xs) := by
  intro xs
  let s := binary.start xs
  have size : ((q 0).eval s.vars).toNat = b.size := by
    change (BitVec.ofNat 64 b.size).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change Safe (inputBuf xs) (.for_ 1 0 (q 0) 1 (block [.load .i8 2 (.inp 0) (q 1),
    .set .i8 3 ((Exp.var 3 : Exp .i8) ||| .var 2)])) s
  rw [Safe]; dsimp only
  rw [size]; refine ⟨by change 1 ≠ (0 : Nat); decide,?_,fun _ _ => True,trivial,?_⟩
  · change b.size+1 ≤ 2^64; omega
  · intro k t hk _
    change k < trip 0 b.size 1 at hk
    rw [trip_one] at hk
    refine ⟨⟨?_,trivial,trivial⟩,trivial⟩
    have eq : ((t.setVar (.i64,1) (BitVec.ofNat 64 (0+k*1))).vars.get (.i64,1)).toNat =
        (BitVec.ofNat 64 (0+k*1)).toNat := congrArg (BitVec.toNat (w := 64))
          (setVar_same t (.i64,1) (BitVec.ofNat 64 (0+k*1)))
    exact Nat.le_trans (Nat.le_of_eq (congrArg (· + 1) eq)) (by
      change (BitVec.ofNat 64 (0+k*1)).toNat + 1 ≤ b.size
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega)

theorem binary_guard (rc : RunCall) (s : ExecState) (p : Ptr) (b : ByteArray)
    (h : evalOperand s (.reg "v1_1") = .ptr p) (o : Object s.mem p 1 b.size b) (wf : WF s.mem) :
    ∃ t, execInstrsBy rc s (arrayView (.reg "v1_1")) = .inr t ∧ WF t.mem ∧
      (b.size < 2^63 → ArgsRep t.mem binary.params [.bytes b]
        [evalOperand t (.reg "src"),evalOperand t (.reg "n")] ∧ binary.inBounds [.bytes b] = true) := by
  obtain ⟨t,run,_,wf',count,src,ok⟩ := checked_guard rc s "v1_1" (by decide) (by decide) h o wf binary
    (ps := []) rfl .nil (fun x => decide (x.toNat < 2^63)) (by
      intro x eq hit; simp only [decide_eq_true_eq,eq] at hit
      exact ⟨by omega,rfl,binary_safe b hit⟩)
  refine ⟨t,run,wf',fun small => ?_⟩
  rw [count,src]; exact ok (by simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (o.count_lt wf),decide_eq_true_eq]; exact small)

/-- Multiple borrowed views compose without a disjointness requirement. -/
theorem stream_args (m : ByteMem) (k n p : Ptr) (key nonce msg : ByteArray) (wf : WF m)
    (hk : Object m k 8 8 key) (hn : Object m n 8 3 nonce) (hm : Object m p 1 msg.size msg)
    (small : msg.size < 2^63) :
    ArgsRep m [.bytes,.bytes,.bytes] [.bytes key,.bytes nonce,.bytes msg]
      [.ptr (offset k 24),.bits .i64 64#64,.ptr (offset n 24),.bits .i64 24#64,
       .ptr (offset p 24),.bits .i64 (BitVec.ofNat 64 msg.size)] := by
  have h := hk.cons wf (by decide) (hn.cons wf (by decide) (hm.cons wf (by omega) .nil))
  unfold payloadArgs at h; rw [hk.size,hn.size] at h; exact h

theorem grid_args (m : ByteMem) (p : Ptr) (dim : Ptr) (b : ByteArray) (wf : WF m)
    (o : Object m p 1 b.size b) (small : dim.toNat < 2^31) (square : b.size = dim.toNat * dim.toNat) :
    ArgsRep m [.word .i64,.bytes] [.word .i64 dim,.bytes b]
      [.bits .i64 dim,.ptr (offset p 24),.bits .i64 (BitVec.ofNat 64 b.size)] := by
  have h := Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)
  exact .word .i64 dim (o.cons wf (by omega) .nil)

theorem scan_args (m : ByteMem) (p : Ptr) (n : Nat) (b : ByteArray) (wf : WF m)
    (o : Object m p 8 n b) (small : n < 2^32) :
    ArgsRep m [.bytes] [.bytes b] [.ptr (offset p 24),.bits .i64 (BitVec.ofNat 64 n <<< 3)] := by
  rw [slot_bytes _ (by omega),← o.size]; exact o.cons wf (by omega) .nil

#print axioms checked_guard
#print axioms binary_guard
#print axioms stream_args
#print axioms grid_args
#print axioms scan_args

end LeanNative.LoopABI
