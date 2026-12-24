import LeanNative.Driver.CrcUser
namespace LeanNative.CrcFold
open Loop
set_option maxHeartbeats 1000000

def tick (x : W) := (x >>> 1) ^^^ (if x &&& 1 == 1 then (0x82f63b78 : W) else 0)
theorem tick_ok (x : W) : wide (tick x) = bitStep (wide x) := by
  have e : (x &&& 1 == 1) = (wide x).getLsbD 0 := by
    apply Bool.eq_iff_iff.mpr; simp [wide,BitVec.zeroExtend]
    constructor
    · intro h; simpa using congrArg (fun y : W => y.getLsbD 0) h
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i _; by_cases a : i=0 <;> simp [a,h,BitVec.getLsbD_one]
  have sh : wide (x >>> 1) = wide x >>> 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [wide,BitVec.zeroExtend,hi]
  unfold tick bitStep; rw [wide_lin _ _,sh,e]; split <;> rfl

theorem op_put (s : St) (j : Nat) (x : W) : (put s j x).ok = s.ok := rfl
theorem up_put (s : St) (j : Nat) (x : W) : (put s j x).used = s.used := rfl
def bitRound (b : ByteArray) (i : Nat) (s : St) := tailBit.exec (inp b) (put s 4 (BitVec.ofNat 64 i))
theorem bit_eq (b : ByteArray) (i : Nat) (s : St) : bitRound b i s =
    put (put s 4 (BitVec.ofNat 64 i)) 2 (tick (scalar s 2)) := by
  have t (r : St) : tailBit.exec (inp b) r = put r 2 (tick (scalar r 2)) := by
    have tr (p : Bool) : truth (BitVec.ofBool p) = p := by cases p <;> rfl
    simp only [tailBit,Stmt.exec,Exp.eval,ex_q,BinOp.eval,CmpOp.eval,tr]; rfl
  unfold bitRound; rw [t,sc_put]; rfl

theorem bits_ok (b : ByteArray) (n i : Nat) (s : St) :
    let t := loop (bitRound b) 1 n i s
    t.ok = s.ok ∧ t.used = s.used ∧ scalar t 0 = scalar s 0 ∧ wide (scalar t 2) = advance n (wide (scalar s 2)) := by
  induction n generalizing i s with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [loop,bit_eq]
    specialize ih (i+1) (put (put s 4 (BitVec.ofNat 64 i)) 2 (tick (scalar s 2)))
    simp only [sc_put,op_put,up_put,Nat.reduceEqDiff,ite_false,ite_true,tick_ok] at ih
    rw [Nat.add_comm n 1,plus]; exact ih

def byteReg (s : St) : BitVec 8 := s.vars.get (.int .i8,3)
def setByte (s : St) (x : UInt8) := s.setVar (.int .i8,3) x.toBitVec
theorem byte_get (s : St) (x : UInt8) : byteReg (setByte s x) = x.toBitVec := Env.get_set_same ..
theorem byte_sc (s : St) (x : UInt8) (k : Nat) : scalar (setByte s x) k = scalar s k := Env.get_set_ne _ _ (by simp)
def loadByte (b : ByteArray) (i : Nat) (s : St) := setByte (put s 1 (BitVec.ofNat 64 i)) (get b i)
def byteRound (b : ByteArray) (i : Nat) (s : St) := tailByte.exec (inp b) (put s 1 (BitVec.ofNat 64 i))
def inject (s : St) := put s 2 (scalar s 2 ^^^ (byteReg s).setWidth 64)
theorem inner_eq (b : ByteArray) (u : St) (m : Nat) (hm : m < 2^63) :
    (Stmt.for_ 4 (c 0) (c m) (c 1) tailBit).exec (inp b) u =
      put (loop (bitRound b) 1 m 0 u) 4 (scalar u 4) := by
  rw [Stmt.exec,ex_c,ex_c,ex_c,Nat.mod_eq_of_lt (show m < 2^64 by omega)]
  have hn : u.need (decide (1 ≠ 0 ∧ m+1 ≤ 2^64)) = u := by simp [St.need,show m+1 ≤ 2^64 by omega]
  have f : put (loop (bitRound b) 1 (trip 0 m 1) 0 (u.need (decide (1 ≠ 0 ∧ m+1 ≤ 2^64)))) 4 (scalar u 4) =
      put (loop (bitRound b) 1 m 0 u) 4 (scalar u 4) := by rw [hn]; simp [trip]
  exact f
theorem byte_eq (b : ByteArray) (i : Nat) (s : St) (hi : i < b.size) (hb : b.size < 2^63) :
    byteRound b i s = let u := inject (loadByte b i s)
      put (loop (bitRound b) 1 8 0 u) 4 (scalar u 4) := by
  have hl : (Stmt.load .i8 3 (.inp 0) (q 1)).exec (inp b) (put s 1 (BitVec.ofNat 64 i)) = loadByte b i s := by
    rw [Stmt.exec]
    have e : ((q 1).eval (put s 1 (BitVec.ofNat 64 i)).vars).toNat = i := by
      change (scalar (put s 1 (BitVec.ofNat 64 i)) 1).toNat = i
      simp [sc_put,Nat.mod_eq_of_lt (show i<2^64 by omega)]
    rw [e]
    have hz : (put s 1 (BitVec.ofNat 64 i)).need (decide (i+1 ≤ b.size)) = put s 1 (BitVec.ofNat 64 i) := by
      simp [St.need,show i+1 ≤ b.size by omega]
    have val : BitVec.ofNat 8 (readLE b i 1) = (get b i).toBitVec := by
      simp [readLE,getB,get,hi]
    exact congr (congrArg (fun r : St => fun a : BitVec 8 => r.setVar (.int .i8,3) a) hz) val
  have inj (r : St) : (Stmt.set .i64 2 (.bin .xor (q 2) (.conv false .i64 (.var (w := .i8) 3)))).exec (inp b) r = inject r := by
    simp only [Stmt.exec,Exp.eval,BinOp.eval,ex_q]; rfl
  unfold byteRound tailByte; rw [Stmt.exec,hl,Stmt.exec,inj,inner_eq _ _ _ (by decide)]

theorem byte_ok (b : ByteArray) (i : Nat) (s : St) (hi : i < b.size) (hb : b.size < 2^63) (h : Result b i s) :
    Result b (i+1) (byteRound b i s) := by
  rw [byte_eq _ _ _ hi hb]
  have hz (x : UInt8) : wide (x.toBitVec.setWidth 64) = oct x := by simp [wide,oct,BitVec.zeroExtend]
  have hu : wide (scalar (inject (loadByte b i s)) 2) = pref b i ^^^ oct (get b i) := by
    simp only [inject,loadByte,sc_put,byte_get,byte_sc,Nat.reduceEqDiff,ite_true,ite_false,wide_lin _ _,hz,h.2.2.2]
  obtain ⟨a,c,d,e⟩ := bits_ok b 8 0 (inject (loadByte b i s))
  rw [hu] at e
  simp only [Result,op_put,up_put,sc_put,Nat.reduceEqDiff,ite_false,a,c,d,e]
  refine ⟨h.1,h.2.1,?_,?_⟩
  · simp [inject,loadByte,sc_put,byte_sc,h.2.2.1]
  · exact (byte_step (scan (get b) i 0xffffffff) (get b i)).symm
theorem bytes_ok (b : ByteArray) (hb : b.size < 2^63) (m n : Nat) (s : St) (h : Result b n s)
    (hn : n+m ≤ b.size) : Result b (n+m) (loop (byteRound b) 1 m n s) := by
  induction m generalizing n s with
  | zero => exact h
  | succ m ih =>
    rw [loop,show n+(m+1)=n+1+m by omega]
    exact ih _ _ (byte_ok b n s (by omega) hb h) (by omega)

def boundary (b : ByteArray) := b.size - b.size%256
theorem bounds_eval (b : ByteArray) (hb : b.size < 2^63) (s : St) (h : scalar s 0 = BitVec.ofNat 64 b.size) :
    (fullBytes.eval s.vars).toNat = boundary b ∧ ((q 0).eval s.vars).toNat = b.size := by
  have lt : b.size < 2^64 := by omega
  change (scalar s 0 - scalar s 0 % 256#64).toNat = _ ∧ (scalar s 0).toNat = _
  rw [h,BitVec.toNat_sub,BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  unfold boundary; simp; omega

theorem tail_correct (b : ByteArray) (hb : b.size < 2^63) (s : St) (h : Result b (boundary b) s) :
    Result b b.size ((Stmt.for_ 1 fullBytes (q 0) (c 1) tailByte).exec (inp b) s) := by
  obtain ⟨hl,hh⟩ := bounds_eval b hb s h.2.2.1
  rw [Stmt.exec,hl,hh]
  have ht : boundary b + trip (boundary b) b.size 1 = b.size := by simp [trip,boundary]
  have hn : s.need (decide (1 ≠ 0 ∧ b.size+1 ≤ 2^64)) = s := by simp [St.need,show b.size+1 ≤ 2^64 by omega]
  have h' : Result b (boundary b) (s.need (decide (1 ≠ 0 ∧ b.size+1 ≤ 2^64))) := by rw [hn]; exact h
  have r := bytes_ok b hb _ _ _ h' (Nat.le_of_eq ht)
  rw [ht] at r
  have put1 (t : St) (x : W) (a : Result b b.size t) : Result b b.size (put t 1 x) := by
    simpa [Result,op_put,up_put,sc_put] using a
  exact put1 _ (scalar s 1) r

theorem crcTail_correct (b : ByteArray) (hn : 256 ≤ b.size) (hb : b.size < 2^63) :
    tailKernel.denote [.bytes b] = .word .i32 (run b).toBitVec ∧ tailKernel.inBounds [.bytes b] = true ∧
    tailKernel.used [.bytes b] = 0 := by
  have h := setup_inv b hn
  have e := (bounds_eval b hb _ h.2.2.1).1
  have m := main_inv b hb _ h _ _ e (by unfold boundary; omega) (by unfold boundary; omega) (by unfold boundary; omega)
  have r := tail_correct b hb _ (finish_ok _ _ _ m)
  exact ⟨output_ok _ _ r,r.1,r.2.1⟩
#print axioms crcTail_correct
end LeanNative.CrcFold
