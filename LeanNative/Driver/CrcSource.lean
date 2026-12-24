import LeanNative.Driver.CrcIdentity

namespace LeanNative.CrcFold

def crcByte (c : UInt32) (b : UInt8) : UInt32 :=
  Nat.fold 8 (fun _ _ c => if c &&& 1 == 1 then (c >>> 1) ^^^ 0x82f63b78 else c >>> 1) (c ^^^ b.toUInt32)
def run (a : ByteArray) : UInt32 := ~~~(a.size.fold (fun i h c => crcByte c a[i]) 0xffffffff)
def emb (c : UInt32) : B := c.toBitVec.zeroExtend 128
def oct (x : UInt8) : B := x.toBitVec.zeroExtend 128
def next (c : UInt32) := if c &&& 1 == 1 then (c >>> 1) ^^^ 0x82f63b78 else c >>> 1

theorem emb_xor (a b : UInt32) : emb (a ^^^ b) = emb a ^^^ emb b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [emb,BitVec.zeroExtend,hi]
theorem emb_byte (b : UInt8) : emb b.toUInt32 = oct b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [emb,oct,BitVec.zeroExtend,hi]
theorem emb_step (c : UInt32) : emb (next c) = bitStep (emb c) := by
  have eq : (c &&& 1 == 1) = (emb c).getLsbD 0 := by
    apply Bool.eq_iff_iff.mpr
    simp [emb,BitVec.zeroExtend,← UInt32.toBitVec_inj]
    constructor
    · intro e; simpa using congrArg (fun x : BitVec 32 => x.getLsbD 0) e
    · intro e; apply BitVec.eq_of_getLsbD_eq; intro i _; by_cases h : i = 0 <;> simp [h,e,BitVec.getLsbD_one]
  have sh : emb (c >>> 1) = emb c >>> 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [emb,BitVec.zeroExtend,hi]
  unfold next bitStep; rw [eq]; split
  · rw [emb_xor,sh]; rfl
  · simp [sh]

theorem byte_step (c : UInt32) (b : UInt8) : emb (crcByte c b) = advance 8 (emb c ^^^ oct b) := by
  have iter (n : Nat) (x : UInt32) : emb (Nat.fold n (fun _ _ a => next a) x) = advance n (emb x) := by
    induction n with
    | zero => rfl
    | succ n ih => unfold advance at *; rw [Nat.fold_succ,emb_step,ih,Nat.fold_succ]
  rw [← emb_byte,← emb_xor]; exact iter 8 _

def scan (f : Nat → UInt8) (n : Nat) (c : UInt32) := Nat.fold n (fun i _ a => crcByte a (f i)) c
def get (a : ByteArray) (i : Nat) := if h : i < a.size then a[i] else 0
theorem run_scan (a : ByteArray) : run a = ~~~(scan (get a) a.size 0xffffffff) := by
  unfold run scan; congr 1; congr 1; funext i hi x; simp [get,hi]

def pack (f : Nat → UInt8) (n : Nat) : B := Nat.fold n (fun i _ a => a ^^^ (oct (f i) <<< (8*i))) 0
theorem shift_once (x : B) (k : Nat) (hx : x >>> (127-k) = 0) :
    bitStep (x <<< (k+1)) = x <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have zero : (x <<< (k+1)).getLsbD 0 = false := by simp
  unfold bitStep; rw [zero]
  by_cases z : i=127
  · subst i; have e := congrArg (fun v : B => v.getLsbD 0) hx; simp at e; simp; intro _; exact e
  · simp [Nat.add_comm 1 i,show i+1<128 by omega,hi]

theorem advance_oct (x : UInt8) (k : Nat) (h : k ≤ 120) : advance k (oct x <<< k) = oct x := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [Nat.add_comm k 1,plus,show advance 1 (oct x <<< (1+k)) = oct x <<< k by
      rw [Nat.add_comm 1]; apply shift_once
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp [oct,BitVec.zeroExtend]; intro _; exact BitVec.getLsbD_of_ge x.toBitVec _ (by omega)]
    exact ih (by omega)

theorem scan_pack (f : Nat → UInt8) (c : UInt32) (n : Nat) (h : n ≤ 16) :
    emb (scan f n c) = advance (8*n) (emb c ^^^ pack f n) := by
  induction n with
  | zero => simp [scan,pack,advance]
  | succ n ih =>
    change emb (crcByte (scan f n c) (f n)) = advance _ (emb c ^^^ (pack f n ^^^ (oct (f n) <<< (8*n))))
    rw [byte_step,ih (by omega),Nat.mul_succ,plus,← BitVec.xor_assoc,advance_linear (8*n) (emb c ^^^ pack f n) _,advance_oct _ _ (by omega)]

theorem scan_add (f : Nat → UInt8) (m n : Nat) (c : UInt32) :
    scan f (m+n) c = scan (fun i => f (m+i)) n (scan f m c) := by
  induction n with
  | zero => rfl
  | succ n ih => change crcByte (scan f (m+n) c) _ = crcByte _ _; rw [ih]; rfl

theorem scan_linear (f : Nat → UInt8) (n : Nat) (c : UInt32) :
    emb (scan f n c) = advance (8*n) (emb c) ^^^ emb (scan f n 0) := by
  induction n with
  | zero => change emb c = emb c ^^^ (0 : B); simp
  | succ n ih =>
    change emb (crcByte (scan f n c) (f n)) = _ ^^^ emb (crcByte (scan f n 0) (f n))
    rw [byte_step,byte_step,ih,BitVec.xor_assoc,advance_linear 8 _ _,Nat.mul_succ,plus]

theorem split_word (x : B) : combine (low x) (high x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : i < 64
  · simp [combine,wide,low,BitVec.truncate,BitVec.zeroExtend,h,hi]
  · simp [combine,wide,high,low,BitVec.truncate,BitVec.zeroExtend,h,hi,
      show i-64 < 64 by omega,show 64+(i-64)=i by omega]

def reduce (x : B) := wide (red (high x ^^^ red (low x)))
theorem reduction (x : B) : reduce x = advance 128 x := by
  have top (y : W) : advance 64 (wide y <<< 64) = wide y := by
    have go (k : Nat) (h : k ≤ 64) : advance k (wide y <<< k) = wide y := by
      induction k with
      | zero => simp [advance]
      | succ k ih =>
        rw [Nat.add_comm k 1,plus,show advance 1 (wide y <<< (1+k)) = wide y <<< k by
          rw [Nat.add_comm 1]; apply shift_once
          apply BitVec.eq_of_getLsbD_eq; intro i _; simp [wide,BitVec.zeroExtend]; intro _; exact BitVec.getLsbD_of_ge y _ (by omega)]
        exact ih (by omega)
    exact go 64 (by decide)
  unfold reduce; rw [reduce_identity,wide_lin _ _,reduce_identity]
  conv => rhs; rw [← split_word x]; unfold combine
  rw [show advance 128 = advance (64+64) from rfl,plus 64 64,advance_linear 64 (wide (low x)) _,top,BitVec.xor_comm (wide (high x))]

-- Fold the first block across an arbitrary intervening byte stream into the last.
theorem source_fold (f : Nat → UInt8) (c : UInt32) (m : Nat) (h : Cert (16+m)) :
    let a := emb c ^^^ pack f 16
    let b := emb (scan (fun i => f (16+i)) m 0) ^^^ pack (fun i => f (16+m+i)) 16
    emb (scan f (16+m+16) c) = reduce (b ^^^ folded (16+m) (low a) (high a)) := by
  dsimp only
  rw [reduction,fold_identity h,split_word,scan_add f (16+m),scan_pack _ _ 16 (by decide),
    scan_add f 16,scan_linear _ m,scan_pack f c 16 (by decide),BitVec.xor_assoc,
    advance_linear (8*16) _ _,BitVec.xor_comm,← plus,← plus]
  rw [show 8*16+(8*m+8*16) = 128+8*(16+m) by omega]

#print axioms source_fold
end LeanNative.CrcFold
