import LeanNative.Driver.CrcCert

namespace LeanNative.CrcFold

abbrev Stream := Nat → B
def join (d : Nat) (a b : B) := b ^^^ folded d (low a) (high a)
def mix (d : Nat) (a b : Stream) : Stream := fun i => join d (a i) (b i)
def dropS (a : Stream) (k : Nat) : Stream := fun i => a (k+i)
def digest (a : Stream) : Nat → B
  | 0 => 0
  | n+1 => advance 128 (digest a n ^^^ a n)

theorem dig_add (a : Stream) (m n : Nat) : digest a (m+n) =
    digest (dropS a m) n ^^^ advance (128*n) (digest a m) := by
  induction n with
  | zero => simp [digest,advance]
  | succ n ih =>
    rw [Nat.add_succ,digest,ih,BitVec.xor_assoc,BitVec.xor_comm (advance _ _),
      ← BitVec.xor_assoc,advance_linear _ _ _,Nat.mul_succ,plus]; rfl

theorem dig_mix (a b : Stream) {d : Nat} (h : Cert d) (n : Nat) :
    digest (mix d a b) n = digest b n ^^^ advance (8*d) (digest a n) := by
  induction n with
  | zero => simp [digest]; exact (advance_linear _).zero.symm
  | succ n ih =>
    simp only [digest,mix,join] at *
    rw [ih,advance_linear 128 _ (b n ^^^ _),fold_identity h,split_word,
      advance_linear 128 _ _,exchange,← plus,Nat.add_comm (8*d),
      ← advance_linear (128+8*d) _ _,plus,advance_linear 128 (digest b n) _]

theorem halve (a : Stream) (n : Nat) {d : Nat} (h : Cert d) (e : 8*d = 128*n) :
    digest (mix d a (dropS a n)) n = digest a (n+n) := by
  rw [dig_mix _ _ h,e,dig_add]

theorem dig_congr {a b : Stream} {n : Nat} (h : ∀ i, i < n → a i = b i) : digest a n = digest b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digest,digest,ih (fun i hi => h i (by omega)),h n (by omega)]

def chunk (b : ByteArray) (off : Nat) : Stream := fun i => pack (fun j => get b (off+16*i+j)) 16
def seed (a : Stream) (x : UInt32) : Stream := fun i => if i = 0 then emb x ^^^ a i else a i

theorem dig_scan (b : ByteArray) (off : Nat) (x : UInt32) (n : Nat) (hn : 0 < n) :
    digest (seed (chunk b off) x) n = emb (scan (fun j => get b (off+j)) (16*n) x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [digest,Nat.mul_succ,scan_add,scan_pack _ _ 16 (by decide)]
    cases n with
    | zero => simp [digest,seed,chunk,scan]
    | succ n => rw [ih (by omega)]; simp only [seed,Nat.succ_ne_zero,ite_false,chunk,Nat.add_assoc]

def pref (b : ByteArray) (n : Nat) := emb (scan (get b) n 0xffffffff)
theorem prefix_first (b : ByteArray) : digest (seed (chunk b 0) 0xffffffff) 16 = pref b 256 := by
  rw [dig_scan _ _ _ _ (by decide)]; simp [pref]
theorem prefix_next (b : ByteArray) (n : Nat) (a : Stream) (h : digest a 16 = pref b n) :
    digest (mix 256 a (chunk b n)) 16 = pref b (n+256) := by
  have z : seed (chunk b n) 0 = chunk b n := by
    funext i; simp [seed,show emb 0 = 0 by rfl]
  rw [dig_mix _ _ cert256,h,← z,dig_scan _ _ _ _ (by decide),BitVec.xor_comm]
  unfold pref; rw [scan_add,scan_linear _ 256 (scan _ n _)]
end LeanNative.CrcFold
