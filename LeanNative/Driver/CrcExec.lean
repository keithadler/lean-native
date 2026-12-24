import LeanNative.Driver.CrcRegs
namespace LeanNative.CrcFold
open Loop
set_option maxHeartbeats 1500000
def reg (s : St) (j : Nat) : Vec := s.vars.get (.vec 8 .i64,j)
def scalar (s : St) (j : Nat) : W := s.vars.get (.i64,j)
def inp (b : ByteArray) := inputBuf [.bytes b]
def load (j : Nat) (o : Q) := Stmt.vload 8 .i64 j (.inp 0) o
def emit (s : St) (j : Nat) (x : Vec) := s.setVar (.vec 8 .i64,j) x
def readV (b : ByteArray) (s : St) (j o : Nat) := emit (s.need (decide (o+64 ≤ b.size))) j (loadVec b o)
theorem ex_load (b : ByteArray) (s : St) (j : Nat) (o : Q) :
    (load j o).exec (inp b) s = readV b s j (o.eval s.vars).toNat := by
  unfold load; rw [Stmt.exec,show laneOk 8 .i64 = true by decide,Bool.and_true]; rfl
theorem ex_fold (s : St) (d : Nat) (x y : V) :
    (foldV d x y).eval s.vars = foldVec d (x.eval s.vars) (y.eval s.vars) := by
  simp only [foldV,VExp.eval,spl,c,Exp.eval]; rfl
theorem ex_set (b : ByteArray) (s : St) (j : Nat) (e : V) :
    (set j e).exec (inp b) s = emit s j (e.eval s.vars) := by unfold set; rw [Stmt.exec]; rfl
theorem ex_v (s : St) (j : Nat) : (v j).eval s.vars = reg s j := by unfold v; rw [VExp.eval]; rfl
theorem ex_q (s : St) (j : Nat) : (q j).eval s.vars = scalar s j := by unfold q; rw [Exp.eval]; rfl
theorem ex_c (s : St) (j : Nat) : ((c j).eval s.vars).toNat = j % 2^64 := by
  change (BitVec.ofNat 64 j).toNat = _; rw [BitVec.toNat_ofNat]
theorem ex_init (s : St) : (VExp.bin .xor (v 0) initE).eval s.vars = firstV (reg s 0) := by
  simp only [initE,spl,c,VExp.eval,Exp.eval,ex_v]; rfl
theorem reg_emit (s : St) (j : Nat) (x : Vec) (k : Nat) : reg (emit s j x) k = if k=j then x else reg s k := by
  unfold reg emit St.setVar; dsimp only; by_cases e : k=j
  · subst k; simp; exact Env.get_set_same s.vars (.vec 8 .i64,j) x
  · simp [e]; exact Env.get_set_ne (v:=(.vec 8 .i64,j)) (u:=(.vec 8 .i64,k)) _ _ (by simp [e])
theorem sc_emit (s : St) (j : Nat) (x : Vec) (k : Nat) : scalar (emit s j x) k = scalar s k :=
  Env.get_set_ne _ _ (by simp)
theorem reg_need (s : St) (p : Bool) (k : Nat) : reg (s.need p) k = reg s k := rfl
theorem sc_need (s : St) (p : Bool) (k : Nat) : scalar (s.need p) k = scalar s k := rfl
theorem ok_emit (s : St) (j : Nat) (x : Vec) : (emit s j x).ok = s.ok := rfl
theorem used_emit (s : St) (j : Nat) (x : Vec) : (emit s j x).used = s.used := rfl
theorem ok_need (s : St) (p : Bool) : (s.need p).ok = (s.ok && p) := rfl
theorem used_need (s : St) (p : Bool) : (s.need p).used = s.used := rfl
def Inv (b : ByteArray) (n : Nat) (s : St) := s.ok = true ∧ s.used = 0 ∧ scalar s 0 = BitVec.ofNat 64 b.size ∧
  ∃ a, Four (reg s 0) (reg s 1) (reg s 2) (reg s 3) a ∧ digest a 16 = pref b n
def start (b : ByteArray) := kernel.start [.bytes b]
def setup := block [load 0 (c 0),load 1 (c 64),load 2 (c 128),load 3 (c 192),set 0 (.bin .xor (v 0) initE)]
theorem setup_inv (b : ByteArray) (h : 256 ≤ b.size) : Inv b 256 (setup.exec (inp b) (start b)) := by
  have ho : (start b).ok = true := rfl
  have hu : (start b).used = 0 := rfl
  have hs : scalar (start b) 0 = BitVec.ofNat 64 b.size := rfl
  simp only [Inv,setup,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_load,ex_set,ex_init,ex_c,
    readV,reg_emit,reg_need,sc_emit,sc_need,ok_emit,used_emit,ok_need,used_need,ho,hu,hs]
  refine ⟨by simp; omega,trivial,trivial,_,?_,prefix_first b⟩
  simpa using first_four b
def addr (k : Nat) : Q := .bin .add (q 1) (c k)
theorem ex_addr (s : St) (k : Nat) : ((addr k).eval s.vars).toNat = ((scalar s 1).toNat + k) % (2^64) := by
  change (scalar s 1 + BitVec.ofNat 64 k).toNat = _
  simp [BitVec.toNat_add]
def body := block [load 4 (addr 0),load 5 (addr 64),load 6 (addr 128),load 7 (addr 192),
  set 0 (foldV 256 (v 0) (v 4)),set 1 (foldV 256 (v 1) (v 5)),
  set 2 (foldV 256 (v 2) (v 6)),set 3 (foldV 256 (v 3) (v 7))]
theorem body_inv (b : ByteArray) (n : Nat) (s : St) (h : Inv b n s) (h1 : (scalar s 1).toNat = n)
    (hn : n+256 ≤ b.size) (hb : b.size < 2^63) : Inv b (n+256) (body.exec (inp b) s) := by
  obtain ⟨ho,hu,hs,a,ha,hd⟩ := h
  simp only [Inv,body,block,List.foldr,Stmt.exec.eq_2,Stmt.exec.eq_1,ex_load,ex_set,ex_fold,ex_v,ex_addr,
    readV,reg_emit,reg_need,sc_emit,sc_need,ok_emit,used_emit,ok_need,used_need,ho,hu,hs,h1,
    Nat.mod_eq_of_lt (show n+0 < 2^64 by omega),Nat.mod_eq_of_lt (show n+64 < 2^64 by omega),
    Nat.mod_eq_of_lt (show n+128 < 2^64 by omega),Nat.mod_eq_of_lt (show n+192 < 2^64 by omega)]
  refine ⟨by simp; omega,trivial,trivial,_,?_,prefix_next b n a hd⟩
  simpa using next_four b n a _ _ _ _ ha
end LeanNative.CrcFold
