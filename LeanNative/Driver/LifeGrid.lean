import LeanNative.Driver.LifeBranches

namespace LeanNative.Life
open Loop KRules
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def smallExact := block [smallPack,haloQ 0 1 (q 0),.for_ 7 0 (lit 8) 1
  (block [smallLoop,haloQ (q 3) 1 (q 0),swapQ]),smallOut]
def largeExact := block [largeInit,.for_ 7 0 (lit 8) 1 (block [largeStep,swapQ]),largeOut]
theorem body_eq : (grid 8 3 2).body = .alloc 1 (bytesQ*2) (.seq (.set .i64 3 bytesQ)
    (.ite oneQ smallExact largeExact)) := by rfl
theorem exact_exec (inp : Nat → ByteArray) (s : St) :
    (grid 8 3 2).body.exec inp s = gridBody.exec inp s := by
  rw [body_eq]; rfl

def args (n : Nat) (g : ByteArray) : List Arg := [.word .i64 (BitVec.ofNat 64 n),.bytes g]
def initial (n : Nat) (g : ByteArray) := (grid 8 3 2).start (args n g)
theorem initial_ok {w : Nat} {g : ByteArray} (a : Good w) (b : Binary (64*w) g) :
    let s := initial (64*w) g
    s.ok = true ∧ Val s 0 (64*w) ∧ Val s 2 0 ∧ (s.bufs.get 0).size = 64*cells w ∧ s.used = 0 := by
  have sz : g.size = 64*cells w := b.1.trans (Nat.mul_left_comm ..)
  have l := a.lim; have r := a.room.2
  let e := (Env.set [] (.i64,0) (BitVec.ofNat 64 (64*w))).set (.i64,1) (BitVec.ofNat 64 g.size)
  let t : St := {vars := e}
  let s := t.lend 0 (e.get (.i64,1)).toNat
  have z : (e.get (.i64,1)).toNat = 64*cells w := by
    change (BitVec.ofNat 64 g.size).toNat = _
    rw [BitVec.toNat_ofNat,sz,Nat.mod_eq_of_lt (by omega)]
  change s.ok = true ∧ Val s 0 (64*w) ∧ Val s 2 0 ∧ (s.bufs.get 0).size = 64*cells w ∧ s.used = 0
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp only [s,St.lend,z,t,Bool.true_and,decide_eq_true_eq];omega
  · change (BitVec.ofNat 64 (64*w)).toNat = _; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rfl
  · simp only [s,St.lend,z,Bufs.get_put_same,size_zeros]

/-- The body of the kernel, from any state with the two sizes. Buffer 0 may hold anything. -/
theorem grid_body {w : Nat} {inp : Nat → ByteArray} {s : St} (a : Good w) (b : Binary (64*w) (inp 1))
    (init : s.ok = true ∧ Val s 0 (64*w) ∧ Val s 2 0 ∧ (s.bufs.get 0).size = 64*cells w ∧ s.used = 0) :
    let t := (grid 8 3 2).body.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) (inp 1) ∧ t.used = allocCost (capacity w*16) := by
  obtain ⟨ok,size,src,sz,used⟩ := init
  have lim := cap_lt a
  have bytes := bytes_eval a size
  have total : EvN s.vars (bytesQ*2) (capacity w*16) :=
    (mulN bytes (EvN.lit 2 (by decide)) (by omega)).to (by omega)
  let t := s.push 1 (capacity w*16)
  let u := setR t 3 (bytesQ.eval s.vars)
  have ready : Ready u w (capacity w) 0 (capacity w) := by
    refine ⟨?_,?_,?_,?_,?_,Or.inl ⟨rfl,rfl⟩⟩
    · change s.ok && decide (capacity w*16 < 2^63) = true; rw [show s.ok = true from ok,decide_eq_true lim];rfl
    · exact Val.set (s := t) (j := 0) size _ (by decide)
    · exact Val.set (s := t) (j := 2) src _ (by decide)
    · exact (congrArg BitVec.toNat ((reg_write t 3 (bytesQ.eval s.vars) 3).trans (ite_eq_left rfl))).trans bytes
    · simp only [u,setR,setVar_bufs,t,St.push,Bufs.get_put_same,size_zeros]
  have z : (u.bufs.get 0).size = 64*cells w := by
    simp only [u,setR,setVar_bufs,t,St.push,Bufs.get_put_ne _ _ (by decide : 0 ≠ 1)];exact sz
  obtain ⟨o,h,c⟩ := work_exec inp u w a ready b z
  let post := fun r : St => r.ok = true ∧ r.bufs.get 0 = life (64*w) (inp 1) ∧ r.used = allocCost (capacity w*16)
  change post ((grid 8 3 2).body.exec inp s)
  rw [exact_exec,gridBody,Stmt.exec]; unfold EvN at total; rw [total]
  let v := workQ.exec inp u
  change v.ok = true ∧ (v.bufs.put 1 (s.bufs.get 1)).get 0 = _ ∧ v.used = _
  rw [Bufs.get_put_ne _ _ (by decide)]
  refine ⟨o,h,c.trans ?_⟩
  change s.used + _ = _; rw [show s.used = 0 from used,Nat.zero_add]

theorem grid_run {w : Nat} {g : ByteArray} (a : Good w) (b : Binary (64*w) g) :
    let t := (grid 8 3 2).run (args (64*w) g)
    t.ok = true ∧ t.bufs.get 0 = life (64*w) g ∧ t.used = allocCost (capacity w*16) :=
  grid_body (inp := inputBuf (args (64*w) g)) a b (initial_ok a b)

def scratch (n : Nat) := allocCost (capacity (n/64)*16)
theorem grid_correct (n : Nat) (g : ByteArray) (pos : 0 < n) (multiple : 64 ∣ n) (lim : n < 2^31)
    (b : Binary n g) :
    (grid 8 3 2).inBounds (args n g) = true ∧
    (grid 8 3 2).denote (args n g) = .buf (life n g) ∧
    (grid 8 3 2).used (args n g) = scratch n := by
  obtain ⟨w,rfl⟩ := multiple
  obtain ⟨o,h,c⟩ := grid_run ⟨by omega,lim⟩ b
  unfold scratch; rw [Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨o,congrArg Res.buf h,c⟩

#print axioms grid_correct
end LeanNative.Life
