import LeanNative.Driver.BorrowedView

namespace LeanNative.LoopABI
open Backend.TargetIR Backend.LLVMAst Loop

def accepts (x : Ptr) : Bool :=
  ((x &&& (x-1)) == 0) && (x.ult (BitVec.ofNat 64 (2^32)) && (x != 0))

theorem accepts_iff (x : Ptr) : accepts x ↔ x.toNat < 2^32 ∧ ∃ k, x.toNat = 2^k := by
  by_cases z : x = 0
  · subst x; simp [accepts]; intro i; have := Nat.one_le_two_pow (n := i); omega
  have nz : x.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
  have pred : (x-1).toNat = x.toNat-1 := by rw [BitVec.toNat_sub]; simp; omega
  have eq : (x &&& (x-1)) = 0 ↔ (x.toNat &&& (x.toNat-1)) = 0 := by
    rw [← pred,← BitVec.toNat_and]; exact ⟨fun h => by rw [h]; rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,eq,z,ne_eq,not_false_eq_true,and_true,
    Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz,Nat.isPowerOfTwo,BitVec.ult,decide_eq_true_eq]
  exact and_comm

def shifted (s : ExecState) (x : Ptr) := bindReg s "len" (.bits .i64 (x <<< 3))

theorem shift_exec (rc : RunCall) (s : ExecState) (x : Ptr) (h : evalOperand s (.reg "n") = .bits .i64 x) :
    stepInstrBy rc s (.shl "len" .none .i64 (.reg "n") (.constInt .i64 3#64)) = .inr (shifted s x) := by
  simp only [stepInstrBy,shiftResult,h]; rfl

def tested (s : ExecState) (x : Ptr) :=
  let a := x.ult (BitVec.ofNat 64 (2^32))
  let b := x != 0
  let c := (x &&& (x-1)) == 0
  let t := bindReg s "small" (.bits .i1 (BitVec.ofBool a))
  let t := bindReg t "nz" (.bits .i1 (BitVec.ofBool b))
  let t := bindReg t "pred" (.bits .i64 (x-1#64))
  let t := bindReg t "rest" (.bits .i64 (x &&& (x-1#64)))
  let t := bindReg t "power" (.bits .i1 (BitVec.ofBool c))
  let t := bindReg t "fits" (.bits .i1 (BitVec.ofBool (a && b)))
  bindReg t "ok" (.bits .i1 (BitVec.ofBool (accepts x)))

theorem step_and1 (rc : RunCall) (s : ExecState) (d : String) (a b : Operand) (x y : Bool)
    (ha : evalOperand s a = .bits .i1 (BitVec.ofBool x)) (hb : evalOperand s b = .bits .i1 (BitVec.ofBool y)) :
    stepInstrBy rc s (.and_ d .i1 a b) = .inr (bindReg s d (.bits .i1 (BitVec.ofBool (x && y)))) := by
  simp only [stepInstrBy,binResult,ha,hb,flagsOverflow,↓reduceDIte,Bool.false_eq_true,ite_false]
  cases x <;> cases y <;> rfl

theorem test_exec (rc : RunCall) (s : ExecState) (p : Ptr) (n : Nat) :
    let t := shifted (viewed s p n) (BitVec.ofNat 64 n)
    execInstrsBy rc t walshTest = .inr (tested t (BitVec.ofNat 64 n)) := by
  let x := BitVec.ofNat 64 n
  intro t
  let a := x.ult (BitVec.ofNat 64 (2^32))
  let b := x != 0
  let c := (x &&& (x-1)) == 0
  let u := bindReg t "small" (.bits .i1 (BitVec.ofBool a))
  let v := bindReg u "nz" (.bits .i1 (BitVec.ofBool b))
  let w := bindReg v "pred" (.bits .i64 (x-1#64))
  let y := bindReg w "rest" (.bits .i64 (x &&& (x-1#64)))
  let z := bindReg y "power" (.bits .i1 (BitVec.ofBool c))
  let r := bindReg z "fits" (.bits .i1 (BitVec.ofBool (a && b)))
  have ha := step_icmp rc t "small" .ult .i64 (a := .reg "n") (b := .constInt .i64 (BitVec.ofNat 64 (2^32)))
    (x := x) (y := BitVec.ofNat 64 (2^32)) rfl rfl
  have hb := step_icmp rc u "nz" .ne .i64 (a := .reg "n") (b := .constInt .i64 0) (x := x) (y := 0) rfl rfl
  have hp := (step_arith rc v "pred" (a := .reg "n") (b := .constInt .i64 1) (x := x) (y := 1) rfl rfl).2.1
  have hr := (step_arith rc w "rest" (a := .reg "n") (b := .reg "pred") (x := x) (y := x-1) rfl rfl).2.2.2
  have hc := step_icmp rc y "power" .eq .i64 (a := .reg "rest") (b := .constInt .i64 0) (x := x &&& (x-1#64)) (y := 0) rfl rfl
  have hf := step_and1 rc z "fits" (.reg "small") (.reg "nz") a b rfl rfl
  have ho := step_and1 rc r "ok" (.reg "power") (.reg "fits") c (a && b) rfl rfl
  change execInstrsBy rc t [.icmp "small" (cmpPred .ult) (.int .i64) (.reg "n") (.constInt .i64 (BitVec.ofNat 64 (2^32))),
    .icmp "nz" (cmpPred .ne) (.int .i64) (.reg "n") (.constInt .i64 0),.sub "pred" .none .i64 (.reg "n") (.constInt .i64 1),
    .and_ "rest" .i64 (.reg "n") (.reg "pred"),.icmp "power" (cmpPred .eq) (.int .i64) (.reg "rest") (.constInt .i64 0),
    .and_ "fits" .i1 (.reg "small") (.reg "nz"),.and_ "ok" .i1 (.reg "power") (.reg "fits")] = _
  rw [execInstrsBy,ha]; change execInstrsBy rc u _ = _
  rw [execInstrsBy,hb]; change execInstrsBy rc v _ = _
  rw [execInstrsBy,hp]; change execInstrsBy rc w _ = _
  rw [execInstrsBy,hr]; change execInstrsBy rc y _ = _
  rw [execInstrsBy,hc]; change execInstrsBy rc z _ = _
  rw [execInstrsBy,hf]; change execInstrsBy rc r _ = _
  rw [execInstrsBy,ho]; rfl

def plain := Walsh.callerK (.var 0) (.lit 0)
def ready (s : ExecState) (p : Ptr) (n : Nat) :=
  tested (shifted (viewed s p n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 n)

theorem slot_exec (rc : RunCall) (s : ExecState) (arg : String) (p : Ptr) (n : Nat) (b : ByteArray)
    (hs : arg ≠ "sz") (hn : arg ≠ "n") (h : evalOperand s (.reg arg) = .ptr p)
    (o : Object s.mem p 8 n b) (wf : WF s.mem) :
    execInstrsBy rc s (slotView (.reg arg)) = .inr (shifted (viewed s p n) (BitVec.ofNat 64 n)) := by
  unfold slotView; rw [exec_append rc _ (arrayView_exec rc s arg hs hn h o wf)]
  change execInstrsBy rc (viewed s p n) [.shl "len" .none .i64 (.reg "n") (.constInt .i64 3#64)] = _
  rw [execInstrsBy,shift_exec rc _ (BitVec.ofNat 64 n) rfl]; rfl

theorem slot_bytes (n : Nat) (hn : n < 2^64) :
    (BitVec.ofNat 64 n <<< 3) = BitVec.ofNat 64 (n*8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.shiftLeft_eq]; rfl

def arguments (s : ExecState) := [evalOperand s (.reg "src"),evalOperand s (.reg "len")]

theorem ready_args (s : ExecState) (p : Ptr) (a : Array UInt32) (hn : a.size < 2^64) :
    arguments (ready s p a.size) = payloadArgs p (Walsh.slots a) := by
  change [LLVMVal.ptr (offset p 24),.bits .i64 (BitVec.ofNat 64 a.size <<< 3)] = _
  rw [slot_bytes _ hn,payloadArgs,Walsh.size_slots]

/-- The exact instructions used in the public wrapper. On the fast edge no
separate assumption about this kernel's accesses is necessary. -/
theorem walsh_guard (rc : RunCall) (s : ExecState) (arg : String) (p : Ptr) (a : Array UInt32)
    (hs : arg ≠ "sz") (hn : arg ≠ "n") (h : evalOperand s (.reg arg) = .ptr p)
    (o : Object s.mem p 8 a.size (Walsh.slots a)) (wf : WF s.mem) :
    let t := ready s p a.size
    let xs := [Arg.bytes (Walsh.slots a)]
    execInstrsBy rc s (slotView (.reg arg) ++ walshTest) = .inr t ∧ t.mem = s.mem ∧ WF t.mem ∧
    (evalOperand t (.reg "ok") = .bits .i1 1#1 ↔ a.size < 2^32 ∧ ∃ k, a.size = 2^k) ∧
    (evalOperand t (.reg "ok") = .bits .i1 1#1 → ArgsRep t.mem plain.params xs (arguments t) ∧
      plain.inBounds xs = true ∧ plain.denote xs = .buf (Walsh.slots (_root_.Walsh.walshHadamard a)) ∧
      plain.used xs = 4*a.size+32) := by
  intro t xs
  have hit : evalOperand t (.reg "ok") = .bits .i1 1#1 ↔ a.size < 2^32 ∧ ∃ k, a.size = 2^k := by
    change LLVMVal.bits .i1 (BitVec.ofBool (accepts (BitVec.ofNat 64 a.size))) = _ ↔ _
    have eq := accepts_iff (BitVec.ofNat 64 a.size)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (o.count_lt wf)] at eq
    rw [← eq]; cases accepts (BitVec.ofNat 64 a.size) <;> decide
  refine ⟨?_,rfl,wf,hit,fun accept => ?_⟩
  · rw [exec_append rc _ (slot_exec rc s arg p _ _ hs hn h o wf)]; exact test_exec ..
  · obtain ⟨small,power⟩ := hit.mp accept
    unfold t; rw [ready_args _ _ _ (o.count_lt wf)]
    exact ⟨o.cons wf (by omega) .nil,Walsh.callerK_correct (e := id) (c := 0) (fun _ => rfl) (fun _ => rfl) a power small⟩

/-- Contract for a successful fresh Lean allocation between guard and call.
Only payload preservation is needed; unrelated heap bytes may change. -/
structure Fresh (before after : ByteMem) (outPtr : Ptr) (size : Nat) : Prop where
  block : ∃ k, after.allocs = k :: before.allocs ∧ Sane k ∧ k.writable = true ∧
    k.base = outPtr.toNat ∧ 24 + size ≤ k.size ∧ ∀ j ∈ before.allocs, Apart k j
  keep : Keeps (fun _ => True) before after

theorem fresh_args {m m' : ByteMem} {p q : Ptr} {b : ByteArray} (wf : WF m)
    (borrow : Borrowed m p b) (fresh : Fresh m m' q b.size) :
    let xs := [Arg.bytes b]
    let vs := [LLVMVal.ptr p, .bits .i64 (BitVec.ofNat 64 b.size)]
    WF m' ∧ ArgsRep m' [.bytes] xs vs ∧ Lent m' xs vs (offset q 24) (BitVec.ofNat 64 b.size) := by
  intro xs vs
  obtain ⟨k,alloc,sane,write,base,cap,apart⟩ := fresh.block
  have wf' : WF m' := by
    constructor
    · intro j hj; rw [alloc] at hj; rcases List.mem_cons.mp hj with rfl|h
      · exact sane
      · exact wf.sane _ h
    · rw [alloc,List.pairwise_cons]; exact ⟨apart,wf.apart⟩
  have keep : Borrowed m' p b := by
    refine ⟨borrow.small,fun h => ?_,fun i hi => ?_⟩
    · obtain ⟨j,hj,h1,h2⟩ := borrow.live h
      exact ⟨j,by rw [alloc]; exact List.mem_cons_of_mem _ hj,h1,h2⟩
    · obtain ⟨j,hj,h1,h2⟩ := borrow.live (by omega)
      rw [fresh.keep _ hj trivial _ (by unfold In; omega)]; exact borrow.bytes i hi
  refine ⟨wf',.bytes b p keep .nil,fun hz => ?_⟩
  have small := borrow.small
  have len : (BitVec.ofNat 64 b.size).toNat = b.size := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have endK := sane.2.2
  have addr : (offset q 24).toNat = q.toNat+24 := by rw [offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨k,by rw [alloc]; simp,write,by omega,by omega,fun x hx => ?_⟩
  have nz : b.size ≠ 0 := by omega
  obtain ⟨j,hj,h1,h2⟩ := borrow.live nz
  simp [xs,vs,inputPtrs,nz] at hx
  subst x; exact (apart j hj).symm.not_in (by unfold In; omega)

/-- From the successful guard and allocation to the actual call result. No
assumed inBounds, ArgsRep, Lent, or post-allocation WF premise. -/
theorem walsh_call (A : Allocator) (M : LLVMModule) (host : Hosts M plain)
    (s t : ExecState) (p q : Ptr) (a : Array UInt32) (wf : WF s.mem)
    (o : Object s.mem p 8 a.size (Walsh.slots a))
    (hit : evalOperand (ready s p a.size) (.reg "ok") = .bits .i1 1#1)
    (fresh : Fresh s.mem t.mem q (Walsh.slots a).size) (room : A.Room (4*a.size+32) t.mem) :
    let z := BitVec.ofNat 64 (Walsh.slots a).size
    ∃ F m', Fills t.mem (.buf (Walsh.slots (_root_.Walsh.walshHadamard a))) (offset q 24) z m' ∧
      ∀ f, F ≤ f → ∀ dst, runCallWith M f t (some dst) .ccc ptrTy plain.name
        (arguments (ready s p a.size) ++ [.ptr (offset q 24), .bits .i64 z]) A.oracle =
        .inr (bindReg {t with mem := m'} dst (.ptr (offset q 24))) := by
  intro z
  have accepted : accepts (BitVec.ofNat 64 a.size) = true := by
    change LLVMVal.bits .i1 (BitVec.ofBool (accepts (BitVec.ofNat 64 a.size))) = _ at hit
    cases e : accepts (BitVec.ofNat 64 a.size) <;> rw [e] at hit
    · contradiction
  have spec := (accepts_iff _).mp accepted
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (o.count_lt wf)] at spec
  obtain ⟨small,power⟩ := spec
  obtain ⟨ok,den,used⟩ := Walsh.callerK_correct (elt := .var 0) (bias := .lit 0) (e := id) (c := 0)
    (fun _ => rfl) (fun _ => rfl) a power small
  obtain ⟨wf',args,lent⟩ := fresh_args wf (o.borrow wf (by omega)) fresh
  rw [ready_args _ _ _ (o.count_lt wf)]
  have result := lower_into_correct A plain M (by decide) host t wf' args ok (used ▸ room) rfl lent
  change plain.denote _ = _ at den
  rw [den] at result
  exact result

#print axioms guard_sound
#print axioms walsh_guard
#print axioms walsh_call

end LeanNative.LoopABI
