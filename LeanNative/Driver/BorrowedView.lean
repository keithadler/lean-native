import LeanNative.Driver.LoopABI
import LeanNative.Roadmap.Loop.WalshProof
import Init.Data.Nat.Power2.Bitwise

namespace LeanNative.LoopABI
open Backend.TargetIR Backend.LLVMAst Loop

abbrev Ptr := BitVec 64
def offset (p : Ptr) (n : Nat) := BitVec.ofNat 64 (p.toNat+n)

/-- Runtime contract on entry. `stride` is one for ByteArray, eight for
immediate slots. No positivity or power-of-two assumption on the count. -/
structure Object (m : ByteMem) (p : Ptr) (stride n : Nat) (bytes : ByteArray) : Prop where
  live : ∃ k ∈ m.allocs, k.base = p.toNat ∧ 24 + bytes.size ≤ k.size
  aligned : p.toNat % 8 = 0
  header : ByteMem.bytesToNat? (m.readBytesAt (p.toNat+8) 8) = some n
  stride_pos : 0 < stride
  size : bytes.size = n*stride
  payload : Holds m (p.toNat+24) bytes

variable {m : ByteMem} {p : Ptr} {stride n : Nat} {b : ByteArray}

theorem Object.end_le (o : Object m p stride n b) (wf : WF m) :
    p.toNat+24+b.size ≤ 2^64 := by
  obtain ⟨k,hk,hp,hs⟩ := o.live
  have := (wf.sane k hk).2.2; omega

theorem Object.count_lt (o : Object m p stride n b) (wf : WF m) : n < 2^64 := by
  have := o.end_le wf; have := o.size; have := Nat.le_mul_of_pos_right n o.stride_pos; omega

theorem Object.borrow (o : Object m p stride n b) (wf : WF m) (small : n*stride < 2^63) :
    Borrowed m (offset p 24) b := by
  have last := o.end_le wf
  have eq (h : b.size ≠ 0) : (offset p 24).toNat = p.toNat+24 := by
    rw [offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨o.size ▸ small,fun h => ?_,fun i hi => ?_⟩
  · obtain ⟨k,hk,hp,hs⟩ := o.live
    rw [eq h]; exact ⟨k,hk,by omega,by omega⟩
  · rw [eq (by omega)]; exact o.payload i hi

theorem Object.header_access (o : Object m p stride n b) (wf : WF m) :
    accessCheck m (offset p 8) 8 8 false = none ∧
    loadVal m (offset p 8) (.int .i64) = .bits .i64 (BitVec.ofNat 64 n) := by
  have last := o.end_le wf
  have addr : (offset p 8).toNat = p.toNat+8 := by
    rw [offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k,hk,hp,hs⟩ := o.live
  have hc := access_ok wf hk (a := offset p 8) (n := 8) (by decide) (by omega) (by omega) false (by simp)
  have align : isAligned (offset p 8) 8 = true := by
    rw [isAligned,addr,show (p.toNat+8)%8 = 0 by have := o.aligned; omega]; rfl
  constructor
  · unfold accessCheck at *; rw [align]; rw [isAligned_one] at hc; exact hc
  · have ht : (m.readBytesAt (p.toNat+8) 8).take 8 = m.readBytesAt (p.toNat+8) 8 :=
      List.take_of_length_le (by rw [ByteMem.readBytesAt_length]; exact Nat.le_refl _)
    simp only [loadVal,deserializeVal,deserializeValAux,LLVMType.byteSize,addr,
      show IntWidth.i64.byteSize = 8 by rfl,ht,ByteMem.bytesToBv?,o.header,Option.map_some]
    rfl

def viewed (s : ExecState) (p : Ptr) (n : Nat) :=
  bindReg (bindReg (bindReg s "sz" (.ptr (offset p 8))) "n" (.bits .i64 (BitVec.ofNat 64 n)))
    "src" (.ptr (offset p 24))

theorem object_gep (rc : RunCall) (s : ExecState) (name arg : String) (i : Nat) (hi : i < 2^63)
    (h : evalOperand s (.reg arg) = .ptr p) :
    stepInstrBy rc s (.getelementptr name false (.int .i8) (.reg arg) [(.i64,.constInt .i64 (BitVec.ofNat 64 i))]) =
      .inr (bindReg s name (.ptr (offset p i))) := by
  have val : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have signed : bvSigned .i64 (BitVec.ofNat 64 i) = (i : Int) := by
    exact (bvSigned_eq .i64 _).trans ((toInt_small (v := BitVec.ofNat 64 i) (by omega)).trans (by rw [val]))
  rw [stepInstrBy,h]
  simp only [gepResult,List.any_cons,List.any_nil,evalOperand,isPoison,
    Bool.or_false,Bool.false_eq_true,ite_false,List.mapM_cons,List.mapM_nil,↓reduceDIte,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some,gepOffset,gepIndexSigned,signed,
    LLVMType.byteSize,IntWidth.byteSize,Bool.false_and]
  simp [offset,show ¬((p.toNat : Int) + i < 0) by omega]
  rw [show ((p.toNat : Int) + i).toNat = p.toNat+i by omega]

theorem arrayView_exec (rc : RunCall) (s : ExecState) (arg : String)
    (hs : arg ≠ "sz") (hn : arg ≠ "n") (h : evalOperand s (.reg arg) = .ptr p)
    (o : Object s.mem p stride n b) (wf : WF s.mem) :
    execInstrsBy rc s (arrayView (.reg arg)) = .inr (viewed s p n) := by
  let t := bindReg s "sz" (.ptr (offset p 8))
  let u := bindReg t "n" (.bits .i64 (BitVec.ofNat 64 n))
  have arg' : evalOperand u (.reg arg) = .ptr p := by
    simp only [u,t,evalOperand,lookup_bind_ne _ _ hn,lookup_bind_ne _ _ hs]; exact h
  have load : stepInstrBy rc t (.load "n" false (.int .i64) (.reg "sz") 8) = .inr u := by
    obtain ⟨hc,hl⟩ := o.header_access wf
    simp only [stepInstrBy,show evalOperand t (.reg "sz") = .ptr (offset p 8) from rfl,
      show effectiveAlign (.int .i64) 8 = 8 from rfl,show (LLVMType.int .i64).byteSize = 8 from rfl,
      show t.mem = s.mem from rfl,hc,hl]; rfl
  have a := object_gep rc s "sz" arg 8 (by decide) h
  have c := object_gep rc u "src" arg 24 (by decide) arg'
  change execInstrsBy rc s [.getelementptr "sz" false (.int .i8) (.reg arg) [(.i64,.constInt .i64 8#64)],
    .load "n" false (.int .i64) (.reg "sz") 8,
    .getelementptr "src" false (.int .i8) (.reg arg) [(.i64,.constInt .i64 24#64)]] = _
  rw [execInstrsBy,a]; change execInstrsBy rc t _ = _
  rw [execInstrsBy,load]; change execInstrsBy rc u _ = _
  rw [execInstrsBy,c]; rfl

theorem exec_append (rc : RunCall) {s t : ExecState} {a : List LLVMInstr} (b : List LLVMInstr)
    (h : execInstrsBy rc s a = .inr t) : execInstrsBy rc s (a++b) = execInstrsBy rc t b := by
  induction a generalizing s with
  | nil => simp [execInstrsBy] at h; subst t; rfl
  | cons i l ih =>
    rw [List.cons_append,execInstrsBy]; rw [execInstrsBy] at h
    cases e : stepInstrBy rc s i <;> simp only [e] at h ⊢
    · contradiction
    · exact ih h

def payloadArgs (p : Ptr) (b : ByteArray) : List LLVMVal :=
  [.ptr (offset p 24),.bits .i64 (BitVec.ofNat 64 b.size)]

/-- Composable argument rule, including the zero-length one-past-end case. -/
theorem Object.cons (o : Object m p stride n b) (wf : WF m) (small : n*stride < 2^63)
    {ps xs vs} (tail : ArgsRep m ps xs vs) :
    ArgsRep m (.bytes :: ps) (.bytes b :: xs) (payloadArgs p b ++ vs) :=
  .bytes b _ (o.borrow wf small) tail

/-- Each rule supplies its own size/content invariant. The common code proves
the actual header read, address arithmetic, preservation and argument prefix. -/
theorem guard_sound (rc : RunCall) (s : ExecState) (arg : String)
    (hs : arg ≠ "sz") (hn : arg ≠ "n") (h : evalOperand s (.reg arg) = .ptr p)
    (o : Object s.mem p stride n b) (wf : WF s.mem) (k : K) {ps xs vs} (params : k.params = .bytes :: ps)
    (tail : ArgsRep s.mem ps xs vs) (guard : Ptr → Bool)
    (rule : ∀ count : Ptr, count.toNat = n → guard count = true →
      n*stride < 2^63 ∧ k.inBounds (.bytes b :: xs) = true) :
    ∃ t, execInstrsBy rc s (arrayView (.reg arg)) = .inr t ∧ t.mem = s.mem ∧ WF t.mem ∧
      evalOperand t (.reg "n") = .bits .i64 (BitVec.ofNat 64 n) ∧
      evalOperand t (.reg "src") = .ptr (offset p 24) ∧
      (guard (BitVec.ofNat 64 n) = true →
        ArgsRep t.mem k.params (.bytes b :: xs) (payloadArgs p b ++ vs) ∧ k.inBounds (.bytes b :: xs) = true) := by
  refine ⟨_,arrayView_exec rc s arg hs hn h o wf,rfl,wf,rfl,rfl,fun hit => ?_⟩
  obtain ⟨small,ok⟩ := rule _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (o.count_lt wf)]) hit
  rw [params]; exact ⟨o.cons wf small tail,ok⟩

/-- Local safety obligations. A loop invariant can depend on all registers
and memory; it is checked at the loop's actual dynamic trip count. -/
def Safe (inp : Nat → ByteArray) : Stmt → St → Prop
  | .seq a b,s => Safe inp a s ∧ Safe inp b (a.exec inp s)
  | .load w _ src off,s => (off.eval s.vars).toNat + w.byteSize ≤ (src.get inp s).size
  | .store w j off _,s => (off.eval s.vars).toNat + w.byteSize ≤ (s.bufs.get j).size
  | .vload l w _ src off,s => (off.eval s.vars).toNat + l*w.byteSize ≤ (src.get inp s).size ∧ laneOk l w
  | .prefetch src off _,s => (off.eval s.vars).toNat < (src.get inp s).size
  | .vstore l w j off _,s => (off.eval s.vars).toNat + l*w.byteSize ≤ (s.bufs.get j).size ∧ laneOk l w
  | .ite c a b,s => if truth (c.eval s.vars) then Safe inp a s else Safe inp b s
  | .alloc j size body,s => (size.eval s.vars).toNat < 2^63 ∧ Safe inp body (s.push j (size.eval s.vars).toNat)
  | .for_ x lo hi step body,s =>
    let l := (lo.eval s.vars).toNat
    let h := (hi.eval s.vars).toNat
    let d := (step.eval s.vars).toNat
    d ≠ 0 ∧ h+d ≤ 2^64 ∧ ∃ P : Nat → St → Prop, P 0 s ∧
      ∀ k t, k < trip l h d → P k t →
        let u := t.setVar (.i64,x) (BitVec.ofNat 64 (l+k*d))
        Safe inp body u ∧ P (k+1) (body.exec inp u)
  | .while_ fuel cond body,s =>
    ∃ P : Nat → St → Prop, P (fuel.eval s.vars).toNat s ∧
      (∀ t, P 0 t → truth (cond.eval t.vars) = false) ∧
      ∀ k t, P (k+1) t → truth (cond.eval t.vars) → Safe inp body t ∧ P k (body.exec inp t)
  | _,_ => True

theorem safe_exec (inp : Nat → ByteArray) (c : Stmt) (s : St) (ok : s.ok = true)
    (safe : Safe inp c s) : (c.exec inp s).ok = true := by
  induction c generalizing s with
  | skip | set | vset | lane => exact ok
  | seq a b ha hb => exact hb _ (ha _ ok safe.1) safe.2
  | load | vload | prefetch => simp only [Safe] at safe; simp [Stmt.exec,St.setVar,St.need,ok,safe]
  | store | vstore => simp only [Safe] at safe; simp [Stmt.exec,ok,safe]
  | ite c a b ha hb =>
    simp only [Safe] at safe; simp only [Stmt.exec]; split at safe <;> rename_i h
    · rw [ite_eq_left h]; exact ha _ ok safe
    · rw [ite_eq_right h]; exact hb _ ok safe
  | alloc j size body ih => exact ih _ (by simp [St.push,ok,safe.1]) safe.2
  | for_ x lo hi step body ih =>
    simp only [Safe] at safe
    obtain ⟨hd,hw,P,init,next⟩ := safe
    simp only [Stmt.exec,need_true _ (decide_eq_true (And.intro hd hw)),setVar_ok]
    exact (loop_inv (P := fun i t => t.ok = true ∧ P i t) _ _ s ⟨ok,init⟩
      (fun i t hi ht => by
        obtain ⟨good,post⟩ := next i t hi ht.2
        exact ⟨ih _ ht.1 good,post⟩)).1
  | while_ fuel cond body ih =>
    obtain ⟨P,init,done,next⟩ := safe
    simp only [Stmt.exec]
    generalize (fuel.eval s.vars).toNat = k at init ⊢
    induction k generalizing s with
    | zero => simp [whileLoop,St.need,done s init,ok]
    | succ k rec =>
      rw [whileLoop]; split
      · rename_i h; obtain ⟨safe',post⟩ := next _ _ init h
        exact rec _ (ih _ ok safe') post
      · exact ok

theorem checked_guard (rc : RunCall) (s : ExecState) (arg : String)
    (hs : arg ≠ "sz") (hn : arg ≠ "n") (h : evalOperand s (.reg arg) = .ptr p)
    (o : Object s.mem p stride n b) (wf : WF s.mem) (k : K) {ps xs vs} (params : k.params = .bytes :: ps)
    (tail : ArgsRep s.mem ps xs vs) (guard : Ptr → Bool)
    (rule : ∀ count : Ptr, count.toNat = n → guard count = true →
      let args := Arg.bytes b :: xs
      n*stride < 2^63 ∧ (k.start args).ok = true ∧ Safe (inputBuf args) k.body (k.start args)) :
    ∃ t, execInstrsBy rc s (arrayView (.reg arg)) = .inr t ∧ t.mem = s.mem ∧ WF t.mem ∧
      evalOperand t (.reg "n") = .bits .i64 (BitVec.ofNat 64 n) ∧
      evalOperand t (.reg "src") = .ptr (offset p 24) ∧
      (guard (BitVec.ofNat 64 n) = true →
        ArgsRep t.mem k.params (.bytes b :: xs) (payloadArgs p b ++ vs) ∧ k.inBounds (.bytes b :: xs) = true) := by
  apply guard_sound rc s arg hs hn h o wf k params tail guard
  intro count hc hit
  obtain ⟨small,start,localSafe⟩ := rule count hc hit
  exact ⟨small,safe_exec _ _ _ start localSafe⟩

end LeanNative.LoopABI
