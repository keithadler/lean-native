import LeanNative.Roadmap.Loop.WrapView
import LeanNative.Roadmap.Loop.WrapWitness
import LeanNative.Roadmap.Loop.OwnStream

/-!
# A function that overwrites its message if nobody else has it is correct

`Asks` is what is assumed about `lean_native_rt_is_exclusive_obj`: the answer 1 means that the caller's
reference is the only one, and that the object may be written.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots size_slots)
open LeanNative.InPlace (quiet)
open LeanNative.KRules (q)

/-- `Steps.call` for a call with an extension attribute on the result. -/
theorem Steps.callExt {M : LLVMModule} {O : Oracle} {st st' : ExecState} {dst : Option RegName} {ty : LLVMType} {g : GlobalSym}
    {args : List (LLVMType × Operand)} {vs : List LLVMVal} {e : Option ParamAttr}
    (ha : args.map (fun a => evalTypedOperand st a.1 a.2) = vs) (h : Calls M O st dst ty g vs st')
    (ht : (ty == pclTy) = false := by first | rfl | simp [pclTy] | decide)
    (hu : (ty == cmpTy) = false := by first | rfl | simp [cmpTy] | decide) :
    Steps M O st [.call dst ty g args .ccc e] st' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F, fun f hf => ?_⟩
  simp only [execInstrsBy, stepInstrBy, ha, ht, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, RC, h f hf]

/-- **Assumption**: `lean_native_rt_is_exclusive_obj`.
* `ask`: for an object to which the caller has a reference, the call answers and changes nothing. If the
  answer is 1, the caller has no other reference to the object, and its block may be written.
* `write`: references are a matter of the headers. A write that keeps the first 24 bytes of every block
  leaves them good. (`Refs` speaks about objects without pointers in them.) -/
structure Asks (A : Allocator) (D : Drops A) : Prop where
  ask : ∀ {m p ps}, WF m → D.Refs m (p :: ps) → ∃ b : BitVec 8,
    A.oracle isExclusive [.ptr p] m = some ⟨some (.bits .i8 b), m⟩ ∧
    (b = 1 → p ∉ ps ∧ ∃ k ∈ m.allocs, k.base = p.toNat ∧ k.writable = true)
  write : ∀ {m m' ps}, D.Refs m ps → m'.allocs = m.allocs →
    (∀ k ∈ m.allocs, ∀ a, In a k → a < k.base + 24 → m'.readByte a = m.readByte a) → D.Refs m' ps

/-! ## The entry block -/

/-- The sizes that the entry block accepts. -/
def ownHit (n : Nat) : Bool := decide (n % 64 = 0) && decide (n < 2 ^ 63)

theorem ownTest_eval {env : Env} {n : Nat} (hn : n < 2 ^ 64) (he : env.get (.i64, 2) = BitVec.ofNat 64 n) :
    truth (ownTest.eval env) = ownHit n := by
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine (truth_andE _ _ _).trans (congr (congrArg and ((truth_ofBool _).trans ?_)) ((truth_ofBool _).trans ?_))
  · show ((show BitVec 64 from env.get (.i64, 2)) &&& 63#64 == 0#64) = _
    rw [show (show BitVec 64 from env.get (.i64, 2)) = BitVec.ofNat 64 n from he, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and, e]
    show n &&& (2 ^ 6 - 1) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  · show BitVec.ult (show BitVec 64 from env.get (.i64, 2)) (BitVec.ofNat 64 (2 ^ 63)) = _
    rw [show (show BitVec 64 from env.get (.i64, 2)) = BitVec.ofNat 64 n from he]
    show decide ((BitVec.ofNat 64 n).toNat < _) = _
    rw [e]; rfl

/-- The state after the entry block. -/
structure Asked (st s s' : ExecState) (a b p : Ptr) (n : Nat) : Prop where
  run : ∀ rc, execInstrsBy rc s Owned.entry.body = .inr s'
  mem : s'.mem = st.mem
  globals : s'.globals = st.globals
  key : evalOperand s' (reg 0) = .ptr a
  nonce : evalOperand s' (reg 1) = .ptr b
  msg : evalOperand s' (reg 2) = .ptr p
  size : evalOperand s' (reg 4) = .bits .i64 (BitVec.ofNat 64 n)
  test : ∃ x, evalOperand s' ownCode.op = .bits .i1 x ∧ truth x = ownHit n

theorem ownCode_le : 5 ≤ ownCode.n := by decide

theorem asked_ok {st : ExecState} {v : Owned} {a b p : Ptr} {msg : ByteArray} (hm : WF st.mem)
    (h : Object st.mem p 1 msg.size msg) : ∃ s s',
    bindArgs { mem := st.mem, globals := st.globals } (wrapOwn v).params [.ptr a, .ptr b, .ptr p] = some s ∧
      Asked st s s' a b p msg.size := by
  let s0 : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr a)
  let s1 : ExecState := bindReg s0 (rn 1) (.ptr b)
  let s : ExecState := bindReg s1 (rn 2) (.ptr p)
  have r2 : evalOperand s (reg 2) = .ptr p := eval_reg_bind _ _ _
  have r1 : evalOperand s (reg 1) = .ptr b := (eval_reg_bind_ne s1 _ (by decide)).trans (eval_reg_bind s0 _ _)
  have r0 : evalOperand s (reg 0) = .ptr a :=
    (eval_reg_bind_ne s1 _ (by decide)).trans ((eval_reg_bind_ne s0 _ (by decide)).trans (eval_reg_bind _ _ _))
  obtain ⟨s3, f3, e3⟩ := count_ok (st := s) (n := 3) hm h r2
  have vb : VBound 5 ownVars := (zero_bound 5).set (.i64, 2) (.reg _ _ (by decide))
  let env : Env := Env.set [] (.i64, 2) (BitVec.ofNat 64 msg.size)
  have vr : VRel ownVars env s3 := (zero_rel s3).set (.i64, 2) (b := BitVec.ofNat 64 msg.size) e3
  obtain ⟨s4, f4, e4⟩ := (lowerE_ok ownTest vb vr).fresh
  have g := f3.append f4 (by decide)
  have hn : msg.size < 2 ^ 64 := by have := h.end_le hm; omega
  exact ⟨s, s4, rfl, fun rc => g.run rc, g.mem, g.globals, ((Op.reg (n := 3) 0 (by decide)).eval g.frame).trans r0,
    ((Op.reg (n := 3) 1 (by decide)).eval g.frame).trans r1,
    ((Op.reg (n := 3) 2 (by decide)).eval g.frame).trans r2,
    ((Op.reg (n := 5) 4 (by decide)).eval f4.frame).trans e3, _, e4, ownTest_eval hn (Env.get_set_same ..)⟩

/-! ## The function -/

structure Owned.Linked (v : Owned) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == v.name) = some (wrapOwn v)
  name : reserved.contains v.name = false
  ext : M.fns.find? (fun f => f.name == isExclusive) = none

theorem Owned.placed_links {v : Owned} {k k' : K} {M : LLVMModule} (h : v.placed k k' M = true) :
    v.inner.placed k M = true ∧ v.Linked M ∧ v.kernel = k'.name ∧ Hosts M k' := by
  simp only [Owned.placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have := (Desc.placed_links h1).2
  exact ⟨h1, ⟨h2, h5, h6⟩, h4, h3, this.calloc, this.free⟩

/-- A call, up to the end of the entry block. -/
theorem own_enter {v : Owned} {M : LLVMModule} (hL : v.Linked M) {O : Oracle} {st s s' : ExecState}
    {a b p : Ptr} {n : Nat}
    (hb : bindArgs { mem := st.mem, globals := st.globals } (wrapOwn v).params [.ptr a, .ptr b, .ptr p] = some s)
    (hE : Asked st s s' a b p n) (f : Nat) (dst : RegName) {res : CalleeRes}
    (h : execBlockBy (RC M O (f + 1)) (wrapOwn v) (f + 1) { s' with prevBlock := some "entry" }
      (if ownHit n then v.ask else v.fallback) = res) :
    runCallWith M (f + 2) st (some dst) .ccc ptrTy v.name [.ptr a, .ptr b, .ptr p] O = handBack st dst res := by
  obtain ⟨n1, n2⟩ := intrinsic_none hL.name [.ptr a, .ptr b, .ptr p]
  have hcc : ((wrapOwn v).cc != CallingConv.ccc) = false := rfl
  obtain ⟨x, hx, ht⟩ := hE.test
  have h6 : execBlockBy (RC M O (f + 1)) (wrapOwn v) (f + 2) s Owned.entry = res := by
    rw [execBlock_eq (st' := s') (hE.run _)]
    show stepTerm _ _ _ _ (.condBr ownCode.op "ask" "fallback") s' = _
    simp only [stepTerm, hx]
    rw [← ht] at h
    cases hy : x == 1#1 with
    | true => rw [show truth x = true from hy] at h; exact h
    | false => rw [show truth x = false from hy] at h; exact h
  exact run_fn (r := .words (.lit 0)) n1 n2 hL.self hcc rfl hb h6

/-- **If the size is refused, calling the function is calling the original one.** -/
theorem own_fallback {v : Owned} {M : LLVMModule} (hL : v.Linked M) (O : Oracle) (st : ExecState)
    {a b p : Ptr} {msg : ByteArray} (hm : WF st.mem) (h : Object st.mem p 1 msg.size msg)
    (hg : ownHit msg.size = false) (f : Nat) (dst : RegName) :
    runCallWith M (f + 2) st (some dst) .ccc ptrTy v.name [.ptr a, .ptr b, .ptr p] O =
      runCallWith M (f + 1) st (some dst) .ccc ptrTy v.inner.old [.ptr a, .ptr b, .ptr p] O := by
  obtain ⟨s, s', hs, hE⟩ := asked_ok (v := v) (a := a) (b := b) hm h
  have hargs : ownArgs.map
      (fun a => evalTypedOperand { s' with prevBlock := some "entry" } a.1 a.2) = [.ptr a, .ptr b, .ptr p] := by
    show [evalOperand s' (reg 0), evalOperand s' (reg 1), evalOperand s' (reg 2)] = _
    rw [hE.key, hE.nonce, hE.msg]
  rcases call_shape M O (f + 1) ptrTy rfl v.inner.old [.ptr a, .ptr b, .ptr p] st.mem st.globals with
    ⟨o, h1, h2⟩ | ⟨r, m', h2⟩
  · have := h2 { s' with prevBlock := some "entry" } "old" hE.mem hE.globals
    rw [h2 st dst rfl rfl]
    refine (own_enter hL hs hE f dst (res := match o with
      | .ub msg => .ub msg | _ => .outOfFuel) ?_).trans ?_
    · rw [hg]
      show execBlockBy _ _ _ _ v.fallback = _
      simp only [execBlockBy, Owned.fallback, evalPhis, commitPhis, List.map_nil, List.foldl_nil, execInstrsBy,
        stepInstrBy, hargs, show (ptrTy == pclTy) = false from rfl, show (ptrTy == cmpTy) = false from rfl, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false, RC, this]
      cases o with
      | returned rv => exact absurd rfl (h1 rv)
      | ub => rfl
      | outOfFuel => rfl
    · cases o with
      | returned rv => exact absurd rfl (h1 rv)
      | ub => rfl
      | outOfFuel => rfl
  · have := h2 { s' with prevBlock := some "entry" } "old" hE.mem hE.globals
    rw [h2 st dst rfl rfl]
    refine own_enter hL hs hE f dst (res := .returned (some r) m') ?_
    rw [hg]
    show execBlockBy _ _ _ _ v.fallback = _
    simp only [execBlockBy, Owned.fallback, evalPhis, commitPhis, List.map_nil, List.foldl_nil, execInstrsBy,
      stepInstrBy, hargs, show (ptrTy == pclTy) = false from rfl, show (ptrTy == cmpTy) = false from rfl, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, RC, this]
    have e : ∀ (t : ExecState), evalOperand t (.reg "old") = r →
        evalTypedOperand t ptrTy (.reg "old") = r := fun t h => h
    rw [e _ (by simp [evalOperand])]
    rfl

/-! ## The two results -/

/-- **What a call does that gives the message away and returns `out`.** Either the object of the message
itself is returned: `out` is in its place, the caller has the reference to it, and no block is new. Or a
new object is returned, and the reference to the message is given back. In both cases all blocks but that
of the message are as before. -/
def Hands (A : Allocator) (R : Runtime A) (M : LLVMModule) (st : ExecState) (name : String)
    (vs : List LLVMVal) (p : Ptr) (rest : List Ptr) (out : ByteArray) : Prop :=
  ∃ r m', ((r = p ∧ p ∉ rest ∧ Object m' p 1 out.size out ∧ R.refs.Refs m' (p :: rest) ∧
        m'.allocs = st.mem.allocs) ∨
      (New st.mem m' r 1 248 1 out.size out ∧ R.refs.Refs m' rest)) ∧
    Kept st.mem m' [p] rest ∧ WF m' ∧ ∃ F, ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc ptrTy name vs A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr r))

/-- The two arrays are in other blocks than the message: their sizes are different. -/
theorem other_block {m : ByteMem} (hm : WF m) {a p : Ptr} {x : Array UInt32} {msg : ByteArray}
    (ha : Object m a 8 x.size (slots x)) (hp : Object m p 1 msg.size msg) (hn : x.size ≠ msg.size)
    (h0 : (slots x).size ≠ 0) {k : AllocBlock} (hk : k ∈ m.allocs) (hb : k.base = p.toNat) :
    ¬ In (offset a 24).toNat k := by
  intro hin
  obtain ⟨k', a1, a2, a3⟩ := ha.live
  have last := (hm.sane k' a1).2.2
  have e : (offset a 24).toNat = a.toNat + 24 := by
    rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e] at hin
  obtain rfl := hm.eq_of_in hk a1 hin ⟨by omega, by omega⟩
  have hh := ha.header
  rw [show a.toNat = p.toNat by omega, hp.header] at hh
  exact hn (Option.some.inj hh).symm

/-- What the kernel in place leaves. -/
theorem own_mem {A : Allocator} {R : Runtime A} (Q : Asks A R.refs) {m m' : ByteMem} (hm : WF m) {p : Ptr}
    {msg out : ByteArray} (hp : Object m p 1 msg.size msg) (small : msg.size < 2 ^ 63) {rest : List Ptr}
    (href : R.refs.Refs m (p :: rest)) (hn : p ∉ rest)
    (hf : Fills m (.buf out) (offset p 24) (BitVec.ofNat 64 msg.size) m') :
    Object m' p 1 out.size out ∧ R.refs.Refs m' (p :: rest) ∧ Kept m m' [p] rest ∧ WF m' := by
  obtain ⟨al, other, _, e, hz, hh⟩ := hf
  cases e
  have zn : (BitVec.ofNat 64 msg.size).toNat = msg.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [zn] at other hz
  obtain ⟨k, k1, k2, k3⟩ := hp.live
  have last := (hm.sane k k1).2.2
  have e24 : msg.size ≠ 0 → (offset p 24).toNat = p.toNat + 24 := fun h => by
    rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- only the bytes of the message change
  have out : ∀ k' ∈ m.allocs, ∀ a, In a k' → ¬ (p.toNat + 24 ≤ a ∧ a < p.toNat + 24 + msg.size) →
      m'.readByte a = m.readByte a := fun k' hk' a ha hx => other k' hk' a ha fun h => by
    have h0 : msg.size ≠ 0 := by omega
    rw [e24 h0] at h; exact hx h
  have far : ∀ k' ∈ m.allocs, k'.base ≠ p.toNat → ∀ a, In a k' → m'.readByte a = m.readByte a :=
    fun k' hk' hb a ha => out k' hk' a ha fun h => by
      have := base_unique hm hk' k1 (by omega)
      unfold Apart at this; unfold In at ha; omega
  refine ⟨⟨⟨k, al ▸ k1, k2, by omega⟩, hp.aligned, ?_, by decide, (Nat.mul_one _).symm, fun i hi => ?_⟩,
    Q.write href al fun k' hk' a ha hx => ?_, fun k' hk' => ⟨fun hb => ⟨al ▸ hk', far k' hk' ?_⟩, ?_⟩, hm.same al⟩
  · rw [hz, readBytes_congr fun a x y => out k k1 a ⟨by omega, by omega⟩ (by omega)]; exact hp.header
  · have := hh i hi
    rw [e24 (by omega)] at this; exact this
  · by_cases hb : k'.base = p.toNat
    · exact out k' hk' a ha (by omega)
    · exact far k' hk' hb a ha
  · exact Ne.symm (hb p (List.mem_singleton.mpr rfl))
  · rintro ⟨x, hx, e⟩
    exact ⟨al ▸ hk', fun a ha _ => far k' hk' (fun h => hn (BitVec.eq_of_toNat_eq (e.trans h) ▸ hx)) a ha⟩

/-- Reading registers below the first new one. -/
theorem past {t : ExecState} {j n : Nat} {v w : LLVMVal} (h : evalOperand t (reg j) = w) (hn : j < n) :
    evalOperand (bindReg t (rn n) v) (reg j) = w := (eval_reg_bind_ne _ _ (by omega)).trans h

/-- **If the size is accepted**, the function works on the message itself if it has the only reference to
it, and otherwise calls the function that makes a new object. -/
theorem own_fast {A : Allocator} (R : Runtime A) (Q : Asks A R.refs) {v : Owned} {k' : K} {M : LLVMModule}
    (hL : v.Linked M) (hk : v.kernel = k'.name) (hM : Hosts M k') (hc : k'.check = true)
    (hp : k'.params = [.bytes, .bytes, .word .i64]) (ho : k'.out.isInto = true)
    (st : ExecState) {a b p : Ptr} {key nonce : Array UInt32} {msg out : ByteArray} (hm : WF st.mem)
    (oa : Object st.mem a 8 key.size (slots key)) (ob : Object st.mem b 8 nonce.size (slots nonce))
    (op : Object st.mem p 1 msg.size msg) (hg : ownHit msg.size = true)
    (z0 : (slots key).size = v.size0) (z1 : (slots nonce).size = v.size1)
    (n0 : key.size ≠ msg.size ∧ (slots key).size ≠ 0 ∧ key.size < 2 ^ 60)
    (n1 : nonce.size ≠ msg.size ∧ (slots nonce).size ≠ 0 ∧ nonce.size < 2 ^ 60)
    {rest : List Ptr} (href : R.refs.Refs st.mem (p :: rest))
    (hrun : let u := k'.runOn (ownArgsOf (slots key) (slots nonce) msg.size) msg
      u.ok = true ∧ u.used = 0 ∧ u.bufs.get 0 = out)
    (room : A.Room 0 st.mem)
    (hin : ∀ s : ExecState, s.mem = st.mem →
      Hands A R M s v.inner.name [.ptr a, .ptr b, .ptr p] p rest out) :
    Hands A R M st v.name [.ptr a, .ptr b, .ptr p] p rest out := by
  obtain ⟨s, s', hs, hE⟩ := asked_ok (v := v) (a := a) (b := b) hm op
  have small : msg.size < 2 ^ 63 := by
    simp only [ownHit, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.2
  have le := ownCode_le
  let s0 : ExecState := { s' with prevBlock := some "entry" }
  obtain ⟨x, ask, one⟩ := Q.ask hm href
  let t1 : ExecState := bindReg s0 (rn ownCode.n) (.bits .i8 x)
  let t : ExecState := bindReg t1 (rn (ownCode.n + 1)) (.bits .i1 (BitVec.ofBool (x == 1#8)))
  have tm : t.mem = st.mem := hE.mem
  have keep : ∀ {j w}, j < 5 → evalOperand s' (reg j) = w → evalOperand t (reg j) = w :=
    fun hj h => past (past h (by omega)) (by omega)
  obtain ⟨i1, i2⟩ := intrinsic_none (g := isExclusive) (by decide) [.ptr p]
  have c1 : Steps M A.oracle s0 v.ask.body t := by
    refine (Steps.callExt (args := [(ptrTy, reg 2)]) (vs := [.ptr p]) (st' := t1) (by
        show [evalOperand s' (reg 2)] = _; rw [hE.msg]) ?_).append
      (.one fun rc => step_icmp rc t1 _ .eq .i8 (x := x) (y := 1#8) (eval_reg_bind _ _ _) rfl)
    have := Calls.ext (M := M) (O := A.oracle) (st := s0) (dst := some (rn ownCode.n)) (ty := .int .i8)
      i1 i2 hL.ext (v := .bits .i8 x) (m := st.mem) (by show A.oracle _ _ s'.mem = _; rw [hE.mem]; exact ask)
    have e : back s0 (some (rn ownCode.n)) (.int .i8) (some (.bits .i8 x)) st.mem = t1 := by
      show bindReg { s0 with mem := st.mem } _ _ = _
      rw [← hE.mem]
    rw [← e]; exact this
  have ct : evalOperand t (reg (ownCode.n + 1)) = .bits .i1 (BitVec.ofBool (x == 1#8)) := eval_reg_bind _ _ _
  -- from the end of the second block to the call
  have finish : ∀ {b' : LLVMBlock} {r : Ptr} {m' : ByteMem},
      findBlock (wrapOwn v) (if BitVec.ofBool (x == 1#8) == 1#1 then "own" else "new") = some b' →
      Ends M A.oracle (wrapOwn v) { t with prevBlock := some "ask" } b' (.returned (some (.ptr r)) m') →
      ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy v.name [.ptr a, .ptr b, .ptr p]
        A.oracle = .inr (bindReg { st with mem := m' } dst (.ptr r)) := by
    intro b' r m' hf he
    obtain ⟨F, hF⟩ := Ends.cond (fn := wrapOwn v) (b := v.ask) rfl c1 ct rfl hf he
    refine ⟨F + 2, fun f hf dst => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    refine own_enter hL hs hE f dst (res := .returned (some (.ptr r)) m') ?_
    rw [hg]
    exact hF (f + 1) (f + 1) (by omega) (by omega)
  let t' : ExecState := { t with prevBlock := some "ask" }
  have tm' : t'.mem = st.mem := tm
  by_cases hx : x = 1#8
  · subst hx
    obtain ⟨hn, kb, k1, k2, k3⟩ := one rfl
    obtain ⟨kb', l1, l2, l3⟩ := op.live
    obtain rfl := hm.eq_of_base k1 l1 (k2.trans l2.symm)
    have last := (hm.sane kb k1).2.2
    have ba := oa.borrow hm (by omega)
    have bb := ob.borrow hm (by omega)
    have bp := op.borrow hm (by omega)
    have zn : BitVec.ofNat 64 (slots key).size = BitVec.ofNat 64 v.size0 := by rw [z0]
    have zn' : BitVec.ofNat 64 (slots nonce).size = BitVec.ofNat 64 v.size1 := by rw [z1]
    -- the three pointers
    let u1 : ExecState := bindReg t' (rn ownN) (.ptr (offset a 24))
    let u2 : ExecState := bindReg u1 (rn (ownN + 1)) (.ptr (offset b 24))
    let u : ExecState := bindReg u2 (rn (ownN + 2)) (.ptr (offset p 24))
    have um : u.mem = st.mem := tm
    have low : ∀ {j w}, j < 5 → evalOperand s' (reg j) = w → evalOperand t' (reg j) = w :=
      fun hj h => keep hj h
    have nn : 5 ≤ ownN := Nat.le_trans le (Nat.le_add_right _ 2)
    have lowu : ∀ {j w}, j < 5 → evalOperand s' (reg j) = w → evalOperand u (reg j) = w :=
      fun hj h => past (past (past (low hj h) (by omega)) (by omega)) (by omega)
    have g1 : ∀ rc, stepInstrBy rc t' (gep ownN (reg 0) (c64 24)) = .inr u1 :=
      fun rc => gep_const rc t' _ (by decide) (low (by decide) hE.key)
    have g2 : ∀ rc, stepInstrBy rc u1 (gep (ownN + 1) (reg 1) (c64 24)) = .inr u2 :=
      fun rc => gep_const rc u1 _ (by decide) (past (low (by decide) hE.nonce) (by omega))
    have g3 : ∀ rc, stepInstrBy rc u2 (gep (ownN + 2) (reg 2) (c64 24)) = .inr u :=
      fun rc => gep_const rc u2 _ (by decide) (past (past (low (by decide) hE.msg) (by omega)) (by omega))
    have e0 : evalOperand u (reg ownN) = .ptr (offset a 24) :=
      past (past (eval_reg_bind _ _ _) (by omega)) (by omega)
    have e1 : evalOperand u (reg (ownN + 1)) = .ptr (offset b 24) := past (eval_reg_bind _ _ _) (by omega)
    have e2 : evalOperand u (reg (ownN + 2)) = .ptr (offset p 24) := eval_reg_bind _ _ _
    -- the kernel
    obtain ⟨r1, r2, r3⟩ := hrun
    have args : ArgsRep u.mem k'.params (ownArgsOf (slots key) (slots nonce) msg.size)
        [.ptr (offset a 24), .bits .i64 (BitVec.ofNat 64 (slots key).size), .ptr (offset b 24),
          .bits .i64 (BitVec.ofNat 64 (slots nonce).size), .bits .i64 (BitVec.ofNat 64 msg.size)] := by
      rw [um, hp]; exact .bytes _ _ ba (.bytes _ _ bb (.word .i64 _ .nil))
    have handed : Handed u.mem (ownArgsOf (slots key) (slots nonce) msg.size)
        [.ptr (offset a 24), .bits .i64 (BitVec.ofNat 64 (slots key).size), .ptr (offset b 24),
          .bits .i64 (BitVec.ofNat 64 (slots nonce).size), .bits .i64 (BitVec.ofNat 64 msg.size)]
        (offset p 24) msg := by
      rw [um]
      refine ⟨bp.bytes, fun h0 => ⟨kb, k1, k3, ?_, ?_, fun q hq => ?_⟩⟩
      · rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [ownArgsOf, inputPtrs, n0.2.1, n1.2.1, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact other_block hm oa op n0.1 n0.2.1 k1 k2
        · exact other_block hm ob op n1.1 n1.2.1 k1 k2
    obtain ⟨F, m', f1, f2⟩ := lower_on_correct A k' M hc hM u (um ▸ hm) args r1 (by rw [r2, um]; exact room) ho handed
    rw [um, show k'.denoteOn _ msg = out from r3] at f1
    obtain ⟨o1, o2, o3, o4⟩ := own_mem Q hm op small href hn f1
    refine ⟨p, m', .inl ⟨rfl, hn, o1, o2, f1.1⟩, o3, o4, finish (b' := v.own) rfl ?_⟩
    have c2 : Steps M A.oracle t' v.own.body (bindReg { u with mem := m' } (rn (ownN + 3)) (.ptr (offset p 24))) := by
      refine .cons g1 (.cons g2 (.cons g3 (Steps.call (vs := [.ptr (offset a 24),
        .bits .i64 (BitVec.ofNat 64 (slots key).size), .ptr (offset b 24),
        .bits .i64 (BitVec.ofNat 64 (slots nonce).size), .bits .i64 (BitVec.ofNat 64 msg.size)] ++
        [.ptr (offset p 24), .bits .i64 0]) ?_ ?_)))
      · rw [zn, zn']
        show [evalOperand u (reg ownN), _, evalOperand u (reg (ownN + 1)), _, evalOperand u (reg 4),
          evalOperand u (reg (ownN + 2)), _] = _
        rw [e0, e1, e2, lowu (by decide) hE.size]; rfl
      · refine ⟨F, fun f hf => ?_⟩
        have := f2 f hf (rn (ownN + 3))
        rw [← hk] at this
        have ty : k'.out.ty = ptrTy := by
          cases h : k'.out with
          | into _ => rfl
          | _ => rw [h] at ho; cases ho
        rw [ty] at this; exact this
    refine Ends.ret (st' := bindReg { u with mem := m' } (rn (ownN + 3)) (.ptr (offset p 24)))
      (rv := some (.ptr p)) rfl c2 fun rc f => ?_
    show CalleeRes.returned (some (evalOperand _ (reg 2))) _ = _
    rw [past (t := { u with mem := m' }) (w := .ptr p) (lowu (j := 2) (by decide) hE.msg) (by omega)]
  · have hb : (x == 1#8) = false := by rw [beq_eq_false_iff_ne]; exact hx
    obtain ⟨r, m', h1, h2, h3, F, h4⟩ := hin t' tm'
    rw [tm'] at h1 h2
    refine ⟨r, m', h1, h2, h3, finish (b' := v.new) (by rw [hb]; rfl) ?_⟩
    have c2 : Steps M A.oracle t' v.new.body (bindReg { t' with mem := m' } "made" (.ptr r)) := by
      refine Steps.call (vs := [.ptr a, .ptr b, .ptr p]) ?_ ⟨F, fun f hf => h4 f hf _⟩
      show [evalOperand t (reg 0), evalOperand t (reg 1), evalOperand t (reg 2)] = _
      rw [keep (by decide) hE.key, keep (by decide) hE.nonce, keep (by decide) hE.msg]
    refine Ends.ret (st' := bindReg { t' with mem := m' } "made" (.ptr r)) (rv := some (.ptr r)) rfl c2 fun rc f => ?_
    show CalleeRes.returned (some (evalTypedOperand _ ptrTy (.reg "made"))) _ = _
    have e : ∀ (t : ExecState), evalOperand t (.reg "made") = .ptr r →
        evalTypedOperand t ptrTy (.reg "made") = .ptr r := fun t h => h
    rw [e _ (by simp [evalOperand])]

end LeanNative.Loop
