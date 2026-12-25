import LeanNative.Roadmap.Loop.WrapGrid
import LeanNative.Roadmap.Loop.ConsumeGrid

/-!
# A checked function that writes the result into its argument is correct

`CheckedOwn.mid_call`: the function between `front` and `inner` calls `inner`, or it returns the array itself with
the result of the consuming kernel in it. The second happens only if `lean_native_rt_is_exclusive_obj` answers 1;
what is assumed about it is `Asks` (`WrapOwn.lean`), as for the stream cipher.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Life (Accepts scratch bands)
open LeanNative.KRules (binary)
open E3 (tagged tagged_bit tagged_shr tagged_shl)

/-- A function that reaches a block which ends with `res`. -/
theorem Arrives.ends {M : LLVMModule} {O : Oracle} {fn : LLVMFn} {g : String} {n : Nat} {st s s' : ExecState}
    {vs : List LLVMVal} {b b' : LLVMBlock} {bs : List LLVMBlock} {res : CalleeRes}
    (hn : reserved.contains g = false) (hf : fnOf M g = some fn) (hc : fn.cc = .ccc) (hbs : fn.blocks = b :: bs)
    (hb : bindArgs { mem := st.mem, globals := st.globals } fn.params vs = some s)
    (h : Arrives M O fn n s b s' b') (he : Ends M O fn s' b' res) :
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy g vs O = handBack st dst res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', he⟩ := he
  refine ⟨F + F' + n + 1, fun f hf' dst => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, f = k + n + 1 := ⟨f - n - 1, by omega⟩
  obtain ⟨n1, n2⟩ := intrinsic_none hn vs
  refine run_fn (r := .words 0) n1 n2 hf (by rw [hc]; rfl) hbs hb ?_
  have := h (k + n) (by omega) (k + 1)
  rw [show k + 1 + n = k + n + 1 by omega] at this
  exact this.trans (he _ _ (by omega) (by omega))

namespace CheckedOwn

structure Linked (v : CheckedOwn) (M : LLVMModule) : Prop where
  self : fnOf M v.mid = some v.midFn
  name : reserved.contains v.mid = false
  ext : M.fns.find? (fun f => f.name == isExclusive) = none

theorem placed_links {v : CheckedOwn} {k k' c : K} {M : LLVMModule} (h : v.placed k k' c M = true) :
    v.base.inner.placed k M = true ∧ v.front.Linked M ∧ v.base.check = c.name ∧ fnOf M c.name = some (lower c) ∧
    v.Linked M ∧ v.kernel = k'.name ∧ Hosts M k' := by
  simp only [placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have hd := Desc.placed_links h1
  exact ⟨h1, ⟨h2, h6, h3, hd.1.old⟩, h5, h4, ⟨h7, h8, h11⟩, h10, h9, hd.2.calloc, hd.2.free⟩

/-- The environment of the test. -/
def env (x : BitVec 64) (z : Nat) : Env := (Env.set [] (.i64, 0) x).set (.i64, 1) (BitVec.ofNat 64 z)

/-- **The function in the middle.** `out` is what the kernel `k'` makes of the array where the test holds. -/
theorem mid_call {A : Allocator} (R : Runtime A) (Q : Asks A R.refs) {v : CheckedOwn} {k' : K} {M : LLVMModule}
    (hL : v.Linked M) (hk : v.kernel = k'.name) (hM : Hosts M k') (hc : k'.check = true)
    (hp : k'.params = [.word .i64, .word .i64]) (ho : k'.out.isInto = true) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {a out : ByteArray} (op : Object st.mem p 1 a.size a) (small : a.size < 2 ^ 63) (x : BitVec 64)
    {rest : List Ptr} (href : R.refs.Refs st.mem (p :: rest))
    (hrun : truth (v.test.eval (env x a.size)) = true →
      let u := k'.runOn [.word .i64 x, .word .i64 (BitVec.ofNat 64 a.size)] a
      u.ok = true ∧ A.Room u.used st.mem ∧ u.bufs.get 0 = out) :
    Leads M A.oracle st v.mid [.bits .i64 x, .ptr p] v.base.inner.name [.bits .i64 x, .ptr p] ∨
    truth (v.test.eval (env x a.size)) = true ∧ ∃ m',
      p ∉ rest ∧ Object m' p 1 out.size out ∧ R.refs.Refs m' (p :: rest) ∧ m'.allocs = st.mem.allocs ∧
      Kept st.mem m' [p] rest ∧ WF m' ∧ ∃ F, ∀ f, F ≤ f → ∀ dst,
        runCallWith M f st (some dst) .ccc ptrTy v.mid [.bits .i64 x, .ptr p] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr p)) := by
  let s0 : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.bits .i64 x)
  let s : ExecState := bindReg s0 (rn 1) (.ptr p)
  have r0 : evalOperand s (reg 0) = .bits .i64 x := past (eval_reg_bind _ _ _) (by decide)
  have r1 : evalOperand s (reg 1) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨s3, f3, e3⟩ := count_ok (st := s) (n := 2) hm op r1
  have g0 : evalOperand s3 (reg 0) = .bits .i64 x := ((Op.reg (n := 2) 0 (by decide)).eval f3.frame).trans r0
  have vb : VBound 4 midVars := ((zero_bound 4).set (.i64, 0) (.reg _ _ (by decide))).set (.i64, 1) (.reg _ _ (by decide))
  have vr : VRel midVars (env x a.size) s3 :=
    ((zero_rel s3).set (.i64, 0) (b := x) g0).set (.i64, 1) (b := BitVec.ofNat 64 a.size) e3
  have le : 4 ≤ v.midCode.n := (lowerE_ok v.test vb vr).le
  obtain ⟨s4, f4, e4⟩ := (lowerE_ok v.test vb vr).fresh
  have g := f3.append f4 (by decide)
  have low : ∀ {j w}, j < 2 → evalOperand s (reg j) = w → evalOperand s4 (reg j) = w := fun hj h =>
    ((Op.reg (n := 2) _ hj).eval g.frame).trans h
  have sz : evalOperand s4 (reg 3) = .bits .i64 (BitVec.ofNat 64 a.size) :=
    ((Op.reg (n := 4) 3 (by decide)).eval f4.frame).trans e3
  let s5 : ExecState := { s4 with prevBlock := some "entry" }
  have m5 : s5.mem = st.mem := g.mem
  have gl5 : s5.globals = st.globals := g.globals
  have bit : ∀ y : BitVec 1, y = BitVec.ofBool (truth y) := by decide
  have a1 : Arrives M A.oracle v.midFn 1 s v.entry s5 (if truth (v.test.eval (env x a.size)) then v.ask else v.new) := by
    refine Arrives.cond (t := truth (v.test.eval (env x a.size))) (.of_all g.run) (e4.trans ?_) ?_
    · exact congrArg _ (bit _)
    · cases truth (v.test.eval (env x a.size)) <;> rfl
  -- the block `new` is the call of `inner`
  have leave : ∀ {n : Nat} {t : ExecState}, Arrives M A.oracle v.midFn n s v.entry t v.new → t.mem = st.mem →
      t.globals = st.globals → evalOperand t (reg 0) = .bits .i64 x → evalOperand t (reg 1) = .ptr p →
      Leads M A.oracle st v.mid [.bits .i64 x, .ptr p] v.base.inner.name [.bits .i64 x, .ptr p] :=
    fun {n t} h hm hg h0 h1 => Arrives.leads hL.name hL.self rfl rfl (s := s) rfl h (fun _ => rfl) hm hg (by
      show [evalOperand t (reg 0), evalOperand t (reg 1)] = _
      rw [h0, h1])
  cases hh : truth (v.test.eval (env x a.size)) with
  | false =>
    rw [hh] at a1
    exact .inl (leave a1 m5 gl5 (low (by decide) r0) (low (by decide) r1))
  | true =>
  rw [hh] at a1
  -- the question
  obtain ⟨y, ask, one⟩ := Q.ask hm href
  let t1 : ExecState := bindReg s5 (rn v.midCode.n) (.bits .i8 y)
  let t2 : ExecState := bindReg t1 (rn (v.midCode.n + 1)) (.bits .i1 (BitVec.ofBool (y == 1#8)))
  let t : ExecState := { t2 with prevBlock := some "ask" }
  have tm : t.mem = st.mem := m5
  have keep : ∀ {j w}, j < 4 → evalOperand s4 (reg j) = w → evalOperand t (reg j) = w :=
    fun hj h => past (t := t1) (past (t := s5) h (by omega)) (by omega)
  obtain ⟨i1, i2⟩ := intrinsic_none (g := isExclusive) (by decide) [.ptr p]
  have c1 : Steps M A.oracle s5 v.ask.body t2 := by
    refine (Steps.callExt (args := [(ptrTy, reg 1)]) (vs := [.ptr p]) (st' := t1) (by
        show [evalOperand s4 (reg 1)] = _; rw [low (by decide) r1]) ?_).append
      (.one fun rc => step_icmp rc t1 _ .eq .i8 (x := y) (y := 1#8) (eval_reg_bind _ _ _) rfl)
    have := Calls.ext (M := M) (O := A.oracle) (st := s5) (dst := some (rn v.midCode.n)) (ty := .int .i8)
      i1 i2 hL.ext (v := .bits .i8 y) (m := st.mem) (by rw [m5]; exact ask)
    have e : back s5 (some (rn v.midCode.n)) (.int .i8) (some (.bits .i8 y)) st.mem = t1 := by
      show bindReg { s5 with mem := st.mem } _ _ = _
      rw [← m5]
    rw [← e]; exact this
  have a2 : Arrives M A.oracle v.midFn 1 s5 v.ask t (if y == 1#8 then v.own else v.new) := by
    refine Arrives.cond c1 (eval_reg_bind _ _ _) ?_
    cases y == 1#8 <;> rfl
  by_cases hy : y = 1#8
  case neg =>
    rw [show (y == 1#8) = false from by rw [beq_eq_false_iff_ne]; exact hy] at a2
    exact .inl (leave (a1.trans a2) tm gl5 (keep (by decide) (low (by decide) r0)) (keep (by decide) (low (by decide) r1)))
  subst hy
  obtain ⟨hn, kb, k1, k2, k3⟩ := one rfl
  obtain ⟨kb', l1, l2, l3⟩ := op.live
  obtain rfl := hm.eq_of_base k1 l1 (k2.trans l2.symm)
  have last := (hm.sane kb k1).2.2
  have bp := op.borrow hm (by omega)
  obtain ⟨q1, q2, q3⟩ := hrun hh
  let u : ExecState := bindReg t (rn (v.midCode.n + 2)) (.ptr (offset p 24))
  have um : u.mem = st.mem := tm
  have up : ∀ {j w}, j < 4 → evalOperand s4 (reg j) = w → evalOperand u (reg j) = w :=
    fun hj h => past (t := t) (keep hj h) (by omega)
  have g1 : ∀ rc, stepInstrBy rc t (gep (v.midCode.n + 2) (reg 1) (c64 24)) = .inr u :=
    fun rc => gep_const rc t _ (by decide) (keep (by decide) (low (by decide) r1))
  have args : ArgsRep u.mem k'.params [.word .i64 x, .word .i64 (BitVec.ofNat 64 a.size)]
      [.bits .i64 x, .bits .i64 (BitVec.ofNat 64 a.size)] := by
    rw [hp]; exact .word .i64 _ (.word .i64 _ .nil)
  have handed : Handed u.mem [.word .i64 x, .word .i64 (BitVec.ofNat 64 a.size)]
      [.bits .i64 x, .bits .i64 (BitVec.ofNat 64 a.size)] (offset p 24) a := by
    rw [um]
    refine ⟨bp.bytes, fun h0 => ⟨kb, k1, k3, ?_, ?_, fun q hq => ?_⟩⟩
    · rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · simp [inputPtrs] at hq
  obtain ⟨F, m', f1, f2⟩ := lower_on_correct A k' M hc hM u (um ▸ hm) args q1 (by rw [um]; exact q2) ho handed
  rw [um, show k'.denoteOn _ a = out from q3] at f1
  obtain ⟨o1, o2, o3, o4⟩ := own_mem Q hm op small href hn f1
  refine .inr ⟨rfl, m', hn, o1, o2, f1.1, o3, o4, ?_⟩
  have c2 : Steps M A.oracle t v.own.body (bindReg { u with mem := m' } (rn (v.midCode.n + 3)) (.ptr (offset p 24))) := by
    refine .cons g1 (Steps.call (vs := [.bits .i64 x, .bits .i64 (BitVec.ofNat 64 a.size)] ++
      [.ptr (offset p 24), .bits .i64 0]) ?_ ?_)
    · show [evalOperand u (reg 0), evalOperand u (reg 3), evalOperand u (reg (v.midCode.n + 2)), _] = _
      rw [up (by decide) (low (by decide) r0), up (by decide) sz, show evalOperand u (reg (v.midCode.n + 2)) = _ from eval_reg_bind _ _ _]; rfl
    · refine ⟨F, fun f hf => ?_⟩
      have := f2 f hf (rn (v.midCode.n + 3))
      rw [← hk] at this
      have ty : k'.out.ty = ptrTy := by
        cases h : k'.out with
        | into _ => rfl
        | _ => rw [h] at ho; cases ho
      rw [ty] at this; exact this
  refine Arrives.ends hL.name hL.self rfl rfl (s := s) rfl (a1.trans a2) (res := .returned (some (.ptr p)) m')
    (Ends.ret (st' := bindReg { u with mem := m' } (rn (v.midCode.n + 3)) (.ptr (offset p 24)))
      (rv := some (.ptr p)) rfl c2 fun rc f => ?_)
  show CalleeRes.returned (some (evalOperand _ (reg 1))) _ = _
  rw [past (t := { u with mem := m' }) (w := .ptr p) (up (j := 1) (by decide) (low (by decide) r1)) (by omega)]

end CheckedOwn

/-- **The function called `name` computes `f : Nat → ByteArray → ByteArray` and reuses the array.** In every module
that passes the check, for every owned byte array object `p` with the value `g`:

* a small number `n` (below `2 ^ 63`) with `Accepts n g`: the call returns an object with the value `f n g`. By `Hands`
  this is the object `p` itself, if the caller's reference is the only one, or a new object; `p` is then given back.
  All other live blocks stay as they are;
* any other small number: the call is the call of the function that Lean compiled;
* a number that is an object (even pointer): the same. -/
def ReusesGrid (f : Nat → ByteArray → ByteArray) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (_ : Asks A R.refs) (old inner mid : String) (ext : Option ParamAttr) (M : LLVMModule),
    (gridCheckedOwn name old inner mid ext).placed bands gridOwn binary M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p : Ptr) (g : ByteArray), Object st.mem p 1 g.size g →
    (∀ n, n < 2 ^ 63 → ∀ (rest : List Ptr), R.refs.Refs st.mem (p :: rest) →
      (Accepts n g → A.Room (scratch n + allocCost (24 + n * n)) st.mem) →
      (Accepts n g → Hands A R M st name [.ptr (tagged n), .ptr p] p rest (f n g)) ∧
      (¬ Accepts n g → Leads M A.oracle st name [.ptr (tagged n), .ptr p] old [.ptr (tagged n), .ptr p])) ∧
    (∀ t : Ptr, t &&& 1#64 ≠ 1#64 → Leads M A.oracle st name [.ptr t, .ptr p] old [.ptr t, .ptr p])

/-- **From the called function to `inner` and to the consuming kernel**, for every `inner` that keeps its contract. The
test in the middle may be stronger than that of `inner`. -/
theorem front_reuses {A : Allocator} (R : Runtime A) (Q : Asks A R.refs) {v : CheckedOwn} {M : LLVMModule}
    (hL : v.front.Linked M) (hv : v.base.check = binary.name) (hC : fnOf M binary.name = some (lower binary))
    (hN : v.Linked M) (hk : v.kernel = gridOwn.name) (hM : Hosts M gridOwn)
    (test : ∀ e, truth (v.test.eval e) = true → truth (gridE.eval e) = true) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {g : ByteArray} (op : Object st.mem p 1 g.size g) {n : Nat} (hn : n < 2 ^ 63) {rest : List Ptr}
    (href : R.refs.Refs st.mem (p :: rest)) (room : Accepts n g → A.Room (scratch n) st.mem)
    (inner : g.size < 2 ^ 63 → (Accepts n g ↔ (0 < n ∧ n < 2 ^ 31 ∧ 64 ∣ n ∧ g.size = n * n)) →
      GridCall R M st v.base.inner.name v.base.inner.old true p g n rest) :
    (Accepts n g → Hands A R M st v.base.name [.ptr (tagged n), .ptr p] p rest (Grid.life n g)) ∧
    (¬ Accepts n g → Leads M A.oracle st v.base.name [.ptr (tagged n), .ptr p] v.base.old [.ptr (tagged n), .ptr p]) := by
  obtain ⟨x, hx, ha⟩ := grid_scan n g
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := binary_reads
  obtain ⟨to1, to2⟩ := Checked.front_small (O := A.oracle) hL hv hC b1 b2 b3 b4 b5 b6 b7 st hm (tagged_bit n) op hx
  rw [tagged_shr hn] at to1
  by_cases go : g.size < 2 ^ 63 ∧ x.toNat ≤ 1
  case neg => exact ⟨fun h' => absurd (ha.mp h').2 go, fun _ => to2 go⟩
  have ha := ha.trans ⟨And.left, fun h => ⟨h, go⟩⟩
  have to1 := to1 go
  obtain ⟨h1, h2⟩ := inner go.1 ha
  have hit : truth (gridE.eval (CheckedOwn.env (BitVec.ofNat 64 n) g.size)) = true ↔ Accepts n g := by
    refine Iff.trans ?_ ((grid_hit "" "" true (n := n) (g := g) (by omega) (by omega)).trans ha.symm)
    have e : (gridDesc "" "" true).hit [.word .i64 (BitVec.ofNat 64 n), .bytes g] =
        ((decide (g.size < 2 ^ 63) && true) && truth (gridE.eval (CheckedOwn.env (BitVec.ofNat 64 n) g.size))) :=
      (truth_andE _ _ _).trans (congr (congrArg and
        ((truth_andE _ _ _).trans (congr (congrArg and (small_eval (by omega) rfl)) rfl))) rfl)
    rw [e, decide_eq_true go.1]; simp only [Bool.true_and]
  obtain ⟨c1, c2, c3⟩ := gridOwn_ok
  have key := CheckedOwn.mid_call R Q (out := Grid.life n g) hN hk hM c1 c3 c2 st hm op go.1 (BitVec.ofNat 64 n) href
    (fun hh => by
      have h' := hit.mp (test _ hh)
      obtain ⟨r1, r2, r3⟩ := gridOwn_run h'
      refine ⟨r1, ?_, r2.trans (congrFun (congrFun Grid.life_eq n) g).symm⟩
      exact A.room_mono (room h') (Nat.le_of_eq r3))
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rcases key with go' | ⟨_, m', k1, k2, k3, k4, k5, k6, k7⟩
    · obtain ⟨q, m', k1, k2, k3, k4, k5⟩ := h1 h'
      exact ⟨q, m', .inr ⟨k1, k3⟩, k2, k4, (to1.trans go').returns k5⟩
    · exact ⟨p, m', .inl ⟨rfl, k1, k2, k3, k4⟩, k5, k6, to1.returns k7⟩
  · rcases key with go' | ⟨hh, _⟩
    · have back := Checked.out_leads (O := A.oracle) hL st (BitVec.ofNat 64 n) p
      rw [tagged_shl hn] at back
      exact ((to1.trans go').trans (h2 h')).trans back
    · exact absurd (hit.mp (test _ hh)) h'

theorem reuses_grid {f : Nat → ByteArray → ByteArray} (h : f = Grid.life) (name : String) : ReusesGrid f name := by
  subst h
  intro A R Q old inner mid ext M hf st hm p g op
  obtain ⟨hi, hL, hv, hC, hN, hk, hM⟩ := CheckedOwn.placed_links hf
  exact ⟨fun n hn rest href hr => front_reuses R Q hL hv hC hN hk hM (fun _ h => h) st hm op hn href
      (fun h => A.room_mono (hr h) (Nat.le_add_right _ _))
      (fun hs ha => grid_inner R (owned := true) hi st hm op hn hs ha href hr),
    fun t ht => Checked.front_big hL st ht p⟩

/-- What the driver proves for the user's function: with a borrowed array a new object is made, and an owned array is
reused if the caller's reference is the only one. -/
def ComputesGridBoth (f : Nat → ByteArray → ByteArray) (name : String) : Prop :=
  ComputesGrid f name ∧ ReusesGrid f name

theorem user_grid_both {f : Nat → ByteArray → ByteArray} (h : f = Grid.life) (name : String) : ComputesGridBoth f name :=
  ⟨user_grid h name, reuses_grid h name⟩

end LeanNative.Loop
