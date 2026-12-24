import LeanNative.Roadmap.Loop.CheckDesc
import LeanNative.Roadmap.Loop.WrapView
import LeanNative.Roadmap.Loop.ParKernel
import LeanNative.Roadmap.Loop.WrapOwn
import LeanNative.Roadmap.Loop.TailCall

/-!
# Calls that only read, and calls that lead to another call

`read_call`: a kernel whose code has no call, no `alloca` and no store returns its word in the same memory.
`Leads`: calling one function is calling another one. `front_*`: where `Checked.front` leads.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-! ## Code that writes nothing -/

def reads : LLVMInstr → Bool
  | .call .. | .alloca .. | .store .. | .atomicrmw .. => false
  | _ => true

def readsFn (fn : LLVMFn) : Bool := fn.blocks.all fun b => b.body.all reads

theorem step_reads {i : LLVMInstr} (h : reads i = true) {rc : RunCall} {st st' : ExecState}
    (e : stepInstrBy rc st i = .inr st') : st'.mem = st.mem := by
  cases i <;> first
    | (cases h; done)
    | (simp only [stepInstrBy, binResult, divOrRem, shiftResult, floatResult, gepResult] at e
       repeat' split at e
       all_goals first
         | (cases e; done)
         | (cases e; rfl))

theorem exec_reads {is : List LLVMInstr} (h : is.all reads = true) {rc : RunCall}
    {st st' : ExecState} (e : execInstrsBy rc st is = .inr st') : st'.mem = st.mem := by
  induction is generalizing st with
  | nil => cases e; rfl
  | cons i r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execInstrsBy] at e
    split at e
    · cases e
    · rename_i s1 e1
      exact (ih h.2 e).trans (step_reads h.1 e1)

theorem block_reads {fn : LLVMFn} (h : readsFn fn = true) (rc : RunCall) :
    ∀ (k : Nat) (st : ExecState) (b : LLVMBlock), b ∈ fn.blocks →
    ∀ rv m, execBlockBy rc fn k st b = .returned rv m → m = st.mem := by
  intro k
  induction k with
  | zero => intro st b _ _ _ e; cases e
  | succ k ih =>
    intro st b hb rv m
    have hq : b.body.all reads = true := List.all_eq_true.mp h b hb
    simp only [execBlockBy]
    generalize hs : commitPhis st (evalPhis st st.prevBlock b.phis) = s0
    have hs0 : s0.mem = st.mem := by rw [← hs]; exact commitPhis_mem _ _
    cases e : execInstrsBy rc s0 b.body with
    | inl o =>
      cases o with
      | returned rv => intro e; cases e; exact hs0
      | ub => intro e; cases e
      | outOfFuel => intro e; cases e
    | inr s1 =>
      have h1 : s1.mem = st.mem := (exec_reads hq e).trans hs0
      have go : ∀ l b', findBlock fn l = some b' →
          execBlockBy rc fn k { s1 with prevBlock := some b.label } b' = .returned rv m → m = st.mem :=
        fun l b' e' e => (ih _ b' (List.mem_of_find?_eq_some e') rv m e).trans h1
      simp only []
      split
      all_goals (repeat' split)
      all_goals first
        | exact go _ _ ‹_›
        | (intro e; cases e <;> exact h1)

/-- **A call of a kernel that only reads** returns its word, in the memory before the call. -/
theorem read_call {k : K} (hc : k.check = true) (ho : k.out.isInto = false) (hl : k.allocs = false)
    (hq : quietFn (lower k) = true) (hr : readsFn (lower k) = true) {M : LLVMModule} {O : Oracle}
    (hM : M.fns.find? (fun f => f.name == k.name) = some (lower k)) {xs : List Arg} {vals : List LLVMVal}
    (st : ExecState) (hm : WF st.mem) (ha : ArgsRep st.mem k.params xs vals) (hb : k.inBounds xs = true)
    {w : IntWidth} {x : BitVec w.bits} (hx : k.denote xs = .word w x) (dst : RegName) :
    Calls M O st (some dst) k.out.ty k.name vals (bindReg st dst (.bits w x)) := by
  obtain ⟨s, v, m', h1, h2, h3⟩ := lower_runs idle k hm ha hb (used_zero hl xs)
    (st := { mem := st.mem, globals := st.globals }) rfl ho (K.check_body hc)
  rw [hx] at h2
  obtain ⟨-, rfl, -⟩ := h2
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  have hs : s.mem = st.mem := by
    have key : ∀ {ps : List LLVMParam} {vs : List LLVMVal} {a b : ExecState}, bindArgs a ps vs = some b → b.mem = a.mem := by
      intro ps
      induction ps with
      | nil =>
        intro vs a b h
        cases vs with
        | nil => simp only [bindArgs, Option.some.injEq] at h; rw [h]
        | cons v vs => simp [bindArgs] at h
      | cons p ps ih =>
        intro vs a b h
        cases vs with
        | nil => simp [bindArgs] at h
        | cons v vs => simp only [bindArgs] at h; exact (ih h).trans rfl
    exact (key (a := { mem := st.mem, globals := st.globals }) h1).trans rfl
  have hmem : entry ∈ (lower k).blocks := h4 ▸ List.mem_cons_self ..
  let rc0 : RunCall := fun s d _ t g a => extCall idle.oracle s d t g a
  have h6 : ∀ rc f, F ≤ f → execBlockBy rc (lower k) f s entry = .returned (some (.bits w x)) m' :=
    fun rc f hf => ((block_quiet hq rc rc0 f s entry hmem).1).trans
      (h5 f hf rc0 fun _ _ _ _ _ _ _ => rfl)
  obtain rfl : m' = st.mem := (block_reads hr rc0 F s entry hmem _ _ (h6 rc0 F (Nat.le_refl _))).trans hs
  have hn : reserved.contains k.name = false := by
    simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
  exact Calls.fn (fn := lower k) hn hM rfl h4 h1 ⟨F, fun f g _ hg => h6 _ g hg⟩

/-! ## One call leads to another -/

/-- For all large fuels, the call of `g` with `vs` gives what the call of `g'` with `vs'` gives. -/
def Leads (M : LLVMModule) (O : Oracle) (st : ExecState) (g : String) (vs : List LLVMVal) (g' : String)
    (vs' : List LLVMVal) : Prop :=
  ∃ F c, ∀ f, F ≤ f → ∀ dst, runCallWith M (f + c) st (some dst) .ccc ptrTy g vs O =
    runCallWith M f st (some dst) .ccc ptrTy g' vs' O

theorem Leads.trans {M O st g1 g2 g3 v1 v2 v3} (h : Leads M O st g1 v1 g2 v2) (h' : Leads M O st g2 v2 g3 v3) :
    Leads M O st g1 v1 g3 v3 := by
  obtain ⟨F, c, h⟩ := h
  obtain ⟨F', c', h'⟩ := h'
  refine ⟨max F F', c' + c, fun f hf dst => ?_⟩
  rw [← Nat.add_assoc]
  exact (h (f + c') (by omega) dst).trans (h' f (by omega) dst)

/-- What the second call returns, the first returns. -/
theorem Leads.returns {M O st g g' vs vs'} (h : Leads M O st g vs g' vs') {m : ByteMem} {v : LLVMVal}
    (h' : ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy g' vs' O =
      .inr (bindReg { st with mem := m } dst v)) :
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy g vs O =
      .inr (bindReg { st with mem := m } dst v) := by
  obtain ⟨F, c, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  refine ⟨max F F' + c, fun f hf dst => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, f = j + c := ⟨f - c, by omega⟩
  exact (h j (by omega) dst).trans (h' j (by omega) dst)

/-- Block `b` in state `s` goes to block `b'` in state `s'`, in `n` steps. -/
def Arrives (M : LLVMModule) (O : Oracle) (fn : LLVMFn) (n : Nat) (s : ExecState) (b : LLVMBlock)
    (s' : ExecState) (b' : LLVMBlock) : Prop :=
  ∃ F, ∀ k, F ≤ k → ∀ j, execBlockBy (RC M O k) fn (j + n) s b = execBlockBy (RC M O k) fn j s' b'

theorem Arrives.refl {M O fn s b} : Arrives M O fn 0 s b s b := ⟨0, fun _ _ _ => rfl⟩

theorem Arrives.trans {M O fn n n' s b s' b' s2 b2} (h : Arrives M O fn n s b s' b') (h' : Arrives M O fn n' s' b' s2 b2) :
    Arrives M O fn (n' + n) s b s2 b2 := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  exact ⟨max F F', fun k hk j => by
    rw [← Nat.add_assoc]; exact (h k (by omega) (j + n')).trans (h' k (by omega) j)⟩

theorem Arrives.cond {M : LLVMModule} {O : Oracle} {fn : LLVMFn} {s s' : ExecState} {l l1 l2 : BlockLabel}
    {is : List LLVMInstr} {c : Operand} {t : Bool} {b' : LLVMBlock} (h : Steps M O s is s')
    (hc : evalOperand s' c = .bits .i1 (BitVec.ofBool t)) (hb : findBlock fn (if t then l1 else l2) = some b') :
    Arrives M O fn 1 s ⟨l, [], is, .condBr c l1 l2⟩ { s' with prevBlock := some l } b' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F, fun k hk j => ?_⟩
  rw [execBlock_eq (st' := s') (h k hk)]
  simp only [stepTerm, hc]
  cases t with
  | true => simp only [ite_true] at hb; simp [hb]
  | false => simp only [Bool.false_eq_true, ite_false] at hb; simp [hb]

/-- A function that reaches a block which ends with a call leads to this call. -/
theorem Arrives.leads {M : LLVMModule} {O : Oracle} {fn : LLVMFn} {g g' : String} {n : Nat} {st s s' s2 : ExecState}
    {vs vs' : List LLVMVal} {b : LLVMBlock} {bs : List LLVMBlock} {l : BlockLabel} {is : List LLVMInstr} {x : Nat}
    {ops : List (LLVMType × Operand)} (hn : reserved.contains g = false) (hf : fnOf M g = some fn)
    (hc : fn.cc = .ccc) (hbs : fn.blocks = b :: bs)
    (hb : bindArgs { mem := st.mem, globals := st.globals } fn.params vs = some s)
    (h : Arrives M O fn n s b s' ⟨l, [], is ++ [.call (some (rn x)) ptrTy g' ops], .ret (some (ptrTy, reg x))⟩)
    (hi : ∀ rc, execInstrsBy rc s' is = .inr s2) (hm : s2.mem = st.mem) (hg : s2.globals = st.globals)
    (ha : ops.map (fun a => evalTypedOperand s2 a.1 a.2) = vs') : Leads M O st g vs g' vs' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F + n, 1, fun k hk dst => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
  obtain ⟨n1, n2⟩ := intrinsic_none hn vs
  obtain ⟨res, h1, h2⟩ := E3.tail_call (M := M) (O := O) (k := j + n) (f := j) (fn := fn) (st := st) (s := s')
    (l := l) (x := rn x) (g := g') (ops := ops) (hi _) hm hg ha dst
  refine (run_fn (r := .words 0) n1 n2 hf (by rw [hc]; rfl) hbs hb ?_).trans h2
  have := h (j + n) (by omega) (j + 1)
  rw [show j + 1 + n = j + n + 1 by omega] at this
  exact this.trans h1

/-! ## The function in front -/

namespace Checked

structure Linked (v : Checked) (M : LLVMModule) : Prop where
  self : fnOf M v.name = some v.front
  name : reserved.contains v.name = false
  out : fnOf M v.inner.old = some (oneOut v.inner.old v.old)
  outName : reserved.contains v.inner.old = false

theorem placed_links {v : Checked} {k c : K} {M : LLVMModule} (h : v.placed k c M = true) :
    v.inner.placed k M = true ∧ v.Linked M ∧ v.check = c.name ∧ fnOf M c.name = some (lower c) := by
  simp only [placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, ⟨h2, h6, h3, (Desc.placed_links h1).1.old⟩, h5, h4⟩

variable {v : Checked} {M : LLVMModule} {O : Oracle}

/-- The registers with the two arguments, in the memory of the caller. -/
structure Args (st s : ExecState) (t p : Ptr) : Prop where
  mem : s.mem = st.mem
  globals : s.globals = st.globals
  num : evalOperand s (reg 0) = .ptr t
  arr : evalOperand s (reg 1) = .ptr p

/-- The block `old` is the call of the original function. -/
theorem to_old (hL : v.Linked M) {n : Nat} {st s s' : ExecState} {t p : Ptr}
    (hb : bindArgs { mem := st.mem, globals := st.globals } v.front.params [.ptr t, .ptr p] = some s)
    (h : Arrives M O v.front n s entry s' v.back) (ha : Args st s' t p) :
    Leads M O st v.name [.ptr t, .ptr p] v.old [.ptr t, .ptr p] :=
  Arrives.leads hL.name hL.self rfl rfl hb h (fun _ => rfl) ha.mem ha.globals (by
    show [evalOperand s' (reg 0), evalOperand s' (reg 1)] = _
    rw [ha.num, ha.arr])

theorem icmp_const (rc : RunCall) (st : ExecState) (d : Nat) (op : CmpOp) {a : Operand} {x : BitVec 64} (y : Nat)
    (ha : evalOperand st a = .bits .i64 x) :
    stepInstrBy rc st (.icmp (rn d) (cmpPred op) (.int .i64) a (c64 y)) =
      .inr (bindReg st (rn d) (.bits .i1 (BitVec.ofBool (op.eval (n := 64) x (BitVec.ofNat 64 y))))) :=
  step_icmp rc st _ op .i64 (x := x) (y := BitVec.ofNat 64 y) ha rfl

/-- The entry block, for every pointer in place of the number. -/
theorem enter (st : ExecState) (t p : Ptr) : ∃ s s',
    bindArgs { mem := st.mem, globals := st.globals } v.front.params [.ptr t, .ptr p] = some s ∧
    Args st s' t p ∧ evalOperand s' (reg 2) = .bits .i64 t ∧
    Arrives M O v.front 1 s entry s' (if t &&& 1#64 == 1#64 then size else v.back) := by
  let s0 : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr t)
  let s : ExecState := bindReg s0 (rn 1) (.ptr p)
  let s1 : ExecState := bindReg s (rn 2) (.bits .i64 t)
  let s2 : ExecState := bindReg s1 (rn 3) (.bits .i64 (t &&& 1#64))
  let s3 : ExecState := bindReg s2 (rn 4) (.bits .i1 (BitVec.ofBool (t &&& 1#64 == 1#64)))
  have a0 : evalOperand s (reg 0) = .ptr t := past (eval_reg_bind _ _ _) (by decide)
  have a1 : evalOperand s (reg 1) = .ptr p := eval_reg_bind _ _ _
  have r2 : evalOperand s1 (reg 2) = .bits .i64 t := eval_reg_bind _ _ _
  have c1 : ∀ rc, stepInstrBy rc s (.ptrtoint (rn 2) 0 (reg 0) .i64) = .inr s1 := fun rc => by
    simp only [stepInstrBy, a0]
    exact congrArg (fun x => Sum.inr (bindReg s (rn 2) (.bits .i64 x))) (BitVec.setWidth_eq t)
  have c2 : ∀ rc, stepInstrBy rc s1 (.and_ (rn 3) .i64 (reg 2) (c64 1)) = .inr s2 := fun rc => by
    simp only [stepInstrBy, r2]; rfl
  have c3 : ∀ rc, stepInstrBy rc s2 (.icmp (rn 4) .eq (.int .i64) (reg 3) (c64 1)) = .inr s3 := fun rc =>
    icmp_const rc s2 4 .eq 1 (eval_reg_bind _ _ _)
  refine ⟨s, { s3 with prevBlock := some "entry" }, rfl, ⟨rfl, rfl, ?_, ?_⟩, ?_, ?_⟩
  · exact past (past (past a0 (by decide)) (by decide)) (by decide)
  · exact past (past (past a1 (by decide)) (by decide)) (by decide)
  · exact past (past r2 (by decide)) (by decide)
  · refine Arrives.cond (.cons c1 (.cons c2 (.one c3))) (eval_reg_bind _ _ _) ?_
    cases t &&& 1#64 == 1#64 <;> rfl

/-- **A number that is an object** (its address is even): the call is the call of the original function. -/
theorem front_big (hL : v.Linked M) (st : ExecState) {t : Ptr} (ht : t &&& 1#64 ≠ 1#64) (p : Ptr) :
    Leads M O st v.name [.ptr t, .ptr p] v.old [.ptr t, .ptr p] := by
  obtain ⟨s, s', h1, h2, _, h3⟩ := enter (v := v) (M := M) (O := O) st t p
  rw [ite_eq_right (by simpa using ht)] at h3
  exact to_old hL h1 h3 h2

/-- **A small number.** If the array has less than `2^63` bytes and the kernel `c` returns `x ≤ 1` for it, the call
is the call of `inner` with the number as a word, else that of the original function. -/
theorem front_small (hL : v.Linked M) {c : K} (hv : v.check = c.name) (hM : fnOf M c.name = some (lower c))
    (hc : c.check = true) (ho : c.out.isInto = false) (hl : c.allocs = false) (hq : quietFn (lower c) = true)
    (hr : readsFn (lower c) = true) (hp : c.params = [.bytes]) (hty : c.out.ty = .int .i64)
    (st : ExecState) (hm : WF st.mem) {t p : Ptr} (ht : t &&& 1#64 = 1#64) {a : ByteArray}
    (oa : Object st.mem p 1 a.size a) {x : BitVec 64}
    (hx : a.size < 2 ^ 63 → c.inBounds [.bytes a] = true ∧ c.denote [.bytes a] = .word .i64 x) :
    (a.size < 2 ^ 63 ∧ x.toNat ≤ 1 →
      Leads M O st v.name [.ptr t, .ptr p] v.inner.name [.bits .i64 (t >>> 1), .ptr p]) ∧
    (¬ (a.size < 2 ^ 63 ∧ x.toNat ≤ 1) → Leads M O st v.name [.ptr t, .ptr p] v.old [.ptr t, .ptr p]) := by
  obtain ⟨s, s1, h1, a1, w1, r1⟩ := enter (v := v) (M := M) (O := O) st t p
  rw [ite_eq_left (by simpa using ht)] at r1
  have small : a.size < 2 ^ 64 := by have := oa.end_le hm; omega
  -- the size
  obtain ⟨s2, f2, e2⟩ := count_ok (st := s1) (n := 5) (a1.mem ▸ hm) (a1.mem ▸ oa) a1.arr
  let s3 : ExecState := bindReg s2 (rn 7) (.bits .i1 (BitVec.ofBool (decide (a.size < 2 ^ 63))))
  have c3 : ∀ rc, stepInstrBy rc s2 (.icmp (rn 7) .ult (.int .i64) (reg 6) (c64 (2 ^ 63))) = .inr s3 := fun rc => by
    refine (icmp_const rc s2 7 .ult (2 ^ 63) e2).trans ?_
    have : CmpOp.eval (n := 64) .ult (BitVec.ofNat 64 a.size) (BitVec.ofNat 64 (2 ^ 63)) = decide (a.size < 2 ^ 63) := by
      show decide ((BitVec.ofNat 64 a.size).toNat < _) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl
    rw [this]
  let s4 : ExecState := { s3 with prevBlock := some "size" }
  have r2 : Arrives M O v.front 1 s1 size s4 (if decide (a.size < 2 ^ 63) then v.scan else v.back) := by
    refine Arrives.cond (Steps.append (a := [_, _]) (.of_all f2.run) (.one c3)) (eval_reg_bind _ _ _) ?_
    cases decide (a.size < 2 ^ 63) <;> rfl
  have low : ∀ {j w}, j < 5 → evalOperand s1 (reg j) = w → evalOperand s4 (reg j) = w := fun hj h =>
    past (t := s2) (((Op.reg (n := 5) _ hj).eval f2.frame).trans h) (by omega)
  have a4 : Args st s4 t p := ⟨f2.mem.trans a1.mem, f2.globals.trans a1.globals, low (by decide) a1.num, low (by decide) a1.arr⟩
  have e4 : evalOperand s4 (reg 6) = .bits .i64 (BitVec.ofNat 64 a.size) := past (t := s2) e2 (by decide)
  by_cases hs : a.size < 2 ^ 63
  case neg =>
    rw [ite_eq_right (by simpa using hs)] at r2
    exact ⟨fun h => absurd h.1 hs, fun _ => to_old hL h1 (r1.trans r2) a4⟩
  rw [ite_eq_left (by simpa using hs)] at r2
  obtain ⟨hb, hx⟩ := hx hs
  -- the kernel reads the array
  let s5 : ExecState := bindReg s4 (rn 8) (.ptr (offset p 24))
  let s6 : ExecState := bindReg s5 (rn 9) (.bits .i64 x)
  let s7 : ExecState := bindReg s6 (rn 10) (.bits .i1 (BitVec.ofBool (decide (x.toNat ≤ 1))))
  have c5 : ∀ rc, stepInstrBy rc s4 (gep 8 (reg 1) (c64 24)) = .inr s5 := fun rc =>
    gep_const rc s4 8 (by decide) a4.arr
  have m5 : s5.mem = st.mem := a4.mem
  have c6 : Steps M O s5 [.call (some (rn 9)) (.int .i64) v.check [(ptrTy, reg 8), (.int .i64, reg 6)]] s6 := by
    refine Steps.call (vs := [.ptr (offset p 24), .bits .i64 (BitVec.ofNat 64 a.size)]) ?_ ?_
    · show [evalOperand s5 (reg 8), evalOperand s5 (reg 6)] = _
      rw [show evalOperand s5 (reg 8) = _ from eval_reg_bind _ _ _, past e4 (by decide)]
    · have := read_call (O := O) hc ho hl hq hr hM (xs := [.bytes a])
        (vals := [.ptr (offset p 24), .bits .i64 (BitVec.ofNat 64 a.size)]) s5 (m5 ▸ hm)
        (by rw [hp, m5]; exact .bytes _ _ (oa.borrow hm (by omega)) .nil) hb hx (rn 9)
      rw [hty, ← hv] at this; exact this
  have c7 : ∀ rc, stepInstrBy rc s6 (.icmp (rn 10) .ule (.int .i64) (reg 9) (c64 1)) = .inr s7 := fun rc =>
    icmp_const rc s6 10 .ule 1 (eval_reg_bind _ _ _)
  let s8 : ExecState := { s7 with prevBlock := some "scan" }
  have r3 : Arrives M O v.front 1 s4 v.scan s8 (if decide (x.toNat ≤ 1) then v.fast else v.back) := by
    refine Arrives.cond (.cons c5 (Steps.append (a := [_]) c6 (.one c7))) (eval_reg_bind _ _ _) ?_
    cases decide (x.toNat ≤ 1) <;> rfl
  have up : ∀ {j w}, j < 8 → evalOperand s4 (reg j) = w → evalOperand s8 (reg j) = w := fun hj h =>
    past (t := s6) (past (past h (by omega)) (by omega)) (by omega)
  have a8 : Args st s8 t p := ⟨a4.mem, a4.globals, up (by decide) a4.num, up (by decide) a4.arr⟩
  by_cases h : x.toNat ≤ 1
  case neg =>
    rw [ite_eq_right (by simpa using h)] at r3
    exact ⟨fun h' => absurd h'.2 h, fun _ => to_old hL h1 ((r1.trans r2).trans r3) a8⟩
  rw [ite_eq_left (by simpa using h)] at r3
  refine ⟨fun _ => ?_, fun h' => absurd ⟨hs, h⟩ h'⟩
  have w8 : evalOperand s8 (reg 2) = .bits .i64 t := up (by decide) (low (by decide) w1)
  let s9 : ExecState := bindReg s8 (rn 11) (.bits .i64 (t >>> 1))
  refine Arrives.leads hL.name hL.self rfl rfl h1 ((r1.trans r2).trans r3) (s2 := s9) (fun rc => ?_) a8.mem a8.globals ?_
  · simp only [execInstrsBy, stepInstrBy, w8]; rfl
  · show [evalOperand s9 (reg 11), evalOperand s9 (reg 1)] = _
    rw [show evalOperand s9 (reg 11) = _ from eval_reg_bind _ _ _, past a8.arr (by decide)]

/-- The function behind `inner` calls the original one with the `Nat`. -/
theorem out_leads (hL : v.Linked M) (st : ExecState) (x : BitVec 64) (p : Ptr) :
    Leads M O st v.inner.old [.bits .i64 x, .ptr p] v.old [.ptr (x <<< 1 ||| 1#64), .ptr p] := by
  let s0 : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.bits .i64 x)
  let s : ExecState := bindReg s0 (rn 1) (.ptr p)
  let s1 : ExecState := bindReg s (rn 2) (.bits .i64 (x <<< 1))
  let s2 : ExecState := bindReg s1 (rn 3) (.bits .i64 (x <<< 1 ||| 1#64))
  let s3 : ExecState := bindReg s2 (rn 4) (.ptr (x <<< 1 ||| 1#64))
  have c1 : ∀ rc, stepInstrBy rc s (.shl (rn 2) .none .i64 (reg 0) (c64 1)) = .inr s1 := fun rc => by
    simp only [stepInstrBy, show evalOperand s (reg 0) = _ from past (eval_reg_bind _ _ _) (by decide)]; rfl
  have c2 : ∀ rc, stepInstrBy rc s1 (.or_ (rn 3) .i64 (reg 2) (c64 1)) = .inr s2 := fun rc => by
    simp only [stepInstrBy, show evalOperand s1 (reg 2) = _ from eval_reg_bind _ _ _]; rfl
  have c3 : ∀ rc, stepInstrBy rc s2 (.inttoptr (rn 4) .i64 (reg 3) 0) = .inr s3 := fun rc => by
    simp only [stepInstrBy, show evalOperand s2 (reg 3) = _ from eval_reg_bind _ _ _, ↓reduceDIte]
    exact congrArg (fun y => Sum.inr (bindReg s2 (rn 4) (.ptr y))) (BitVec.setWidth_eq _)
  refine Arrives.leads hL.outName hL.out rfl rfl (s := s) rfl .refl (s2 := s3)
    (fun rc => by simp only [execInstrsBy, c1, c2, c3]) rfl rfl ?_
  show [evalOperand s3 (reg 4), evalOperand s3 (reg 1)] = _
  rw [show evalOperand s3 (reg 4) = _ from eval_reg_bind _ _ _,
    show evalOperand s3 (reg 1) = .ptr p from past (past (past (eval_reg_bind _ _ _) (by decide)) (by decide)) (by decide)]

end Checked

end LeanNative.Loop
