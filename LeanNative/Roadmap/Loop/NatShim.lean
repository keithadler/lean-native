import LeanNative.Roadmap.Loop.WrapMatmul

/-!
# A natural number as first argument

A Lean `Nat` below `2 ^ 63` is the pointer `2 * n + 1`; a larger one is an object, whose address is even.
`natIn` takes the number apart: a small one goes, as a word, to the function `word`, a large one to the
function `old`. `natOut` takes a word, makes the `Nat` again and calls `old`. Both take two more arguments,
which are pointers, and pass them on.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots)

/-- `name n a b`: a small `n` is untagged for `word`; a large one goes to `old`. -/
def natIn (name word old : String) : LLVMFn :=
  { name, retTy := ptrTy, params := [⟨"n", ptrTy, []⟩, ⟨"a", ptrTy, []⟩, ⟨"b", ptrTy, []⟩]
    blocks := [⟨"entry", [], [.ptrtoint "t" 0 (.reg "n") .i64, .and_ "bit" .i64 (.reg "t") (c64 1),
        .icmp "tagged" .eq (.int .i64) (.reg "bit") (c64 1)], .condBr (.reg "tagged") "small" "big"⟩,
      ⟨"small", [], [.lshr "v" false .i64 (.reg "t") (c64 1),
        .call (some "r") ptrTy word [(.int .i64, .reg "v"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
        .ret (some (ptrTy, .reg "r"))⟩,
      ⟨"big", [], [.call (some "s") ptrTy old [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
        .ret (some (ptrTy, .reg "s"))⟩] }

/-- `name v a b`: calls `old` with the `Nat` for the word `v`. -/
def natOut (name old : String) : LLVMFn :=
  { name, retTy := ptrTy, params := [⟨"v", .int .i64, []⟩, ⟨"a", ptrTy, []⟩, ⟨"b", ptrTy, []⟩]
    blocks := [⟨"entry", [], [.shl "d" .none .i64 (.reg "v") (c64 1), .or_ "t" .i64 (.reg "d") (c64 1),
      .inttoptr "n" .i64 (.reg "t") 0,
      .call (some "s") ptrTy old [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
      .ret (some (ptrTy, .reg "s"))⟩] }

/-- A block that ends with a call and returns its value does what the call does. -/
theorem tail_call {M : LLVMModule} {O : Oracle} {k f : Nat} {fn : LLVMFn} {st s s' : ExecState} {l : BlockLabel}
    {is : List LLVMInstr} {x : RegName} {g : GlobalSym} {ops : List (LLVMType × Operand)} {args : List LLVMVal}
    (h : execInstrsBy (RC M O k) (commitPhis s []) is = .inr s')
    (hm : s'.mem = st.mem) (hg : s'.globals = st.globals)
    (ha : ops.map (fun a => evalTypedOperand s' a.1 a.2) = args) (dst : RegName) :
    ∃ res, execBlockBy (RC M O k) fn (f + 1) s ⟨l, [], is ++ [.call (some x) ptrTy g ops], .ret (some (ptrTy, .reg x))⟩ = res ∧
      handBack st dst res = runCallWith M k st (some dst) .ccc ptrTy g args O := by
  refine ⟨_, rfl, ?_⟩
  have e : ∀ rc : RunCall, execInstrsBy rc s' [.call (some x) ptrTy g ops] =
      match rc s' (some x) .ccc ptrTy g (ops.map (fun a => evalTypedOperand s' a.1 a.2)) with
      | .inl o => .inl o
      | .inr t => .inr t := fun rc => rfl
  have h' := (execInstrs_append (RC M O k) is [.call (some x) ptrTy g ops] _ _ h).trans (e _)
  rw [ha] at h'
  rcases call_shape M O k ptrTy rfl g args st.mem st.globals with ⟨o, h1, h2⟩ | ⟨v, m', h2⟩
  · have h3 : execInstrsBy (RC M O k) (commitPhis s (evalPhis s s.prevBlock [])) (is ++ [.call (some x) ptrTy g ops]) = .inl o := by
      refine h'.trans ?_
      show (match runCallWith M k s' (some x) .ccc ptrTy g args O with | .inl o => (Sum.inl o : Sum ExecOutcome ExecState) | .inr t => Sum.inr t) = _
      rw [h2 s' x hm hg]
    rw [h2 st dst rfl rfl]
    simp only [execBlockBy, h3]
    cases o with
    | returned rv => exact absurd rfl (h1 rv)
    | ub => rfl
    | outOfFuel => rfl
  · have h3 : execInstrsBy (RC M O k) (commitPhis s (evalPhis s s.prevBlock [])) (is ++ [.call (some x) ptrTy g ops]) =
        .inr (bindReg { s' with mem := m' } x v) := by
      refine h'.trans ?_
      show (match runCallWith M k s' (some x) .ccc ptrTy g args O with | .inl o => (Sum.inl o : Sum ExecOutcome ExecState) | .inr t => Sum.inr t) = _
      rw [h2 s' x hm hg]
    rw [h2 st dst rfl rfl]
    simp only [execBlockBy, h3]
    have e : evalTypedOperand (bindReg { s' with mem := m' } x v) ptrTy (.reg x) = v := by
      show ((List.lookup x ((x, v) :: _)).getD .poison) = v
      simp
    rw [e]; rfl

theorem ptrTy_ll : ptrTy = (RKind.words 0).ll := rfl

theorem natOut_call {M : LLVMModule} {O : Oracle} {name old : String} (hn : reserved.contains name = false)
    (h : fnOf M name = some (natOut name old)) (st : ExecState) (v : BitVec 64) (pa pb : Ptr) (k : Nat) (dst : RegName) :
    runCallWith M (k + 1) st (some dst) .ccc ptrTy name [.bits .i64 v, .ptr pa, .ptr pb] O =
      runCallWith M k st (some dst) .ccc ptrTy old [.ptr (v <<< 1 ||| 1#64), .ptr pa, .ptr pb] O := by
  obtain ⟨n1, n2⟩ := intrinsic_none hn [.bits .i64 v, .ptr pa, .ptr pb]
  obtain ⟨res, h1, h2⟩ := tail_call (M := M) (O := O) (k := k) (f := k) (fn := natOut name old) (st := st)
    (s := bindReg (bindReg (bindReg { mem := st.mem, globals := st.globals } "v" (.bits .i64 v)) "a" (.ptr pa)) "b" (.ptr pb))
    (l := "entry") (x := "s") (g := old)
    (is := [.shl "d" .none .i64 (.reg "v") (c64 1), .or_ "t" .i64 (.reg "d") (c64 1), .inttoptr "n" .i64 (.reg "t") 0])
    (ops := [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")])
    (args := [.ptr (v <<< 1 ||| 1#64), .ptr pa, .ptr pb]) rfl rfl rfl
    (by
      refine congrArg (· :: _) (congrArg LLVMVal.ptr ?_)
      exact BitVec.setWidth_eq _) dst
  exact (run_fn (r := .words 0) n1 n2 h rfl rfl rfl h1).trans h2

theorem natIn_call {M : LLVMModule} {O : Oracle} {name word old : String} (hn : reserved.contains name = false)
    (h : fnOf M name = some (natIn name word old)) (st : ExecState) (t : BitVec 64) (pa pb : Ptr) (k : Nat) (dst : RegName) :
    (t &&& 1#64 = 1#64 → runCallWith M (k + 2) st (some dst) .ccc ptrTy name [.ptr t, .ptr pa, .ptr pb] O =
      runCallWith M (k + 1) st (some dst) .ccc ptrTy word [.bits .i64 (t >>> 1), .ptr pa, .ptr pb] O) ∧
    (t &&& 1#64 ≠ 1#64 → runCallWith M (k + 2) st (some dst) .ccc ptrTy name [.ptr t, .ptr pa, .ptr pb] O =
      runCallWith M (k + 1) st (some dst) .ccc ptrTy old [.ptr t, .ptr pa, .ptr pb] O) := by
  obtain ⟨n1, n2⟩ := intrinsic_none hn [.ptr t, .ptr pa, .ptr pb]
  let s0 := bindReg (bindReg (bindReg { mem := st.mem, globals := st.globals } "n" (.ptr t)) "a" (.ptr pa)) "b" (.ptr pb)
  let s1 : ExecState := bindReg (bindReg (bindReg s0 "t" (.bits .i64 (t.setWidth 64))) "bit" (.bits .i64 (t.setWidth 64 &&& 1#64)))
    "tagged" (.bits .i1 (if (t.setWidth 64 &&& 1#64) == 1#64 then 1#1 else 0#1))
  have he : ∀ b : LLVMBlock, (if (t &&& 1#64) == 1#64 then ⟨"small", [], [.lshr "v" false .i64 (.reg "t") (c64 1),
        .call (some "r") ptrTy word [(.int .i64, .reg "v"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
        .ret (some (ptrTy, .reg "r"))⟩ else ⟨"big", [], [.call (some "s") ptrTy old [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
        .ret (some (ptrTy, .reg "s"))⟩) = b →
      execBlockBy (RC M O (k + 1)) (natIn name word old) (k + 2) s0 ⟨"entry", [], [.ptrtoint "t" 0 (.reg "n") .i64, .and_ "bit" .i64 (.reg "t") (c64 1),
        .icmp "tagged" .eq (.int .i64) (.reg "bit") (c64 1)], .condBr (.reg "tagged") "small" "big"⟩ =
      execBlockBy (RC M O (k + 1)) (natIn name word old) (k + 1) { s1 with prevBlock := some "entry" } b := by
    intro b hb
    rw [execBlock_eq (st' := s1) rfl]
    show (match evalOperand s1 (.reg "tagged") with | _ => _) = _
    subst hb
    have e : t.setWidth 64 = t := BitVec.setWidth_eq _
    have e' : evalOperand s1 (.reg "tagged") = .bits .i1 (if (t &&& 1#64) == 1#64 then 1#1 else 0#1) := by
      show LLVMVal.bits .i1 (if (t.setWidth 64 &&& 1#64) == 1#64 then 1#1 else 0#1) = _
      rw [e]
    simp only [stepTerm, e']
    cases (t &&& 1#64) == 1#64 <;> rfl
  constructor
  · intro ht
    obtain ⟨res, h1, h2⟩ := tail_call (M := M) (O := O) (k := k + 1) (f := k) (fn := natIn name word old) (st := st)
      (s := { s1 with prevBlock := some "entry" })
      (l := "small") (x := "r") (g := word) (is := [.lshr "v" false .i64 (.reg "t") (c64 1)])
      (ops := [(.int .i64, .reg "v"), (ptrTy, .reg "a"), (ptrTy, .reg "b")])
      (args := [.bits .i64 (t >>> 1), .ptr pa, .ptr pb]) rfl rfl rfl
      (by
        have e : (t.setWidth 64) >>> 1 = t >>> 1 := by rw [BitVec.setWidth_eq]
        exact congrArg (· :: _) (congrArg (LLVMVal.bits .i64) e)) dst
    exact (run_fn (r := .words 0) n1 n2 h rfl rfl rfl ((he _ (ite_eq_left (by rw [ht]; rfl))).trans h1)).trans h2
  · intro ht
    obtain ⟨res, h1, h2⟩ := tail_call (M := M) (O := O) (k := k + 1) (f := k) (fn := natIn name word old) (st := st)
      (s := { s1 with prevBlock := some "entry" })
      (l := "big") (x := "s") (g := old) (is := [])
      (ops := [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")])
      (args := [.ptr t, .ptr pa, .ptr pb]) rfl rfl rfl rfl dst
    exact (run_fn (r := .words 0) n1 n2 h rfl rfl rfl ((he _ (ite_eq_right (fun e => ht (eq_of_beq e)))).trans h1)).trans h2

end LeanNative.Loop.E3
