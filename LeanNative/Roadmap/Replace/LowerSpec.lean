import LeanNative.Semantics.Equiv
import LeanNative.Roadmap.Replace.Kernel

/-!
# Step 2a: what `lower` and `install` must satisfy for word parameters

Statements only. `lower` and `install` are arguments here, so nobody can weaken the statement
together with the implementation. Array parameters are step 2b and have their own contract.

A `K` with word parameters reads no object, owns none and returns none. The call can therefore
promise that the heap is unchanged, and no reference counting rule is needed.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- All parameters are words. -/
def K.scalar (k : K) : Bool := k.params.all (· == .u64)

/-- The machine value of a word. -/
def word (x : UInt64) : Semantics.Val := .word .i64 x.toBitVec

/-- The value of `k` on word arguments, in parameter order. -/
def K.value (k : K) (xs : List UInt64) : UInt64 := k.run (xs.map Val.u64)

/-- Types and borrow marks, in order. -/
def sig (d : Decl) : List (LNIRType × Bool) := d.params.map fun p => (p.ty, p.borrow)

def K.sig (k : K) : List (LNIRType × Bool) := k.params.map fun _ => (.scalar .i64, false)

/-- Operand and result types of the operations `lower` may use. -/
def wordOp : PrimOp → Option (List ScalarTy × ScalarTy)
  | .add .i64 | .sub .i64 | .mul .i64 | .udiv .i64 | .urem .i64
  | .band .i64 | .bor .i64 | .bxor .i64 => some ([.i64, .i64], .i64)
  | .eq .i64 | .ult .i64 | .ule .i64 => some ([.i64, .i64], .i1)
  | .select .i64 => some ([.i1, .i64, .i64], .i64)
  | _ => none

def wordCond (vars : List (VarId × ScalarTy)) : GuardCond → Bool
  | .varTrue v => vars.lookup v == some .i1
  | .wordEq .i64 a b | .wordUlt .i64 a b =>
      vars.lookup a == some .i64 && vars.lookup b == some .i64
  | _ => false

/-- Word-only code: every variable and join point is in scope, every type annotation is right, no
object, call or symbol occurs. `OmniEval` checks none of the annotations. -/
def wordCode (vars : List (VarId × ScalarTy)) (jps : List (JoinPointId × Nat)) : Code → Bool
  | .letLit x ty (.word .i64 _) k => ty == .scalar .i64 && wordCode ((x, .i64) :: vars) jps k
  | .letOp x ty op args k =>
      match wordOp op with
      | some (as, r) => ty == .scalar r && args.map (vars.lookup ·) == as.map some &&
          wordCode ((x, r) :: vars) jps k
      | none => false
  | .jp j ps body k =>
      ps.all (fun p => p.ty == .scalar .i64 && !p.borrow) &&
        wordCode (ps.map (fun p => (p.id, .i64)) ++ vars) ((j, ps.length) :: jps) body &&
        wordCode vars ((j, ps.length) :: jps) k
  | .jmp j args => jps.lookup j == some args.length && args.all (vars.lookup · == some .i64)
  | .guard c a b => wordCond vars c && wordCode vars jps a && wordCode vars jps b
  | .ret x => vars.lookup x == some .i64
  | _ => false

/-- Variables and join points bound in word-only code. -/
def binders : Code → List VarId × List JoinPointId
  | .letLit x _ _ k | .letOp x _ _ _ k => (x :: (binders k).1, (binders k).2)
  | .jp j ps body k => (ps.map (·.id) ++ (binders body).1 ++ (binders k).1,
      j :: (binders body).2 ++ (binders k).2)
  | .guard _ a b => ((binders a).1 ++ (binders b).1, (binders a).2 ++ (binders b).2)
  | _ => ([], [])

/-- The interface and the form of the lowered declaration. -/
structure Shape (name : String) (k : K) (d : Decl) : Prop where
  name_eq : d.name = name
  sig_eq : Replace.sig d = k.sig
  ret_eq : d.retTy = .scalar .i64
  code_ok : wordCode (d.params.map fun p => (p.id, .i64)) [] d.body = true
  vars_nodup : (d.params.map (·.id) ++ (binders d.body).1).Nodup
  jps_nodup : (binders d.body).2.Nodup
  not_recursive : d.recursive = false

/-- Any call of `name` with words for the parameters behaves as if the result variable were bound to
`k.value` in an unchanged heap, whatever follows the call. The same variable may be passed twice. -/
def CallOK (P : ProgEnv) (name : String) (k : K) : Prop :=
  ∀ (env : VarEnv) (jps : JPEnv) (h : Heap) (vars : List VarId) (xs : List UInt64)
    (dst : VarId) (rest : Code) (Q : Semantics.Val → Heap → Prop),
    xs.length = k.params.length →
    vars.mapM env.lookup? = some (xs.map word) →
    OmniEval P (env.bind dst (word (k.value xs))) jps h rest Q →
    OmniEval P env jps h (.call dst (.scalar .i64) name vars rest) Q

/-- The obligation on `lower`: for every `k`, name and program that resolves the name to it. No
assumption about external calls: the body makes none. -/
def LowerSpec (lower : String → K → Decl) : Prop :=
  ∀ (name : String) (k : K), k.wf = true → k.scalar = true →
    Shape name k (lower name k) ∧
    ∀ P : ProgEnv, P.decls.find? (·.name == name) = some (lower name k) → CallOK P name k

/-- A module in which `name` can be replaced by `k`. Stated without `install`. A declaration without
parameters is a constant, read through `constReads` and not by a call, so it is excluded. The C
wrapper of a constant read is a symbol of its own and must not have this name. -/
def Replaceable (m : LNIR0.Module) (name : String) (k : K) : Prop :=
  k.params ≠ [] ∧ ∃ pre d post, m.decls = pre ++ d :: post ∧
    d.name = name ∧ sig d = k.sig ∧ d.retTy = .scalar .i64 ∧
    (∀ e ∈ pre ++ post, e.name ≠ name) ∧ (∀ s ∈ m.externSigs, s.1 ≠ name) ∧
    (∀ r ∈ m.constReads, r.1 ≠ name)

/-- `m'` is `m` with the one declaration of that name replaced, all else the same and in place. -/
def Replaced (lower : String → K → Decl) (m m' : LNIR0.Module) (name : String) (k : K) : Prop :=
  ∃ pre d post, m.decls = pre ++ d :: post ∧ d.name = name ∧
    m' = { m with decls := pre ++ lower name k :: post }

/-- The obligation on `install`: it answers exactly on the replaceable modules, only with the
replaced module, and calls in that module have the meaning of `k`. -/
def InstallSpec (lower : String → K → Decl)
    (install : LNIR0.Module → String → K → Option LNIR0.Module) : Prop :=
  ∀ (m : LNIR0.Module) (name : String) (k : K), k.wf = true → k.scalar = true →
    (Replaceable m name k → ∃ m', install m name k = some m') ∧
    (∀ m', install m name k = some m' →
      Replaceable m name k ∧ Replaced lower m m' name k ∧
      ∀ P : ProgEnv, P.decls = m'.decls → CallOK P name k)

/-- `divisor_sum` as data. -/
def kDivisorSum : K where
  params := [.u64]
  count := .param 0
  init := .lit 0
  step := .ite .eq (.bin .mod (.param 0) (.bin .add .idx (.lit 1))) (.lit 0)
    (.bin .add .acc (.bin .add .idx (.lit 1))) .acc
  result := .acc

example : kDivisorSum.wf = true ∧ kDivisorSum.scalar = true := by decide
example (x : UInt64) : kDivisorSum.denote x = kDivisorSum.value [x] := rfl

/-- Subtraction: tells swapped parameters of equal type apart. -/
def kSub : K where
  params := [.u64, .u64]
  count := .lit 0
  init := .bin .sub (.param 0) (.param 1)
  step := .acc
  result := .acc

example : kSub.wf = true ∧ kSub.scalar = true := by decide
example : kSub.value [7, 2] = 5 ∧ kSub.value [2, 7] ≠ 5 := by decide

/-- The value does not depend on the heap or on names: two calls in a row are both covered. -/
theorem CallOK.ret {P name k} (H : CallOK P name k) (env : VarEnv) (h : Heap) (vars xs dst)
    (hl : xs.length = k.params.length) (hv : vars.mapM env.lookup? = some (xs.map word)) :
    OmniEval P env [] h (.call dst (.scalar .i64) name vars (.ret dst))
      (fun v t => v = word (k.value xs) ∧ t = h) :=
  H env [] h vars xs dst _ _ hl hv
    (.ret (v := word (k.value xs)) (by simp [VarEnv.lookup?, VarEnv.bind]) (by simp [valWellFormed, word]) ⟨rfl, rfl⟩)

end LeanNative.Replace
