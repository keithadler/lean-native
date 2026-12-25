import LeanNative.Semantics.Equiv
import LeanNative.Transform.Replace.Kernel
import LeanNative.Transform.ParCheck

/-!
# What `lower` must satisfy for word parameters

Statements only. `lower` is an argument here, so nobody can weaken the statement together with the
implementation. Array parameters are not covered.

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
object, call or symbol occurs; with `r` it may contain the operation `readByte`, which is no function.
`OmniEval` checks none of the annotations. -/
def wordCode (r : Bool) (vars : List (VarId × ScalarTy)) (jps : List (JoinPointId × Nat)) : Code → Bool
  | .letLit x ty (.word .i64 _) k => ty == .scalar .i64 && wordCode r ((x, .i64) :: vars) jps k
  | .letOp x ty op args k =>
      match wordOp op with
      | some (as, t) => ty == .scalar t && args.map (vars.lookup ·) == as.map some &&
          wordCode r ((x, t) :: vars) jps k
      | none => false
  | .call x ty fn args k => r && fn == readByte && ty == .scalar .i64 &&
      args.map (vars.lookup ·) == [some .i64, some .i64] && wordCode r ((x, .i64) :: vars) jps k
  | .jp j ps body k =>
      ps.all (fun p => p.ty == .scalar .i64 && !p.borrow) &&
        wordCode r (ps.map (fun p => (p.id, .i64)) ++ vars) ((j, ps.length) :: jps) body &&
        wordCode r vars ((j, ps.length) :: jps) k
  | .jmp j args => jps.lookup j == some args.length && args.all (vars.lookup · == some .i64)
  | .guard c a b => wordCond vars c && wordCode r vars jps a && wordCode r vars jps b
  | .ret x => vars.lookup x == some .i64
  | _ => false

/-- The interface and the form of the lowered declaration. -/
structure Shape (name : String) (k : K) (d : Decl) : Prop where
  name_eq : d.name = name
  sig_eq : Replace.sig d = k.sig
  ret_eq : d.retTy = .scalar .i64
  code_ok : wordCode false (d.params.map fun p => (p.id, .i64)) [] d.body = true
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

end LeanNative.Replace
