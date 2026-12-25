/-!
# `K`: the loop language of the replacement gate (step 1)

Plain data with a meaning in Lean. One counted loop over one `UInt64` accumulator, reading scalar
and borrowed `Array UInt64` or `ByteArray` parameters. Nothing here is compiled into a program.
-/

namespace LeanNative.Replace

/-- Parameter types. A fixed list, without erased or type arguments. -/
inductive Ty where
  | u64
  | arr64
  | bytes
  deriving DecidableEq

inductive Op where
  | add | sub | mul | div | mod | and | or | xor

inductive Cmp where
  | eq | lt | le

/-- Word expressions. `param i` and the array index in `size`/`read` count all parameters from 0. -/
inductive Exp where
  | lit (n : Nat)
  | param (i : Nat)
  | idx
  | acc
  | bin (op : Op) (a b : Exp)
  | ite (c : Cmp) (a b t e : Exp)
  | size (arr : Nat)
  | read (arr : Nat) (i : Exp)

/-- `acc := init; for idx in [0, count) do acc := step; return result`.
`count` and `init` see only parameters, `step` sees everything, `result` sees parameters and `acc`. -/
structure K where
  params : List Ty
  count : Exp
  init : Exp
  step : Exp
  result : Exp

@[reducible] def Ty.Interp : Ty → Type
  | .u64 => UInt64
  | .arr64 => Array UInt64
  | .bytes => ByteArray

inductive Val where
  | u64 (v : UInt64)
  | arr64 (a : Array UInt64)
  | bytes (a : ByteArray)

def Ty.toVal : (t : Ty) → t.Interp → Val
  | .u64, v => .u64 v
  | .arr64, a => .arr64 a
  | .bytes, a => .bytes a

def Val.word : Val → UInt64
  | .u64 v => v
  | .arr64 _ | .bytes _ => 0

def Val.size : Val → Nat
  | .u64 _ => 0
  | .arr64 a => a.size
  | .bytes a => a.size

/-- Element `i` as a word, or 0 where there is none. -/
def Val.get : Val → Nat → UInt64
  | .u64 _, _ => 0
  | .arr64 a, i => a.getD i 0
  | .bytes a, i => (a.data.getD i 0).toUInt64

/-- Parameter `i`, or the word 0 where there is none (excluded by `K.wf`). -/
def arg : List Val → Nat → Val
  | [], _ => .u64 0
  | v :: _, 0 => v
  | _ :: vs, i + 1 => arg vs i

def Op.eval : Op → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

def Cmp.eval : Cmp → UInt64 → UInt64 → Bool
  | .eq, a, b => a == b
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

/-- Meaning of an expression. A read outside the array gives 0. -/
def Exp.eval (vs : List Val) (i acc : UInt64) : Exp → UInt64
  | .lit n => UInt64.ofNat n
  | .param p => (arg vs p).word
  | .idx => i
  | .acc => acc
  | .bin op a b => op.eval (a.eval vs i acc) (b.eval vs i acc)
  | .ite c a b t e =>
      if c.eval (a.eval vs i acc) (b.eval vs i acc) then t.eval vs i acc else e.eval vs i acc
  | .size p => UInt64.ofNat (arg vs p).size
  | .read p j => (arg vs p).get (j.eval vs i acc).toNat

/-- The curried function type of a parameter list: the n-th argument is the n-th parameter. -/
@[reducible] def Fn : List Ty → Type
  | [] => UInt64
  | t :: ts => t.Interp → Fn ts

/-- Collects the arguments in order. -/
def curry : (ts : List Ty) → (List Val → UInt64) → Fn ts
  | [], g => g []
  | t :: ts, g => fun x => curry ts fun vs => g (t.toVal x :: vs)

def K.run (k : K) (vs : List Val) : UInt64 :=
  let n := k.count.eval vs 0 0
  let z := k.init.eval vs 0 0
  k.result.eval vs 0 (n.toNat.fold (fun i _ a => k.step.eval vs (UInt64.ofNat i) a) z)

def K.denote (k : K) : Fn k.params := curry k.params k.run

/-- `allowIdx`/`allowAcc` say which loop variables are in scope. -/
def Exp.wf (ps : List Ty) (allowIdx allowAcc : Bool) : Exp → Bool
  | .lit n => decide (n < 2 ^ 64)
  | .param p => ps[p]? == some .u64
  | .idx => allowIdx
  | .acc => allowAcc
  | .bin _ a b => a.wf ps allowIdx allowAcc && b.wf ps allowIdx allowAcc
  | .ite _ a b t e =>
      a.wf ps allowIdx allowAcc && b.wf ps allowIdx allowAcc &&
        t.wf ps allowIdx allowAcc && e.wf ps allowIdx allowAcc
  | .size p => ps[p]? == some .arr64 || ps[p]? == some .bytes
  | .read p j => (ps[p]? == some .arr64 || ps[p]? == some .bytes) && j.wf ps allowIdx allowAcc

def K.wf (k : K) : Bool :=
  k.count.wf k.params false false && k.init.wf k.params false false &&
    k.step.wf k.params true true && k.result.wf k.params false true

end LeanNative.Replace
