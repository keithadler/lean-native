import LeanNative.Transform.Replace.Kernel
import LeanNative.IR.LNIR0

/-!
# Step 2a: `lower`, from a loop kernel to an `LNIR0` declaration

Parameters are the variables `0 .. n-1`; every other variable comes from a counter, so each variable
is bound at one place only, also across the two branches of the guard. The shape is

    count; init; i0 := 0
    jp loop (i, acc) := if i < count then (step; jmp loop (i + 1, step)) else (result; ret result)
    jmp loop (i0, init)

Only word arithmetic, one `guard` and jumps: no allocation, call, reference counting or boxing.
-/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0

abbrev i64 : LNIRType := .scalar .i64

def Op.prim : Op → PrimOp
  | .add => .add .i64
  | .sub => .sub .i64
  | .mul => .mul .i64
  | .div => .udiv .i64
  | .mod => .urem .i64
  | .and => .band .i64
  | .or => .bor .i64
  | .xor => .bxor .i64

def Cmp.prim : Cmp → PrimOp
  | .eq => .eq .i64
  | .lt => .ult .i64
  | .le => .ule .i64

/-- The operation `(address, index) ↦ byte`, as a word. No function of this name exists. -/
def readByte : String := "thread_byte"

/-- Code for an expression, then `k` with the variable of the result and the next fresh variable.
`iv` and `av` are the variables of `idx` and `acc`. A conditional evaluates both branches and
selects. A `bytes` parameter is one word, the address of its first byte, and a read of it is the call
`readByte`, which the backend writes as a load. The caller guarantees that the index is below the size.
`size` and reads of `arr64` are not lowered: nothing that makes code accepts them. -/
def Exp.code (iv av : VarId) : Exp → VarId → (VarId → VarId → Code) → Code
  | .lit n, c, k => .letLit c i64 (.word .i64 (BitVec.ofNat 64 n)) (k c (c + 1))
  | .param p, c, k => k p c
  | .idx, c, k => k iv c
  | .acc, c, k => k av c
  | .bin op a b, c, k =>
      a.code iv av c fun x c => b.code iv av c fun y c =>
        .letOp c i64 op.prim [x, y] (k c (c + 1))
  | .ite cmp a b t e, c, k =>
      a.code iv av c fun x c => b.code iv av c fun y c =>
      t.code iv av c fun u c => e.code iv av c fun w c =>
        .letOp c (.scalar .i1) cmp.prim [x, y] <|
        .letOp (c + 1) i64 (.select .i64) [c, u, w] (k (c + 1) (c + 2))
  | .size _, c, k => .letLit c i64 (.word .i64 0#64) (k c (c + 1))
  | .read p j, c, k => j.code iv av c fun x c => .call c i64 readByte [p, x] (k c (c + 1))

/-- How many variables the code of an expression binds: `c, c + 1, ...` without gaps. -/
def Exp.fresh : Exp → Nat
  | .lit _ | .size _ => 1
  | .read _ j => j.fresh + 1
  | .param _ | .idx | .acc => 0
  | .bin _ a b => a.fresh + b.fresh + 1
  | .ite _ a b t e => a.fresh + b.fresh + t.fresh + e.fresh + 2

/-- One turn of the loop. `n` holds the count, `i` the index, `a` the accumulator; `c` is fresh.
The second branch starts above the variables of the first. `fin r c` ends it with the result `r`. -/
def K.turn (k : K) (n i a c : VarId) (fin : VarId → VarId → Code := fun r _ => .ret r) : Code :=
  .guard (.wordUlt .i64 i n)
    (k.step.code i a c fun s c =>
      .letLit c i64 (.word .i64 1#64) <|
      .letOp (c + 1) i64 (.add .i64) [i, c] <|
      .jmp 0 [c + 1, s])
    (k.result.code i a (c + k.step.fresh + 2) fin)

def loopParams (c : VarId) : List Param :=
  [{ id := c, name := "i", ty := i64 }, { id := c + 1, name := "acc", ty := i64 }]

def K.body (k : K) (fin : VarId → VarId → Code := fun r _ => .ret r) : Code :=
  k.count.code 0 0 k.params.length fun n c =>
  k.init.code 0 0 c fun z c =>
    .letLit c i64 (.word .i64 0#64) <|
    .jp 0 (loopParams (c + 1)) (k.turn n (c + 1) (c + 2) (c + 3) fin) <|
    .jmp 0 [c, z]

def Ty.param (i : VarId) : Ty → Param
  | .u64 => { id := i, ty := i64 }
  | .arr64 => { id := i, ty := .obj, borrow := true }
  | .bytes => { id := i, ty := i64 }

/-- Parameters with the ids `s, s + 1, ...`. -/
def paramsFrom : VarId → List Ty → List Param
  | _, [] => []
  | s, t :: ts => t.param s :: paramsFrom (s + 1) ts

def lower (name : String) (k : K) : Decl :=
  { name, params := paramsFrom 0 k.params, retTy := i64, body := k.body }

end LeanNative.Replace
