import LeanNative.Roadmap.Loop.OwnDesc
import LeanNative.Roadmap.Loop.CheckDesc
import LeanNative.Driver.LifeBandK

/-!
# A checked function that writes the result into its argument

Definitions only, for the driver; the theorems are in `ConsumeExec.lean` and `WrapConsume.lean`.

`K.consume name j k` is the program `k` with input `j` as the first content of buffer 0: each read of input `j`
becomes a read of buffer 0. This is the same function if every such read happens before the first change of
buffer 0 (`Stmt.early`), and if `k` does not depend on what is in buffer 0 at the start.

`CheckedOwn` is `Checked` with one more function between `front` and `wrap inner`:

* `front` calls `mid` in place of `inner`;
* `mid` makes the test of `inner` (on threads: one that is stronger, see `LifeParDesc.lean`). If it holds, `mid` asks the runtime whether the reference to the array is the
  only one. If it is, the consuming kernel works on the bytes of the array, with clear extent 0, and the array
  itself is returned. In all other cases `mid` calls `inner`, which is the same as before.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## The program -/

def Src.fromBuf (j b : Nat) : Src → Src
  | .inp i => if i = j then .priv b else .inp i
  | .priv c => .priv c

/-- Read buffer `b` in place of input `j`. -/
def Stmt.fromBuf (j b : Nat) : Stmt → Stmt
  | .seq c d => .seq (c.fromBuf j b) (d.fromBuf j b)
  | .load w x src off => .load w x (src.fromBuf j b) off
  | .vload n w x src off => .vload n w x (src.fromBuf j b) off
  | .prefetch src off loc => .prefetch (src.fromBuf j b) off loc
  | .ite e c d => .ite e (c.fromBuf j b) (d.fromBuf j b)
  | .for_ x lo hi step body => .for_ x lo hi step (body.fromBuf j b)
  | .alloc a size body => .alloc a size (body.fromBuf j b)
  | .while_ fuel e body => .while_ fuel e (body.fromBuf j b)
  | c => c

/-- No read of input `j`. -/
def Stmt.free (j : Nat) : Stmt → Bool
  | .load _ _ src _ | .vload _ _ _ src _ | .prefetch src _ _ => match src with | .inp i => i != j | .priv _ => true
  | .seq c d | .ite _ c d => c.free j && d.free j
  | .for_ _ _ _ _ body | .alloc _ _ body | .while_ _ _ body => body.free j
  | _ => true

/-- Buffer `b` is not written and not hidden by a new buffer. -/
def Stmt.keeps (b : Nat) : Stmt → Bool
  | .store _ a _ _ | .vstore _ _ a _ _ => a != b
  | .seq c d | .ite _ c d => c.keeps b && d.keeps b
  | .for_ _ _ _ _ body | .while_ _ _ body => body.keeps b
  | .alloc a _ body => a != b && body.keeps b
  | _ => true

/-- Every read of input `j` happens before the first change of buffer `b`. -/
def Stmt.early (j b : Nat) : Stmt → Bool
  | .seq c d => (c.keeps b && d.early j b) || (c.early j b && d.free j)
  | .ite _ c d => c.early j b && d.early j b
  | .alloc a _ body => a != b && body.early j b
  | c => c.keeps b || c.free j

/-- Input `j` in buffer 0. The parameter for its size stays, as a word. -/
def K.consume (name : String) (j : Nat) (k : K) : K :=
  { name, params := k.params.set j (.word .i64), body := k.body.fromBuf j 0, out := k.out }

/-! ## The functions -/

structure CheckedOwn where
  /-- `front`, `inner` and `oneOut` as for a new object. -/
  base : Checked
  /-- The function between `front` and `inner`. -/
  mid : String
  /-- The consuming kernel. -/
  kernel : String
  /-- How the target returns 8 bits from a C function: `zeroext` or nothing. -/
  ext : Option ParamAttr
  /-- When the consuming kernel may run. -/
  test : Exp .i1
  deriving Repr

/-- The number is in register 0, the size of the array in register 3. -/
def midVars : VMap := (VMap.set (fun v => v.1.zeroOp) (.i64, 0) (reg 0)).set (.i64, 1) (reg 3)

namespace CheckedOwn
variable (v : CheckedOwn)

def midCode : ECode := lowerE midVars v.test 4

/-- The function in front, with a call of `mid`. -/
def front : Checked := { v.base with inner := { v.base.inner with name := v.mid } }

def entry : LLVMBlock :=
  ⟨"entry", [], [gep 2 (reg 1) (c64 8), .load (rn 3) false (.int .i64) (reg 2) 1] ++ v.midCode.is,
    .condBr v.midCode.op "ask" "new"⟩

def ask : LLVMBlock :=
  ⟨"ask", [], [.call (some (rn v.midCode.n)) (.int .i8) isExclusive [(ptrTy, reg 1)] .ccc v.ext,
    .icmp (rn (v.midCode.n + 1)) .eq (.int .i8) (reg v.midCode.n) (.constInt .i8 1)],
    .condBr (reg (v.midCode.n + 1)) "own" "new"⟩

def own : LLVMBlock :=
  ⟨"own", [], [gep (v.midCode.n + 2) (reg 1) (c64 24),
    .call (some (rn (v.midCode.n + 3))) ptrTy v.kernel
      [(.int .i64, reg 0), (.int .i64, reg 3), (ptrTy, reg (v.midCode.n + 2)), (.int .i64, c64 0)]],
    .ret (some (ptrTy, reg 1))⟩

def new : LLVMBlock :=
  ⟨"new", [], [] ++ [.call (some (rn (v.midCode.n + 4))) ptrTy v.base.inner.name [(.int .i64, reg 0), (ptrTy, reg 1)]],
    .ret (some (ptrTy, reg (v.midCode.n + 4)))⟩

def midFn : LLVMFn :=
  { name := v.mid, retTy := ptrTy, params := [⟨rn 0, .int .i64, []⟩, ⟨rn 1, ptrTy, []⟩]
    blocks := [v.entry, v.ask, v.own, v.new] }

/-- The new functions, the one that Lean code calls last. -/
def fns : List LLVMFn :=
  [Checked.oneOut v.base.inner.old v.base.old, wrap v.base.inner, v.midFn, v.front.front]

/-- The check of the finished module: `k` makes a new object, `k'` works in place, `c` reads the array. -/
def placed (k k' c : K) (M : LLVMModule) : Bool :=
  v.base.inner.placed k M && fnOf M v.base.name == some v.front.front &&
  fnOf M v.base.inner.old == some (Checked.oneOut v.base.inner.old v.base.old) &&
  fnOf M c.name == some (lower c) && v.base.check == c.name && !reserved.contains v.base.name &&
  fnOf M v.mid == some v.midFn && !reserved.contains v.mid &&
  fnOf M k'.name == some (lower k') && v.kernel == k'.name && (fnOf M isExclusive).isNone

/-- The names of the new functions differ, and do not meet those of `M`. -/
def fresh (M : LLVMModule) : Bool :=
  v.base.fresh M && !(isExclusive :: wrapTaken).contains v.mid &&
  ![v.base.name, v.base.inner.name, v.base.inner.old, v.base.old].contains v.mid &&
  ![v.base.name, v.base.inner.name, v.base.inner.old, v.base.old].contains isExclusive &&
  M.fns.all fun f => ![v.mid, isExclusive].contains f.name

end CheckedOwn

/-- The grid kernel that works in the memory of the grid. -/
def gridOwn : K := Life.bands.consume "k2_grid_own" 1

def gridCheckedOwn (name old inner mid : String) (ext : Option ParamAttr) : CheckedOwn :=
  ⟨gridChecked name old inner true, mid, gridOwn.name, ext, gridE⟩

end LeanNative.Loop
