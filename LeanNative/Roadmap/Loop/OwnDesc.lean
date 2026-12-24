import LeanNative.Driver.InPlace
import LeanNative.Roadmap.Loop.WrapDesc

/-!
# A function that overwrites its message if nobody else has it

Definitions only, for the driver; the theorems are in `OwnStream.lean` and `WrapOwn.lean`.

`InPlace.allSizes` reads the message from input 2 and writes the result into buffer 0. `ownProgram` is the
same program with the message as the first content of buffer 0: it reads and writes this one buffer. Its
parameter 2 is only the size.

`wrapOwn` makes the function that Lean code calls, for two borrowed arrays and an owned `ByteArray`:

* `entry` reads the size of the message; if it is no multiple of 64 or not less than `2^63`,
  `fallback` calls the original function;
* `ask` asks the runtime whether the reference to the message is the only one;
* `own`: it is. The kernel `ownProgram` works on the bytes of the message, with clear extent 0, and the
  message object is returned;
* `new`: it is not. The wrapper `wrap d` of `InPlace.allSizes` makes a new object.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.InPlace (off storeChunk chunks guarded)
open LeanNative.KRules (q)

/-- As `InPlace.readChunk`, from buffer 0. -/
def ownRead (j : Nat) : Stmt := .vload 16 .i32 (80 + j) (.priv 0) (off j)

/-- Read 64 bytes and overwrite them. Only one chunk of the message is in a register at a time. -/
def ownChunk (j : Nat) : Stmt := .seq (ownRead j) (storeChunk j)

/-- The accesses of one batch, chunk by chunk; the last batch may have less than 16 blocks. The final
state is that of `InPlace.access`, which makes all reads first (`access_own`). -/
def ownAccess : Stmt := .ite (.cmp .ule (off 16) (q 2)) (chunks ownChunk 0 16) (chunks (guarded ownChunk) 0 15)

def ownProgram (name : String) (pre work : Stmt) : K where
  name := name
  params := [.bytes, .bytes, .word .i64]
  out := .into (q 2)
  body := .seq pre (.for_ 3 (.lit 0) (q 2) (.lit 1024#64)
    (.seq work ownAccess))

def isExclusive := "lean_native_rt_is_exclusive_obj"

structure Owned where
  /-- The symbol that Lean code calls. -/
  name : String
  /-- The kernel that works on the message. -/
  kernel : String
  /-- The numbers of bytes in the slots of the two arrays. -/
  size0 : Nat
  size1 : Nat
  /-- The wrapper that makes a new object. `inner.old` is the function as Lean compiled it. -/
  inner : Desc
  /-- How the target returns 8 bits from a C function: `zeroext` or nothing. -/
  ext : Option ParamAttr
  deriving Repr

/-- The message has a multiple of 64 bytes, less than `2^63`. -/
def ownTest : Exp .i1 :=
  .bin .and_ (.cmp .eq (.bin .and_ (.var (w := .i64) 2) (.lit 63#64)) (.lit 0#64))
    (.cmp .ult (.var (w := .i64) 2) (.lit (BitVec.ofNat 64 (2 ^ 63))))

def ownVars : VMap := VMap.set (fun v => v.1.zeroOp) (.i64, 2) (reg 4)

def ownCode : ECode := lowerE ownVars ownTest 5

def Owned.entry : LLVMBlock :=
  ⟨"entry", [], [gep 3 (reg 2) (c64 8), .load (rn 4) false (.int .i64) (reg 3) 1] ++ ownCode.is,
    .condBr ownCode.op "ask" "fallback"⟩

def ownArgs : List (LLVMType × Operand) := [(ptrTy, reg 0), (ptrTy, reg 1), (ptrTy, reg 2)]

def Owned.ask (v : Owned) : LLVMBlock :=
  ⟨"ask", [], [.call (some (rn ownCode.n)) (.int .i8) isExclusive [(ptrTy, reg 2)] .ccc v.ext,
    .icmp (rn (ownCode.n + 1)) .eq (.int .i8) (reg ownCode.n) (.constInt .i8 1)],
    .condBr (reg (ownCode.n + 1)) "own" "new"⟩

/-- First new register of the block `own`. -/
def ownN : Nat := ownCode.n + 2

def Owned.own (v : Owned) : LLVMBlock :=
  ⟨"own", [], [gep ownN (reg 0) (c64 24), gep (ownN + 1) (reg 1) (c64 24), gep (ownN + 2) (reg 2) (c64 24),
    .call (some (rn (ownN + 3))) ptrTy v.kernel
      [(ptrTy, reg ownN), (.int .i64, c64 v.size0), (ptrTy, reg (ownN + 1)), (.int .i64, c64 v.size1),
       (.int .i64, reg 4), (ptrTy, reg (ownN + 2)), (.int .i64, c64 0)]], .ret (some (ptrTy, reg 2))⟩

def Owned.new (v : Owned) : LLVMBlock :=
  ⟨"new", [], [.call (some "made") ptrTy v.inner.name ownArgs], .ret (some (ptrTy, .reg "made"))⟩

def Owned.fallback (v : Owned) : LLVMBlock :=
  ⟨"fallback", [], [.call (some "old") ptrTy v.inner.old ownArgs], .ret (some (ptrTy, .reg "old"))⟩

/-- **The generator for an owned message.** -/
def wrapOwn (v : Owned) : LLVMFn :=
  { name := v.name, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩, ⟨rn 1, ptrTy, []⟩, ⟨rn 2, ptrTy, []⟩]
    blocks := [Owned.entry, v.ask, v.own, v.new, v.fallback] }

/-- The check of the finished module, as `Desc.placed`: `k` makes a new object, `k'` works in place. -/
def Owned.placed (v : Owned) (k k' : K) (M : LLVMModule) : Bool :=
  v.inner.placed k M && fnOf M v.name == some (wrapOwn v) && fnOf M k'.name == some (lower k') &&
  v.kernel == k'.name && !reserved.contains v.name && (fnOf M isExclusive).isNone

/-- The names of the new functions do not meet those of `M`. -/
def Owned.fresh (v : Owned) (M : LLVMModule) : Bool :=
  v.inner.fresh M && !(isExclusive :: wrapTaken).contains v.name && v.inner.name != isExclusive &&
  v.inner.name != v.name && v.name != v.inner.old && v.inner.old != isExclusive &&
  M.fns.all fun f => ![v.name, isExclusive].contains f.name

/-! ## A stream cipher with a key of 8 words and a nonce of 3 -/

/-- The statements of a stream program. -/
abbrev streamPre (s : KRules.Stream) : Stmt := (KRules.streamParts s).1
abbrev streamWork (s : KRules.Stream) : Stmt := (KRules.streamParts s).2

def streamInto (s : KRules.Stream) : K := KRules.streamAll s
def streamOwn (s : KRules.Stream) : K := ownProgram "k1_stream_own" (streamPre s) (streamWork s)

/-- The constants, the rounds and the rotations of RFC 8439. -/
def chachaS : KRules.Stream where
  constants := [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]
  schedule := [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15],
    [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]]
  rotations := [16, 12, 8, 7]
  rounds := 10
  start := 1

/-- The wrapper for a new object. -/
def streamDesc (name old : String) : Desc where
  name := name
  old := old
  kernel := "e2_stream"
  params := [.words false, .words false, .bytes true]
  guard := ownTest
  ret := .bytes InPlace.blockBytes

def streamOwned (name old inner : String) (ext : Option ParamAttr) : Owned :=
  ⟨name, "k1_stream_own", 64, 24, streamDesc inner old, ext⟩

end LeanNative.Loop
