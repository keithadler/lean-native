import LeanNative.Roadmap.Loop.Mach.AssignProof
import Feas.Words

/-!
# From assigned code to ARM64 instructions

Word register `n < 16` is `xn` and vector register `n < 16` is `v(16+n)`; x16, x17, v0, v1, p0 and p1
are scratch inside one operation. `emit` is total. It is correct for code that `fit` accepts.

Vectors use NEON, except `compress`: NEON has no such instruction and needs a table of shuffles, SVE
has `COMPACT`. The predicate there covers the first 128 bits only, so the vector length of the CPU
does not matter.
-/

namespace ArmLower

open Arm64 LeanNative.Loop LeanNative.Loop.Mach LeanNative.Backend.TargetIR

abbrev Arm := List Arm64.Instr

def x (n : Nat) : Reg := .gpr (BitVec.ofNat 5 n)

/-! ## Operands -/

/-- Bits `16 * i` to `16 * i + 15`. -/
def part (v : BitVec 64) (i : Nat) : BitVec 16 := v.extractLsb' (16 * i) 16

def movk (d : Nat) (v : BitVec 64) (i : Nat) : Arm :=
  if part v i = 0 then [] else [.moveWide .W64 .MOVK (x d) (part v i) (16 * i)]

def movImm (d : Nat) (v : BitVec 64) : Arm :=
  if ~~~v = (part (~~~v) 0).setWidth 64 then [.moveWide .W64 .MOVN (x d) (part (~~~v) 0) 0]
  else .moveWide .W64 .MOVZ (x d) (part v 0) 0 :: (movk d v 1 ++ (movk d v 2 ++ movk d v 3))

/-- An operand in a register: `x k` for a constant that is not 0. -/
def opR (k : Nat) : Opd Nat → Arm × Reg
  | .reg n => ([], x n)
  | .imm v => if v = 0 then ([], .xzr) else (movImm k v, x k)

/-- A 12-bit constant. -/
def imm12 : Opd Nat → Option (BitVec 12)
  | .imm v => if v = (v.setWidth 12).setWidth 64 then some (v.setWidth 12) else none
  | .reg _ => none

/-! ## Operations -/

def mov (d : Nat) : Opd Nat → Arm
  | .reg n => [.logicalShift .W64 .ORR (x d) .xzr (x n) .LSL 0]
  | .imm v => movImm d v

/-- Both operands in registers. -/
def two (a b : Opd Nat) (f : Reg → Reg → Arm) : Arm :=
  (opR 16 a).1 ++ ((opR 17 b).1 ++ f (opR 16 a).2 (opR 17 b).2)

def addSub (op : AddSubOp) (d : Reg) (a b : Opd Nat) : Arm :=
  match a, imm12 b with
  | .reg n, some c => [.addSubImm .W64 op d (x n) c false]
  | _, _ => two a b fun a b => [.addSubShift .W64 op d a b .LSL 0]

def logic (op : LogicalOp) (d : Nat) (a b : Opd Nat) : Arm :=
  two a b fun a b => [.logicalShift .W64 op (x d) a b .LSL 0]

/-- A shift; a constant amount goes into the instruction. -/
def shift (op : DataProc2Op) (f : Nat → BitfieldOp × Nat × Nat) (d : Nat) (a : Opd Nat) :
    Opd Nat → Arm
  | .reg n => (opR 16 a).1 ++ [.dataProc2 .W64 op (x d) (opR 16 a).2 (x n)]
  | .imm v =>
    let (o, r, s) := f (v.toNat % 64)
    (opR 16 a).1 ++ [.bitfield .W64 o (x d) (opR 16 a).2 r s]

def bin (d : Nat) (op : BinOp) (a b : Opd Nat) : Arm :=
  match op with
  | .add => addSub .ADD (x d) a b
  | .sub => addSub .SUB (x d) a b
  | .mul => two a b fun a b => [.dataProc3 .W64 .MADD (x d) a b .xzr]
  | .udiv => two a b fun a b => [.dataProc2 .W64 .UDIV (x d) a b]
  | .urem =>
    match a, b with
    | .imm v, .imm w => movImm d (v % w)
    | .reg n, b => (opR 17 b).1 ++
        [.dataProc2 .W64 .UDIV (x 16) (x n) (opR 17 b).2,
          .dataProc3 .W64 .MSUB (x d) (x 16) (opR 17 b).2 (x n)]
    | .imm v, .reg n => movImm 16 v ++
        [.dataProc2 .W64 .UDIV (x 17) (x 16) (x n), .dataProc3 .W64 .MSUB (x d) (x 17) (x n) (x 16)]
  | .and_ => logic .AND d a b
  | .or_ => logic .ORR d a b
  | .xor => logic .EOR d a b
  | .shl => shift .LSLV (fun k => (.UBFM, (64 - k) % 64, 63 - k)) d a b
  | .lshr => shift .LSRV (fun k => (.UBFM, k, 63)) d a b
  | .ashr => shift .ASRV (fun k => (.SBFM, k, 63)) d a b

/-- The condition code of `op` after `cmp`, and that of its negation. -/
def code : CmpOp → CondCode × CondCode
  | .eq => (.EQ, .NE)
  | .ne => (.NE, .EQ)
  | .ult => (.CC, .CS)
  | .ule => (.LS, .HI)
  | .slt => (.LT, .GE)
  | .sle => (.LE, .GT)

def cmp (c : Cond Nat) : Arm := addSub .SUBS .xzr c.a c.b

def memSize : IntWidth → MemWidth
  | .i8 => .B8
  | .i16 => .H16
  | .i32 => .W32
  | _ => .X64

/-- The width field of a load: only 64-bit loads name an `x` register. -/
def regWidth : IntWidth → RegWidth
  | .i8 | .i16 | .i32 => .W32
  | _ => .W64

/-- The address `b + o`, for an access of `n` bytes. -/
def address (n : Nat) (b : Nat) (o : Opd Nat) : Arm × AddrMode :=
  match o with
  | .reg i => ([], .RegOffset (x b) (x i) .UXTX 0)
  | .imm v =>
    if v.toNat % n = 0 ∧ v.toNat / n < 4096 then ([], .Offset (x b) v)
    else (movImm 17 v, .RegOffset (x b) (x 17) .UXTX 0)

/-! ## Vectors -/

def v (n : Nat) : BitVec 5 := BitVec.ofNat 5 (16 + n)

/-- The register field; 31 is the zero register. -/
def field : Reg → BitVec 5
  | .gpr i => i
  | _ => 31#5

/-- An operation on 128 bits with two sources. -/
def same (u : Bool) (size : BitVec 2) (op d n m : BitVec 5) : Arm64.Instr := .simdThreeSame true u size m op n d

/-- The size field for lanes of `k` bits. -/
def size (k : Nat) : BitVec 2 := if k = 64 then 3 else 2

def elem (k : Nat) : SveElemSize := if k = 64 then .D64 else .S32

/-- The number of one bits: the sum over the bytes of v0. -/
def pop (d : Nat) (r : Reg) : Arm :=
  [.fmovGprVec true 1 0 7 (field r) 0, .simdTwoRegMisc false false 0 5 0 0, .simdAcrossLanes false false 0 0x1b 0 0,
    .fmovGprVec true 1 0 6 0 (BitVec.ofNat 5 d)]

def vbin (k d a b : Nat) : VBin → Arm
  | .and_ => [same false 0 3 (v d) (v a) (v b)]
  | .or_ => [same false 2 3 (v d) (v a) (v b)]
  | .xor => [same true 0 3 (v d) (v a) (v b)]
  | .add => [same false (size k) 0x10 (v d) (v a) (v b)]
  | .sub => [same true (size k) 0x10 (v d) (v a) (v b)]
  | _ => []

def vcmp (k d a b : Nat) : CmpOp → Arm
  | .eq => [same true (size k) 0x11 (v d) (v a) (v b)]
  | .ne => [same true (size k) 0x11 (v d) (v a) (v b), .simdTwoRegMisc true true 0 5 (v d) (v d)]
  | .ult => [same true (size k) 6 (v d) (v b) (v a)]
  | .ule => [same true (size k) 7 (v d) (v b) (v a)]
  | .slt => [same false (size k) 6 (v d) (v b) (v a)]
  | .sle => [same false (size k) 7 (v d) (v b) (v a)]

def vset (d : Nat) : VRhs Nat → Arm
  | .mov a => [same false 2 3 (v d) (v a) (v a)]
  | .splat k a => (opR 16 a).1 ++
      [.simdInsDup true false (if k = 64 then 8 else 4) 1 (field (opR 16 a).2) (v d)]
  | .bin k op a b => vbin k d a b op
  | .cmp k op a b => vcmp k d a b op
  | .blend c a b => [same false 0 3 0 (v a) (v c), same false 1 3 1 (v b) (v c), same false 2 3 (v d) 0 1]
  | .ext n a b => [.simdExt true (v b) (BitVec.ofNat 4 n) (v a) (v d)]
  | .compress k c a =>
    [.sve (.ptrue (elem k) false (if k = 64 then 2 else 4) 0), .sve (.intCmpImm (elem k) .ne 0 (v c) 0 1),
      .sve (.compact (k = 64) 1 (v a) (v d))]
  | .load b o => (address 16 b o).1 ++ [.ldrSimd .Q128 (v d) (address 16 b o).2]

def ins : Mach.Instr Nat → Arm
  | .set d r =>
    match r with
    | .opd a => mov d a
    | .bin op a b => bin d op a b
    | .ext signed w a => (opR 16 a).1 ++
        [.bitfield .W64 (if signed then .SBFM else .UBFM) (x d) (opR 16 a).2 0 (w.bits - 1)]
    | .cset c => cmp c ++ [.condSelect .W64 .CSINC (x d) .xzr .xzr (code c.op).2]
    | .csel c a b => cmp c ++ two a b fun a b => [.condSelect .W64 .CSEL (x d) a b (code c.op).1]
    | .pop a => (opR 16 a).1 ++ pop d (opR 16 a).2
    | .load w b o => (address w.byteSize b o).1 ++
        [.ldr (regWidth w) (memSize w) false (x d) (address w.byteSize b o).2]
    | .lane k i a =>
        [.simdInsDup (k = 64) false (BitVec.ofNat 5 (if k = 64 then 16 * i + 8 else 8 * i + 4)) 7 (v a) (BitVec.ofNat 5 d)]
  | .store w b o a =>
    (opR 16 a).1 ++
      ((address w.byteSize b o).1 ++ [.str (memSize w) (opR 16 a).2 (address w.byteSize b o).2])
  | .vset d r => vset d r
  | .vstore b o a => (address 16 b o).1 ++ [.strSimd .Q128 (v a) (address 16 b o).2]

/-! ## Branches -/

/-- A jump over `n` instructions, itself included. -/
def ahead (n : Nat) : BitVec 64 := BitVec.ofNat 64 (4 * n)

def emit : Code Nat → Arm
  | .skip => []
  | .ins i => ins i
  | .seq a b => emit a ++ emit b
  | .ite c a b =>
    let a := emit a
    let b := emit b
    if b = [] then cmp c ++ (.bCond (code c.op).2 (ahead (a.length + 1)) :: a)
    else cmp c ++ (.bCond (code c.op).2 (ahead (a.length + 2)) ::
      (a ++ (.b (ahead (b.length + 1)) :: b)))
  | .loop pre c body =>
    let p := emit pre ++ cmp c
    let b := emit body
    .b (ahead (b.length + 1)) :: (b ++ (p ++ [.bCond (code c.op).1 (-ahead (b.length + p.length))]))

/-! ## The code that is covered -/

def okO : Opd Nat → Bool
  | .reg n => decide (n < 16)
  | .imm _ => true

def okC (c : Cond Nat) : Bool := okO c.a && okO c.b

def okW (w : IntWidth) : Bool := w == .i8 || w == .i16 || w == .i32 || w == .i64

/-- Lanes of 32 or 64 bits. -/
def okK (k : Nat) : Bool := k == 32 || k == 64

def okV (n : Nat) : Bool := decide (n < 16)

def okR : Rhs Nat → Bool
  | .opd a => okO a
  | .bin _ a b => okO a && okO b
  | .ext _ w a => decide (w.bits ≤ 64) && okO a
  | .cset c => okC c
  | .csel c a b => okC c && okO a && okO b
  | .pop a => okO a
  | .load w b o => okW w && decide (b < 16) && okO o
  | .lane k i a => okK k && decide (i < 128 / k) && okV a

def okVR : VRhs Nat → Bool
  | .mov a => okV a
  | .splat k a => okK k && okO a
  | .bin k op a b => (op == .and_ || op == .or_ || op == .xor || op == .add || op == .sub) && okK k && okV a && okV b
  | .cmp k _ a b | .compress k a b => okK k && okV a && okV b
  | .blend c a b => okV c && okV a && okV b
  | .ext n a b => decide (n < 16) && okV a && okV b
  | .load b o => decide (b < 16) && okO o

def okI : Mach.Instr Nat → Bool
  | .set d r => decide (d < 16) && okR r
  | .store w b o a => okW w && decide (b < 16) && okO o && okO a
  | .vset d r => okV d && okVR r
  | .vstore b o a => decide (b < 16) && okO o && okV a

def fit : Code Nat → Bool
  | .skip => true
  | .ins i => okI i
  | .seq a b => fit a && fit b
  | .ite c a b => okC c && fit a && fit b
  | .loop p c b => fit p && okC c && fit b

end ArmLower
