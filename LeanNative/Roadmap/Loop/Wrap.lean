import LeanNative.Roadmap.Loop.Lower

/-!
# The function around a kernel

A kernel takes words, and pointers with sizes. A function that Lean code calls takes Lean objects.
`wrap` makes, from a description, the function between them:

* `entry` reads the size of every array argument and evaluates the guard;
* `fast` asks the runtime for the result object, lets the kernel write into it, sets its size and gives
  back the owned arguments;
* `fallback` calls the original function with the same arguments.

The guard is an expression over the variables that the kernel's parameters set: the value of a word, the
size in bytes of an array. To it the generator adds that every array has less than `2^63` bytes.
The result is always a new object, so it does not matter whether an argument is shared or persistent.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- A parameter of the Lean function. -/
inductive PKind where
  /-- An unboxed word, zero extended to `to` for the kernel. -/
  | word (w to : IntWidth)
  /-- A `ByteArray`. -/
  | bytes (owned : Bool)
  /-- An `Array UInt32`; the kernel sees its slots, eight bytes for each element. -/
  | words (owned : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- The result of the Lean function. For a new array: the size in bytes of the buffer that the kernel
fills. -/
inductive RKind where
  | word (w : IntWidth)
  | bytes (size : Exp .i64)
  | words (size : Exp .i64)
  /-- An `Array UInt32` of at most `size / 8` elements. The kernel fills the object itself from its second word on,
  so it says how many elements there are. -/
  | upto (size : Exp .i64)
  deriving Repr

structure Desc where
  /-- The symbol that Lean code calls. -/
  name : String
  /-- The symbol of the function as Lean compiled it. -/
  old : String
  /-- The symbol of the kernel. -/
  kernel : String
  params : List PKind
  guard : Exp .i1
  ret : RKind
  deriving Repr

def PKind.pty : PKind → PTy
  | .word _ to => .word to
  | _ => .bytes

def PKind.ll : PKind → LLVMType
  | .word w _ => .int w
  | _ => ptrTy

def PKind.owned : PKind → Bool
  | .word _ _ => false
  | .bytes o | .words o => o

def RKind.ll : RKind → LLVMType
  | .word w => .int w
  | _ => ptrTy

/-! ## Runtime functions -/

def mkArray := "lean_native_rt_mk_empty_array_with_capacity"
def mkBytes := "lean_native_rt_mk_empty_byte_array"
def decRef := "lean_native_rt_dec_ref"

/-! ## Arguments -/

def c64 (v : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 v)

/-- The arguments for the kernel: code, the operands of its variables, the operands to pass. -/
structure ArgCode where
  is : List LLVMInstr
  vm : VMap
  ops : List (LLVMType × Operand)
  n : Nat

/-- Parameter `j` of the wrapper is register `j`; new registers from `n` on. -/
def argCode : Nat → List PKind → VMap → Nat → ArgCode
  | _, [], vm, n => ⟨[], vm, [], n⟩
  | j, .word w to :: ps, vm, n =>
    let e := lowerConv false w to (reg j) n
    let r := argCode (j + 1) ps (vm.set (.int to, j) e.op) e.n
    ⟨e.is ++ r.is, r.vm, (.int to, e.op) :: r.ops, r.n⟩
  | j, .bytes _ :: ps, vm, n =>
    let r := argCode (j + 1) ps (vm.set (.i64, j) (reg (n + 1))) (n + 3)
    ⟨[gep n (reg j) (c64 8), .load (rn (n + 1)) false (.int .i64) (reg n) 1,
      gep (n + 2) (reg j) (c64 24)] ++ r.is,
      r.vm, (ptrTy, reg (n + 2)) :: (.int .i64, reg (n + 1)) :: r.ops, r.n⟩
  | j, .words _ :: ps, vm, n =>
    let r := argCode (j + 1) ps (vm.set (.i64, j) (reg (n + 3))) (n + 4)
    ⟨[gep n (reg j) (c64 8), .load (rn (n + 1)) false (.int .i64) (reg n) 1,
      gep (n + 2) (reg j) (c64 24), .mul (rn (n + 3)) .none .i64 (reg (n + 1)) (c64 8)] ++ r.is,
      r.vm, (ptrTy, reg (n + 2)) :: (.int .i64, reg (n + 3)) :: r.ops, r.n⟩

def wrapParams : Nat → List PKind → List LLVMParam
  | _, [] => []
  | j, p :: ps => ⟨rn j, p.ll, []⟩ :: wrapParams (j + 1) ps

/-- The parameters as arguments of a call. -/
def sameArgs : Nat → List PKind → List (LLVMType × Operand)
  | _, [] => []
  | j, p :: ps => (p.ll, reg j) :: sameArgs (j + 1) ps

/-- Give back the owned arguments. -/
def releases : Nat → List PKind → List LLVMInstr
  | _, [] => []
  | j, p :: ps =>
    if p.owned then .call none .void decRef [(ptrTy, reg j)] :: releases (j + 1) ps
    else releases (j + 1) ps

/-- Every array has less than `2^63` bytes. -/
def smallE : Nat → List PKind → Exp .i1
  | _, [] => .lit 1#1
  | j, .word _ _ :: ps => smallE (j + 1) ps
  | j, _ :: ps => .bin .and_ (.cmp .ult (.var (w := .i64) j) (.lit (BitVec.ofNat 64 (2 ^ 63)))) (smallE (j + 1) ps)

def Desc.test (d : Desc) : Exp .i1 := .bin .and_ (smallE 0 d.params) d.guard

/-! ## The function -/

/-- The boxed number `e`. -/
def boxE (e : Exp .i64) : Exp .i64 := .bin .add (.bin .mul e (.lit 2#64)) (.lit 1#64)

/-- Allocate, run the kernel, set the size: `count` elements in `size` bytes. The new object is register
`(result vm size count n).2`. -/
def fillCode (vm : VMap) (ops : List (LLVMType × Operand)) (kernel make : String)
    (size count : Exp .i64) (n : Nat) : List LLVMInstr × Nat :=
  let s := lowerE vm size n
  let c := lowerE vm count s.n
  let t := lowerE vm (boxE count) c.n
  let q := t.n
  (s.is ++ (c.is ++ (t.is ++ [.inttoptr (rn q) .i64 t.op 0,
    .call (some (rn (q + 1))) ptrTy make [(ptrTy, reg q)],
    gep (q + 2) (reg (q + 1)) (c64 24),
    .call (some (rn (q + 3))) ptrTy kernel (ops ++ [(ptrTy, reg (q + 2)), (.int .i64, s.op)]),
    gep (q + 4) (reg (q + 1)) (c64 8),
    .store false (.int .i64) c.op (reg (q + 4)) 1])), q + 1)

/-- Allocate an array with room for `count` elements and let the kernel fill it from offset 8 on: size, capacity,
slots. The clear extent is 0. -/
def capCode (vm : VMap) (ops : List (LLVMType × Operand)) (kernel make : String) (count : Exp .i64) (n : Nat) :
    List LLVMInstr × Nat :=
  let t := lowerE vm (boxE count) n
  let q := t.n
  (t.is ++ [.inttoptr (rn q) .i64 t.op 0,
    .call (some (rn (q + 1))) ptrTy make [(ptrTy, reg q)],
    gep (q + 2) (reg (q + 1)) (c64 8),
    .call (some (rn (q + 3))) ptrTy kernel (ops ++ [(ptrTy, reg (q + 2)), (.int .i64, c64 0)])], q + 1)

/-- The number of elements in `size` bytes of slots. -/
def slotCount (size : Exp .i64) : Exp .i64 := .bin .lshr size (.lit 3#64)

def Desc.args (d : Desc) : ArgCode :=
  argCode 0 d.params (fun v => v.1.zeroOp) d.params.length

def Desc.testCode (d : Desc) : ECode := lowerE d.args.vm d.test d.args.n

/-- The code of the fast block before the owned arguments are given back, and the result register. -/
def Desc.fastCode (d : Desc) : List LLVMInstr × Nat :=
  let a := d.args
  let n := d.testCode.n
  match d.ret with
  | .word w => ([.call (some (rn n)) (.int w) d.kernel a.ops], n)
  | .bytes size => fillCode a.vm a.ops d.kernel mkBytes size size n
  | .words size => fillCode a.vm a.ops d.kernel mkArray size (slotCount size) n
  | .upto size => capCode a.vm a.ops d.kernel mkArray (slotCount size) n

def Desc.entry (d : Desc) : LLVMBlock :=
  ⟨"entry", [], d.args.is ++ d.testCode.is, .condBr d.testCode.op "fast" "fallback"⟩

def Desc.fast (d : Desc) : LLVMBlock :=
  ⟨"fast", [], d.fastCode.1 ++ releases 0 d.params, .ret (some (d.ret.ll, reg d.fastCode.2))⟩

def Desc.fallback (d : Desc) : LLVMBlock :=
  ⟨"fallback", [], [.call (some "old") d.ret.ll d.old (sameArgs 0 d.params)],
    .ret (some (d.ret.ll, .reg "old"))⟩

/-- **The generator.** -/
def wrap (d : Desc) : LLVMFn :=
  { name := d.name, retTy := d.ret.ll, params := wrapParams 0 d.params
    blocks := [d.entry, d.fast, d.fallback] }

/-- The declarations that the wrapper needs, besides those of the kernel. -/
def Desc.externs (d : Desc) : List LLVMExtern :=
  [⟨mkArray, ptrTy, [ptrTy], none, []⟩, ⟨mkBytes, ptrTy, [ptrTy], none, []⟩,
   ⟨decRef, .void, [ptrTy], none, []⟩, ⟨d.old, d.ret.ll, d.params.map PKind.ll, none, []⟩]

/-- The module of a kernel with the wrapper added. -/
def wrapInto (d : Desc) (M : LLVMModule) : LLVMModule :=
  { M with externs := M.externs ++ d.externs, fns := M.fns ++ [wrap d] }

end LeanNative.Loop
