import LeanNative.Backend.LLVMAst.Syntax

/-!
# `K`: a loop language with private byte buffers

Plain data with a total meaning. Nothing here mentions LLVM except the word widths `IntWidth`.

* Expressions are pure and total: shift amounts are taken modulo the width, `x / 0 = 0`, `x % 0 = x`.
* A private buffer lives exactly as long as the body of its `alloc`; it starts zeroed.
* Out of range access is total (a load reads 0 for absent bytes, a store does nothing) and clears
  the flag `St.ok`. `K.inBounds` is that flag at the end of the run: a computable check.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

inductive BinOp where
  | add | sub | mul | udiv | urem | and_ | or_ | xor | shl | lshr | ashr
  deriving Repr, DecidableEq, Inhabited

inductive CmpOp where
  | eq | ne | ult | ule | slt | sle
  deriving Repr, DecidableEq, Inhabited

/-- Typed expressions. A comparison has width `i1`, the condition of `sel`. -/
inductive Exp : IntWidth → Type where
  | lit {w : IntWidth} (v : BitVec w.bits) : Exp w
  | var {w : IntWidth} (i : Nat) : Exp w
  | bin {w : IntWidth} (op : BinOp) (a b : Exp w) : Exp w
  | cmp {w : IntWidth} (op : CmpOp) (a b : Exp w) : Exp .i1
  | sel {w : IntWidth} (c : Exp .i1) (a b : Exp w) : Exp w
  /-- Conversion to any width: extension (by sign if `signed`) or truncation. -/
  | conv {w : IntWidth} (signed : Bool) (w' : IntWidth) (a : Exp w) : Exp w'
  /-- The number of one bits. -/
  | popcount (a : Exp .i64) : Exp .i64
  deriving Repr

/-- Operations on vectors, lane by lane. -/
inductive VBin where
  | add | sub | mul | and_ | or_ | xor | shl | lshr | ashr | umin | umax | smin | smax
  deriving Repr, DecidableEq, Inhabited

/-- Vectors of `n` lanes of width `w`. -/
inductive VExp : Nat → IntWidth → Type where
  /-- The same word in every lane. -/
  | splat {n : Nat} {w : IntWidth} (e : Exp w) : VExp n w
  | var {n : Nat} {w : IntWidth} (i : Nat) : VExp n w
  | bin {n : Nat} {w : IntWidth} (op : VBin) (a b : VExp n w) : VExp n w
  /-- Lane `i` is that of `t` if `a i op b i`, else that of `e`. -/
  | sel {n : Nat} {w' w : IntWidth} (op : CmpOp) (a b : VExp n w') (t e : VExp n w) : VExp n w
  /-- Lane `i` is lane `mask[i]` (modulo `2 * m`) of `a` followed by `b`; a missing entry is 0. -/
  | shuffle {n m : Nat} {w : IntWidth} (mask : List Nat) (a b : VExp m w) : VExp n w
  /-- The lanes of `v` whose mask bit is set, in order from lane 0 on; the other lanes are 0. -/
  | compress {n : Nat} {w : IntWidth} (m : VExp n .i1) (v : VExp n w) : VExp n w
  deriving Repr

/-- A buffer that can be read: a borrowed input (by parameter position) or a private buffer.
Stores name a private buffer directly, so a borrowed input cannot be written. -/
inductive Src where
  | inp (j : Nat)
  | priv (b : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | set (w : IntWidth) (x : Nat) (e : Exp w)
  /-- `x := ` the little-endian word of width `w` at byte offset `off`. -/
  | load (w : IntWidth) (x : Nat) (src : Src) (off : Exp .i64)
  | store (w : IntWidth) (b : Nat) (off : Exp .i64) (e : Exp w)
  | ite (c : Exp .i1) (a b : Stmt)
  /-- `for x = lo; x < hi; x += step`. The bounds are evaluated once. `x` is local to the loop. -/
  | for_ (x : Nat) (lo hi step : Exp .i64) (body : Stmt)
  /-- Private zeroed buffer `b` of `size` bytes, released after `body`. -/
  | alloc (b : Nat) (size : Exp .i64) (body : Stmt)
  /-- `while c do body`, for at most `fuel` rounds; `c` is tested before each round. The run is out
  of contract (`ok` is cleared) if `c` still holds after `fuel` rounds. No code is made for `fuel`. -/
  | while_ (fuel : Exp .i64) (c : Exp .i1) (body : Stmt)
  /-- Vector variable `x` of its shape. -/
  | vset (n : Nat) (w : IntWidth) (x : Nat) (e : VExp n w)
  /-- `n` words of width `w`, one after the other, from byte offset `off`. -/
  | vload (n : Nat) (w : IntWidth) (x : Nat) (src : Src) (off : Exp .i64)
  | vstore (n : Nat) (w : IntWidth) (b : Nat) (off : Exp .i64) (e : VExp n w)
  /-- Word variable `x :=` lane `i` of `e`; 0 for `n ≤ i`. -/
  | lane (n : Nat) (w : IntWidth) (x : Nat) (e : VExp n w) (i : Nat)
  deriving Repr

/-- A parameter. A word at position `j` is variable `j` of its width. A borrowed byte array at
position `j` is `Src.inp j`, and variable `j` of width `i64` is its size in bytes. -/
inductive PTy where
  | word (w : IntWidth)
  | bytes
  deriving Repr, DecidableEq, Inhabited

/-- The result: a word, or private buffer 0. For `buf` the program allocates it before the body.
For `into` it is a buffer of the caller, whose pointer and size in bytes are two more parameters at
the end; the caller must pass the value of `size`. Both start zeroed: the program clears the
caller's buffer first, so its old content has no influence. -/
inductive Out where
  | word (w : IntWidth) (e : Exp w)
  | buf (size : Exp .i64)
  | into (size : Exp .i64)
  deriving Repr

structure K where
  name : String
  params : List PTy
  body : Stmt
  out : Out
  deriving Repr

inductive Arg where
  | word (w : IntWidth) (v : BitVec w.bits)
  | bytes (b : ByteArray)

inductive Res where
  | word (w : IntWidth) (v : BitVec w.bits)
  | buf (b : ByteArray)
  deriving DecidableEq

/-! ## Variables -/

/-- What a variable holds: a word or a vector. -/
inductive Ty where
  | int (w : IntWidth)
  | vec (n : Nat) (w : IntWidth)
  deriving Repr, DecidableEq, Inhabited

@[match_pattern] abbrev Ty.i64 : Ty := .int .i64

@[reducible] def Ty.Val : Ty → Type
  | .int w => BitVec w.bits
  | .vec n w => Vector (BitVec w.bits) n

def Ty.zero : (t : Ty) → t.Val
  | .int _ => 0
  | .vec n _ => Vector.replicate n 0

/-- Variables of different shape are different. -/
abbrev Var := Ty × Nat

/-- Values of the variables; an absent variable is 0. -/
abbrev Env := List ((v : Var) × v.1.Val)

namespace Env

def get : Env → (v : Var) → v.1.Val
  | [], v => v.1.zero
  | ⟨u, a⟩ :: r, v => if h : u = v then h ▸ a else get r v

def set : Env → (v : Var) → v.1.Val → Env
  | [], v, b => [⟨v, b⟩]
  | ⟨u, a⟩ :: r, v, b => if u = v then ⟨v, b⟩ :: r else ⟨u, a⟩ :: set r v b

theorem get_set_same (e : Env) (v : Var) (b : v.1.Val) : (e.set v b).get v = b := by
  induction e with
  | nil => simp [set, get]
  | cons p r ih =>
    obtain ⟨u, a⟩ := p
    by_cases h : u = v <;> simp [set, get, h, ih]

theorem get_set_ne (e : Env) {v u : Var} (b : v.1.Val) (hne : u ≠ v) :
    (e.set v b).get u = e.get u := by
  induction e with
  | nil => simp [set, get, Ne.symm hne]
  | cons p r ih =>
    obtain ⟨t, a⟩ := p
    by_cases h : t = v
    · subst h; simp [set, get, Ne.symm hne]
    · by_cases h' : t = u
      · subst h'; simp [set, get, h]
      · simp [set, get, h, h', ih]

end Env

/-! ## Buffers -/

/-- Byte `i`, 0 out of range. -/
def getB (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

def setB (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v else b

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The little-endian number in the `n` bytes at `off`. -/
def readLE (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (getB b off).toNat + 256 * readLE b (off + 1) n

def writeLE (b : ByteArray) (off : Nat) : Nat → Nat → ByteArray
  | 0, _ => b
  | n + 1, v => writeLE (setB b off (UInt8.ofNat (v % 256))) (off + 1) n (v / 256)

/-- Words of `n` bytes, one after the other. -/
def writeWords (b : ByteArray) (off n : Nat) : List Nat → ByteArray
  | [] => b
  | v :: vs => writeWords (writeLE b off n v) (off + n) n vs

/-- The private buffers; an absent buffer is empty. -/
abbrev Bufs := Array ByteArray

namespace Bufs

def get (bs : Bufs) (b : Nat) : ByteArray := bs.getD b ByteArray.empty

def put (bs : Bufs) (b : Nat) (v : ByteArray) : Bufs :=
  (bs ++ Array.replicate (b + 1 - bs.size) ByteArray.empty).set! b v

theorem get_put_same (bs : Bufs) (b : Nat) (v : ByteArray) : (bs.put b v).get b = v := by
  have h : b < bs.size + (b + 1 - bs.size) := by omega
  simp [get, put, h]

theorem get_put_ne (bs : Bufs) {b c : Nat} (v : ByteArray) (h : c ≠ b) :
    (bs.put b v).get c = bs.get c := by
  simp only [get, put, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, Ne.symm h, ite_false, Array.getElem?_append,
    Array.getElem?_replicate]
  split
  · rfl
  · split <;> simp_all

end Bufs

/-! ## Meaning -/

def BinOp.eval {n : Nat} : BinOp → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => a / b
  | .urem, a, b => a % b
  | .and_, a, b => a &&& b
  | .or_, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % n)
  | .lshr, a, b => a >>> (b.toNat % n)
  | .ashr, a, b => a.sshiftRight (b.toNat % n)

def CmpOp.eval {n : Nat} : CmpOp → BitVec n → BitVec n → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ult, a, b => a.ult b
  | .ule, a, b => a.ule b
  | .slt, a, b => a.slt b
  | .sle, a, b => a.sle b

def VBin.eval {n : Nat} : VBin → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and_, a, b => a &&& b
  | .or_, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % n)
  | .lshr, a, b => a >>> (b.toNat % n)
  | .ashr, a, b => a.sshiftRight (b.toNat % n)
  | .umin, a, b => if a.ult b then a else b
  | .umax, a, b => if a.ult b then b else a
  | .smin, a, b => if a.slt b then a else b
  | .smax, a, b => if a.slt b then b else a

/-- The number of one bits. -/
def ones (x : BitVec 64) : Nat := (List.range 64).countP x.getLsbD

/-- The condition of `sel` and `ite`. -/
def truth (c : BitVec 1) : Bool := c == 1#1

def Exp.eval (env : Env) : {w : IntWidth} → Exp w → BitVec w.bits
  | _, .lit v => v
  | w, .var i => env.get (.int w, i)
  | _, .bin op a b => op.eval (a.eval env) (b.eval env)
  | _, .cmp op a b => BitVec.ofBool (op.eval (a.eval env) (b.eval env))
  | _, .sel c a b => if truth (c.eval env) then a.eval env else b.eval env
  | _, .conv signed w' a =>
    if signed then (a.eval env).signExtend w'.bits else (a.eval env).setWidth w'.bits
  | _, .popcount a => BitVec.ofNat 64 (ones (a.eval env))

/-- The entry of a shuffle mask for lane `i`, in range for two vectors of `m > 0` lanes. -/
def maskAt (mask : List Nat) (m i : Nat) : Nat := mask.getD i 0 % (2 * m)

/-- The words whose mask bit is set, in order. -/
def keptLanes {n k : Nat} (m : Vector (BitVec 1) n) (v : Vector (BitVec k) n) : List (BitVec k) :=
  (List.finRange n).filterMap fun i => if m[i] == 1#1 then some v[i] else none

/-- The kept words from lane 0 on, then zeros. -/
def pack {n k : Nat} (m : Vector (BitVec 1) n) (v : Vector (BitVec k) n) : Vector (BitVec k) n :=
  let l := keptLanes m v
  Vector.ofFn fun i => l.getD i.val 0

def VExp.eval (env : Env) : {n : Nat} → {w : IntWidth} → VExp n w → Vector (BitVec w.bits) n
  | n, _, .splat e => Vector.replicate n (e.eval env)
  | _, _, .compress m v => pack (m.eval env) (v.eval env)
  | n, w, .var i => env.get (.vec n w, i)
  | _, _, .bin op a b => Vector.zipWith op.eval (a.eval env) (b.eval env)
  | _, _, .sel op a b t e =>
    let a := a.eval env; let b := b.eval env; let t := t.eval env; let e := e.eval env
    Vector.ofFn fun i => if op.eval a[i] b[i] then t[i] else e[i]
  | _, _, .shuffle (m := m) mask a b =>
    let c := (a.eval env ++ b.eval env).toArray
    Vector.ofFn fun i => c.getD (maskAt mask m i) 0

structure St where
  vars : Env := []
  bufs : Bufs := #[]
  /-- No access out of range, no loop counter wrapped, no buffer of `2^63` bytes or more. -/
  ok : Bool := true
  /-- Total address space asked for: 32 bytes of overhead for each buffer. -/
  used : Nat := 0

/-- What one allocation of `n` bytes takes from the room, with overhead and alignment. -/
def allocCost (n : Nat) : Nat := n + 32

namespace St

def setVar (s : St) (v : Var) (b : v.1.Val) : St := { s with vars := s.vars.set v b }

def need (s : St) (p : Bool) : St := { s with ok := s.ok && p }

/-- A fresh zeroed buffer `b` of `n` bytes. -/
def push (s : St) (b n : Nat) : St :=
  { s with bufs := s.bufs.put b (zeros n), ok := s.ok && decide (n < 2 ^ 63),
           used := s.used + allocCost n }

/-- The caller's buffer of `n` bytes as buffer `b`, cleared. It takes nothing from the room. -/
def lend (s : St) (b n : Nat) : St :=
  { s with bufs := s.bufs.put b (zeros n), ok := s.ok && decide (n < 2 ^ 63) }

end St

/-- Number of rounds of `for x = lo; x < hi; x += step`; none for step 0. -/
def trip (lo hi step : Nat) : Nat :=
  if step = 0 then 0 else (hi - lo + step - 1) / step

def loop (f : Nat → St → St) (step : Nat) : Nat → Nat → St → St
  | 0, _, s => s
  | n + 1, i, s => loop f step n (i + step) (f i s)

/-- At most `n` rounds of `f` while `c` holds. -/
def whileLoop (c : St → Bool) (f : St → St) : Nat → St → St
  | 0, s => s.need !c s
  | n + 1, s => if c s then whileLoop c f n (f s) else s

/-- Shapes that memory operations accept: whole bytes, a power of two in total. -/
def laneOk (n : Nat) (w : IntWidth) : Bool :=
  w != .i1 && n != 0 && nextPow2 (n * w.byteSize) == n * w.byteSize

def Src.get (inp : Nat → ByteArray) (s : St) : Src → ByteArray
  | .inp j => inp j
  | .priv b => s.bufs.get b

def Stmt.exec (inp : Nat → ByteArray) : Stmt → St → St
  | .skip, s => s
  | .seq a b, s => b.exec inp (a.exec inp s)
  | .set w x e, s => s.setVar (.int w, x) (e.eval s.vars)
  | .load w x src off, s =>
    let o := (off.eval s.vars).toNat
    let b := src.get inp s
    (s.need (decide (o + w.byteSize ≤ b.size))).setVar (.int w, x)
      (BitVec.ofNat w.bits (readLE b o w.byteSize))
  | .store w b off e, s =>
    let o := (off.eval s.vars).toNat
    let v := (e.eval s.vars).toNat
    if o + w.byteSize ≤ (s.bufs.get b).size then
      { s with bufs := s.bufs.modify b fun a => writeLE a o w.byteSize v }
    else s.need false
  | .ite c a b, s => if truth (c.eval s.vars) then a.exec inp s else b.exec inp s
  | .for_ x lo hi step body, s =>
    let l := (lo.eval s.vars).toNat
    let h := (hi.eval s.vars).toNat
    let d := (step.eval s.vars).toNat
    let s' := loop (fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d
      (trip l h d) l (s.need (decide (d ≠ 0 ∧ h + d ≤ 2 ^ 64)))
    s'.setVar (.i64, x) (s.vars.get (.i64, x))
  | .alloc b size body, s =>
    let s' := body.exec inp (s.push b (size.eval s.vars).toNat)
    { s' with bufs := s'.bufs.put b (s.bufs.get b) }
  | .while_ fuel c body, s =>
    whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) (fuel.eval s.vars).toNat s
  | .vset n w x e, s => s.setVar (.vec n w, x) (e.eval s.vars)
  | .vload n w x src off, s =>
    let o := (off.eval s.vars).toNat
    let b := src.get inp s
    (s.need (decide (o + n * w.byteSize ≤ b.size) && laneOk n w)).setVar (.vec n w, x)
      (Vector.ofFn fun i => BitVec.ofNat w.bits (readLE b (o + i * w.byteSize) w.byteSize))
  | .vstore n w b off e, s =>
    let o := (off.eval s.vars).toNat
    let v := (e.eval s.vars).toList.map BitVec.toNat
    if (decide (o + n * w.byteSize ≤ (s.bufs.get b).size) && laneOk n w) = true then
      { s with bufs := s.bufs.modify b fun a => writeWords a o w.byteSize v }
    else s.need false
  | .lane _ w x e i, s => s.setVar (.int w, x) ((e.eval s.vars).toArray.getD i 0)

/-! ## Programs -/

/-- Variables set by the arguments from position `j` on, and whether the shapes agree. -/
def initVars : Nat → List PTy → List Arg → Env → Env × Bool
  | _, [], [], e => (e, true)
  | j, .word w :: ps, .word w' v :: xs, e =>
    if h : w' = w then initVars (j + 1) ps xs (e.set (.int w, j) (h ▸ v)) else (e, false)
  | j, .bytes :: ps, .bytes b :: xs, e =>
    initVars (j + 1) ps xs (e.set (.i64, j) (BitVec.ofNat 64 b.size))
  | _, _, _, e => (e, false)

def inputBuf (xs : List Arg) (j : Nat) : ByteArray :=
  match xs[j]? with
  | some (.bytes b) => b
  | _ => ByteArray.empty

namespace K

def start (k : K) (xs : List Arg) : St :=
  let i := initVars 0 k.params xs []
  let s : St := { vars := i.1, ok := i.2 }
  match k.out with
  | .word _ _ => s
  | .buf size => s.push 0 (size.eval s.vars).toNat
  | .into size => s.lend 0 (size.eval s.vars).toNat

def run (k : K) (xs : List Arg) : St := k.body.exec (inputBuf xs) (k.start xs)

/-- The total meaning. -/
def denote (k : K) (xs : List Arg) : Res :=
  match k.out with
  | .word w e => .word w (e.eval (k.run xs).vars)
  | .buf _ | .into _ => .buf ((k.run xs).bufs.get 0)

/-- The run keeps to its buffers and the arguments have the declared shape. -/
def inBounds (k : K) (xs : List Arg) : Bool := (k.run xs).ok

/-- Address space asked for by the whole run. -/
def used (k : K) (xs : List Arg) : Nat := (k.run xs).used

end K

/-! ## The static checker -/

/-- Numbers of lanes that are accepted. LLVM refuses vectors of 2^32 lanes, and it holds the index in a
shuffle mask, which can be up to twice the number of lanes, in a signed 32-bit integer. -/
def laneCount (n : Nat) : Bool := n != 0 && decide (n < 2 ^ 30)

/-- Lane count and lane width of the compressions that the LLVM lowering knows. -/
def compressShapes : List (Nat × IntWidth) := [(16, .i32), (4, .i32), (2, .i64)]

/-- No vector without lanes, shuffle masks in range, and compressions of a known shape. -/
def VExp.check : {n : Nat} → {w : IntWidth} → VExp n w → Bool
  | n, _, .splat _ | n, _, .var _ => laneCount n
  | _, _, .bin _ a b => a.check && b.check
  | n, w, .compress m v => decide ((n, w) ∈ compressShapes) && m.check && v.check
  | _, _, .sel _ a b t e => a.check && b.check && t.check && e.check
  | n, _, .shuffle (m := m) mask a b =>
    laneCount n && mask.length == n && mask.all (· < 2 * m) && a.check && b.check

def Stmt.check : Stmt → Bool
  | .load w _ _ _ | .store w _ _ _ => w != .i1
  | .vset _ _ _ e => e.check
  | .vload n w _ _ _ => laneCount n && laneOk n w
  | .vstore n w _ _ e => laneOk n w && e.check
  | .lane n _ _ e i => e.check && decide (i < n)
  | .seq a b | .ite _ a b => a.check && b.check
  | .for_ _ _ _ _ body | .alloc _ _ body | .while_ _ _ body => body.check
  | _ => true

example : (Stmt.vload (2 ^ 32) .i8 0 (.inp 0) (.lit 0)).check = false := by decide

/-- Does the statement allocate? -/
def Stmt.allocs : Stmt → Bool
  | .seq a b | .ite _ a b => a.allocs || b.allocs
  | .for_ _ _ _ _ body | .while_ _ _ body => body.allocs
  | .alloc _ _ _ => true
  | _ => false

def K.allocs (k : K) : Bool :=
  k.body.allocs || match k.out with | .buf _ => true | _ => false

/-- Names with a meaning of their own in the interpreter or for the allocator. -/
def reserved : List String :=
  ["llvm.trap", "llvm.uadd.with.overflow.i64", "llvm.uadd.with.overflow.i256", "llvm.bswap.i64",
   "llvm.bswap.i256", "llvm.ctlz.i64", "llvm.ctlz.i256",
   "llvm.experimental.vector.compress.v16i32", "llvm.experimental.vector.compress.v4i32",
   "llvm.experimental.vector.compress.v2i64", "calloc", "free"]

/-- LLVM takes `@name` as the name of a function that a module may define: letters, digits, `_` and `.`,
no digit or `.` first (the assembler has sections like `.text` and local labels like `.Lx`), and not in
the space `llvm.` of intrinsics. A name of the C library passes; that no other symbol of the program has
the name is up to the caller that places the module. -/
def plainName (s : String) : Bool :=
  let cs := s.toList
  cs.all (fun c => c.isAlphanum || c == '_' || c == '.') &&
    (cs.head?.any fun c => !c.isDigit && c != '.') && !"llvm.".toList.isPrefixOf cs

example : ["sum", "l_Demo_sum", "_a.b1", "llvm"].all plainName = true := by decide
example : ["", "1a", ".text", ".Lfoo", "a b", "a\"b", "a\nb", "é", "llvm.",
    "llvm.prefetch.p0"].any plainName = false := by decide

def PTy.check : PTy → Bool
  | .word w => w != .i1
  | .bytes => true

/-- Every input that is read is a `bytes` parameter; else the code would use a register that nothing
defines (`Demo.badSource`), also in a branch that never runs. -/
def Stmt.sources (ps : List PTy) : Stmt → Bool
  | .load _ _ (.inp j) _ | .vload _ _ _ (.inp j) _ => ps[j]? == some .bytes
  | .seq a b | .ite _ a b => a.sources ps && b.sources ps
  | .for_ _ _ _ _ body | .alloc _ _ body | .while_ _ _ body => body.sources ps
  | _ => true

def K.check (k : K) : Bool :=
  k.body.check && k.params.all PTy.check && !reserved.contains k.name &&
    (plainName k.name && k.body.sources k.params)

end LeanNative.Loop
