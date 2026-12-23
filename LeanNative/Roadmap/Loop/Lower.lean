import LeanNative.Roadmap.Loop.Lang

/-!
# One lowering from `K` to `LLVMFn`

The code is a linear stream of `Item`s: an instruction, or the end of a block with the head of the
next one. Sequencing is therefore append. Variables become SSA registers; a loop header and a join
have one phi for each variable assigned below them. Registers are `%r<n>`, labels `b<n>`, and both
counters only grow, so every name is used once.

A loop is `header (phis, test) -> body -> header | exit`, with `add nuw` for the counter; LLVM
rotates and vectorises this form.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

def rn (i : Nat) : RegName := "r" ++ i.repr
def bn (i : Nat) : BlockLabel := "b" ++ i.repr

def reg (i : Nat) : Operand := .reg (rn i)

/-- The operand that holds each variable. -/
abbrev VMap := Var → Operand

def VMap.set (vm : VMap) (v : Var) (o : Operand) : VMap := fun u => if u = v then o else vm u

inductive Item where
  | ins (i : LLVMInstr)
  | blk (t : Terminator) (lbl : BlockLabel) (phis : List PhiNode)
  deriving Repr

/-! ## Expressions -/

structure ECode where
  is : List LLVMInstr
  op : Operand
  n : Nat

def cmpPred : CmpOp → ICmpPred
  | .eq => .eq | .ne => .ne | .ult => .ult | .ule => .ule | .slt => .slt | .sle => .sle

/-- `a op b` into registers from `n` on. Shift amounts are masked, a zero divisor is replaced. -/
def lowerBin (op : BinOp) (w : IntWidth) (a b : Operand) (n : Nat) : ECode :=
  let one (i : LLVMInstr) : ECode := ⟨[i], reg n, n + 1⟩
  let amt : LLVMInstr := .urem (rn n) w b (.constInt w (BitVec.ofNat w.bits w.bits))
  let isZero : LLVMInstr := .icmp (rn n) .eq (.int w) b (.constInt w 0)
  let divisor : LLVMInstr := .select (rn (n + 1)) (reg n) (.int w) (.constInt w 1) b
  match op with
  | .add => one (.add (rn n) .none w a b)
  | .sub => one (.sub (rn n) .none w a b)
  | .mul => one (.mul (rn n) .none w a b)
  | .and_ => one (.and_ (rn n) w a b)
  | .or_ => one (.or_ (rn n) w a b)
  | .xor => one (.xor (rn n) w a b)
  | .shl => ⟨[amt, .shl (rn (n + 1)) .none w a (reg n)], reg (n + 1), n + 2⟩
  | .lshr => ⟨[amt, .lshr (rn (n + 1)) false w a (reg n)], reg (n + 1), n + 2⟩
  | .ashr => ⟨[amt, .ashr (rn (n + 1)) false w a (reg n)], reg (n + 1), n + 2⟩
  | .udiv =>
    ⟨[isZero, divisor, .udiv (rn (n + 2)) false w a (reg (n + 1)),
      .select (rn (n + 3)) (reg n) (.int w) (.constInt w 0) (reg (n + 2))], reg (n + 3), n + 4⟩
  | .urem =>
    ⟨[isZero, divisor, .urem (rn (n + 2)) w a (reg (n + 1)),
      .select (rn (n + 3)) (reg n) (.int w) a (reg (n + 2))], reg (n + 3), n + 4⟩

def lowerConv (signed : Bool) (w w' : IntWidth) (a : Operand) (n : Nat) : ECode :=
  if w = w' then ⟨[], a, n⟩
  else if w'.bits ≤ w.bits then ⟨[.trunc (rn n) w a w'], reg n, n + 1⟩
  else if signed then ⟨[.sext (rn n) w a w'], reg n, n + 1⟩
  else ⟨[.zext (rn n) w a w'], reg n, n + 1⟩

def lowerE (vm : VMap) : {w : IntWidth} → Exp w → Nat → ECode
  | w, .lit v, n => ⟨[], .constInt w v, n⟩
  | w, .var i, n => ⟨[], vm (w, i), n⟩
  | w, .bin op a b, n =>
    let ca := lowerE vm a n
    let cb := lowerE vm b ca.n
    let c := lowerBin op w ca.op cb.op cb.n
    ⟨ca.is ++ (cb.is ++ c.is), c.op, c.n⟩
  | _, .cmp (w := w) op a b, n =>
    let ca := lowerE vm a n
    let cb := lowerE vm b ca.n
    ⟨ca.is ++ (cb.is ++ [.icmp (rn cb.n) (cmpPred op) (.int w) ca.op cb.op]), reg cb.n, cb.n + 1⟩
  | w, .sel c a b, n =>
    let cc := lowerE vm c n
    let ca := lowerE vm a cc.n
    let cb := lowerE vm b ca.n
    ⟨cc.is ++ (ca.is ++ (cb.is ++ [.select (rn cb.n) cc.op (.int w) ca.op cb.op])), reg cb.n,
      cb.n + 1⟩
  | _, .conv (w := w) signed w' a, n =>
    let ca := lowerE vm a n
    let c := lowerConv signed w w' ca.op ca.n
    ⟨ca.is ++ c.is, c.op, c.n⟩

/-! ## Statements -/

/-- Variables that a statement may change. -/
def Stmt.assigned : Stmt → List Var
  | .skip | .store .. => []
  | .seq a b | .ite _ a b => a.assigned ++ b.assigned
  | .set w x _ | .load w x _ _ => [(w, x)]
  | .for_ x _ _ _ body => body.assigned.filter (· ≠ (.i64, x))
  | .alloc _ _ body => body.assigned

/-- Registers `n, n+1, ...` for the variables `vs`. -/
def VMap.setRegs (vm : VMap) : Nat → List Var → VMap
  | _, [] => vm
  | n, v :: vs => (vm.setRegs (n + 1) vs).set v (reg n)

/-- One phi for each variable: `f` from block `l`, `g` from block `l'`. -/
def mkPhis (f g : VMap) (l l' : BlockLabel) : Nat → List Var → List PhiNode
  | _, [] => []
  | n, v :: vs => ⟨rn n, .int v.1, [(f v, l), (g v, l')]⟩ :: mkPhis f g l l' (n + 1) vs

structure SCode where
  items : List Item
  vm : VMap
  /-- next free register, next free label, current block -/
  n : Nat
  l : Nat
  cur : Nat

def ptrTy : LLVMType := .ptr 0

def gep (dst : Nat) (base off : Operand) : LLVMInstr :=
  .getelementptr (rn dst) false (.int .i8) base [(.i64, off)]

def callocI (dst : Nat) (size : Operand) : LLVMInstr :=
  .call (some (rn dst)) ptrTy "calloc" [(.int .i64, size), (.int .i64, .constInt .i64 1#64)]

def freeI (p : Operand) : LLVMInstr := .call none .void "free" [(ptrTy, p)]

/-- The pointer to a readable buffer. The pointer to input `j` is register `2 * j`. -/
def srcPtr (pm : Nat → Operand) : Src → Operand
  | .inp j => reg (2 * j)
  | .priv b => pm b

/-- `pm` holds the pointers to the private buffers in scope. -/
def lowerS : Stmt → (pm : Nat → Operand) → (vm : VMap) → (n l cur : Nat) → SCode
  | .skip, _, vm, n, l, cur => ⟨[], vm, n, l, cur⟩
  | .seq a b, pm, vm, n, l, cur =>
    let ca := lowerS a pm vm n l cur
    let cb := lowerS b pm ca.vm ca.n ca.l ca.cur
    ⟨ca.items ++ cb.items, cb.vm, cb.n, cb.l, cb.cur⟩
  | .set w x e, _, vm, n, l, cur =>
    let c := lowerE vm e n
    ⟨c.is.map .ins, vm.set (w, x) c.op, c.n, l, cur⟩
  | .load w x src off, pm, vm, n, l, cur =>
    let c := lowerE vm off n
    ⟨(c.is ++ [gep c.n (srcPtr pm src) c.op, .load (rn (c.n + 1)) false (.int w) (reg c.n) 1]).map
      .ins, vm.set (w, x) (reg (c.n + 1)), c.n + 2, l, cur⟩
  | .store w b off e, pm, vm, n, l, cur =>
    let c := lowerE vm off n
    let d := lowerE vm e c.n
    ⟨(c.is ++ (d.is ++ [gep d.n (pm b) c.op, .store false (.int w) d.op (reg d.n) 1])).map .ins,
      vm, d.n + 1, l, cur⟩
  | .ite c a b, pm, vm, n, l, _ =>
    let cc := lowerE vm c n
    let ca := lowerS a pm vm cc.n (l + 3) l
    let cb := lowerS b pm vm ca.n ca.l (l + 1)
    let vs := (a.assigned ++ b.assigned).eraseDups
    ⟨cc.is.map .ins ++ (.blk (.condBr cc.op (bn l) (bn (l + 1))) (bn l) [] ::
      (ca.items ++ (.blk (.br (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ [.blk (.br (bn (l + 2))) (bn (l + 2))
        (mkPhis ca.vm cb.vm (bn ca.cur) (bn cb.cur) cb.n vs)])))),
      vm.setRegs cb.n vs, cb.n + vs.length, cb.l, l + 2⟩
  | .for_ x lo hi step body, pm, vm, n, l, cur =>
    let cl := lowerE vm lo n
    let ch := lowerE vm hi cl.n
    let cd := lowerE vm step ch.n
    let vs := (body.assigned.filter (· ≠ (.i64, x))).eraseDups
    let iv := cd.n
    let t := iv + 1 + vs.length
    let vmH := vm.setRegs (iv + 1) vs
    let cb := lowerS body pm (vmH.set (.i64, x) (reg iv)) (t + 1) (l + 3) (l + 1)
    ⟨(cl.is ++ (ch.is ++ cd.is)).map .ins ++ (.blk (.br (bn l)) (bn l)
        (⟨rn iv, .int .i64, [(cl.op, bn cur), (reg cb.n, bn cb.cur)]⟩ ::
          mkPhis vm cb.vm (bn cur) (bn cb.cur) (iv + 1) vs) ::
      .ins (.icmp (rn t) .ult (.int .i64) (reg iv) ch.op) ::
      .blk (.condBr (reg t) (bn (l + 1)) (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ [.ins (.add (rn cb.n) .nuw .i64 (reg iv) cd.op),
        .blk (.br (bn l)) (bn (l + 2)) []])),
      vmH, cb.n + 1, cb.l, l + 2⟩
  | .alloc b size body, pm, vm, n, l, cur =>
    let c := lowerE vm size n
    let cb := lowerS body (fun c' => if c' = b then reg c.n else pm c') vm (c.n + 1) l cur
    ⟨(c.is ++ [callocI c.n c.op]).map .ins ++ (cb.items ++ [.ins (freeI (reg c.n))]),
      cb.vm, cb.n, cb.l, cb.cur⟩

/-! ## Functions -/

/-- Cut the stream into the rest of the current block and the later blocks. -/
def split : List Item → Terminator → List LLVMInstr × Terminator × List LLVMBlock
  | [], t => ([], t, [])
  | .ins i :: r, t => let s := split r t; (i :: s.1, s.2.1, s.2.2)
  | .blk t' l ph :: r, t => let s := split r t; ([], t', ⟨l, ph, s.1, s.2.1⟩ :: s.2.2)

/-- Parameter `j` has registers `2 * j` (word or pointer) and `2 * j + 1` (size in bytes). -/
def lowerParams : Nat → List PTy → List LLVMParam
  | _, [] => []
  | j, .word w :: ps => ⟨rn (2 * j), .int w, []⟩ :: lowerParams (j + 1) ps
  | j, .bytes :: ps => ⟨rn (2 * j), ptrTy, []⟩ :: ⟨rn (2 * j + 1), .int .i64, []⟩ ::
      lowerParams (j + 1) ps

def paramVars : Nat → List PTy → VMap → VMap
  | _, [], vm => vm
  | j, .word w :: ps, vm => paramVars (j + 1) ps (vm.set (w, j) (reg (2 * j)))
  | j, .bytes :: ps, vm => paramVars (j + 1) ps (vm.set (.i64, j) (reg (2 * j + 1)))

def Out.ty : Out → LLVMType
  | .word w _ => .int w
  | .buf _ => ptrTy

structure FCode where
  items : List Item
  op : Operand

def lowerItems (k : K) : FCode :=
  let vm := paramVars 0 k.params fun v => .constInt v.1 0
  let n := 2 * k.params.length
  match k.out with
  | .word _ e =>
    let c := lowerS k.body (fun _ => .constNull) vm n 1 0
    let r := lowerE c.vm e c.n
    ⟨c.items ++ r.is.map .ins, r.op⟩
  | .buf size =>
    let r := lowerE vm size n
    let c := lowerS k.body (fun b => if b = 0 then reg r.n else .constNull) vm (r.n + 1) 1 0
    ⟨(r.is ++ [callocI r.n r.op]).map .ins ++ c.items, reg r.n⟩

/-- The lowering, one function for all programs. -/
def lower (k : K) : LLVMFn :=
  let c := lowerItems k
  let s := split c.items (.ret (some (k.out.ty, c.op)))
  { name := k.name, retTy := k.out.ty, params := lowerParams 0 k.params
    blocks := ⟨bn 0, [], s.1, s.2.1⟩ :: s.2.2 }

/-- A module with one lowered program and the declarations of the allocator. -/
def lowerModule (k : K) : LLVMModule :=
  { externs := [⟨"calloc", ptrTy, [.int .i64, .int .i64], none, []⟩, ⟨"free", .void, [ptrTy], none, []⟩]
    fns := [lower k] }

end LeanNative.Loop
