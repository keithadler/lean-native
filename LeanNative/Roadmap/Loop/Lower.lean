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

/-- The one bits of a word of 64 bits, summed in fields of 2, 4 and 8 bits: the interpreter has no
`llvm.ctpop`. LLVM turns this into one instruction. -/
def lowerPop (a : Operand) (n : Nat) : ECode :=
  let c (v : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 v)
  ⟨[.lshr (rn n) false .i64 a (c 1), .and_ (rn (n + 1)) .i64 (reg n) (c 0x5555555555555555),
    .sub (rn (n + 2)) .none .i64 a (reg (n + 1)),
    .and_ (rn (n + 3)) .i64 (reg (n + 2)) (c 0x3333333333333333),
    .lshr (rn (n + 4)) false .i64 (reg (n + 2)) (c 2),
    .and_ (rn (n + 5)) .i64 (reg (n + 4)) (c 0x3333333333333333),
    .add (rn (n + 6)) .none .i64 (reg (n + 3)) (reg (n + 5)),
    .lshr (rn (n + 7)) false .i64 (reg (n + 6)) (c 4),
    .add (rn (n + 8)) .none .i64 (reg (n + 6)) (reg (n + 7)),
    .and_ (rn (n + 9)) .i64 (reg (n + 8)) (c 0x0f0f0f0f0f0f0f0f),
    .mul (rn (n + 10)) .none .i64 (reg (n + 9)) (c 0x0101010101010101),
    .lshr (rn (n + 11)) false .i64 (reg (n + 10)) (c 56)], reg (n + 11), n + 12⟩

def lowerExp (vm : VMap) : {w : IntWidth} → Exp w → Nat → ECode
  | w, .lit v, n => ⟨[], .constInt w v, n⟩
  | w, .var i, n => ⟨[], vm (.int w, i), n⟩
  | w, .bin op a b, n =>
    let ca := lowerExp vm a n
    let cb := lowerExp vm b ca.n
    let c := lowerBin op w ca.op cb.op cb.n
    ⟨ca.is ++ (cb.is ++ c.is), c.op, c.n⟩
  | _, .cmp (w := w) op a b, n =>
    let ca := lowerExp vm a n
    let cb := lowerExp vm b ca.n
    ⟨ca.is ++ (cb.is ++ [.icmp (rn cb.n) (cmpPred op) (.int w) ca.op cb.op]), reg cb.n, cb.n + 1⟩
  | w, .sel c a b, n =>
    let cc := lowerExp vm c n
    let ca := lowerExp vm a cc.n
    let cb := lowerExp vm b ca.n
    ⟨cc.is ++ (ca.is ++ (cb.is ++ [.select (rn cb.n) cc.op (.int w) ca.op cb.op])), reg cb.n,
      cb.n + 1⟩
  | _, .conv (w := w) signed w' a, n =>
    let ca := lowerExp vm a n
    let c := lowerConv signed w w' ca.op ca.n
    ⟨ca.is ++ c.is, c.op, c.n⟩
  | _, .popcount a, n =>
    let ca := lowerExp vm a n
    let c := lowerPop ca.op ca.n
    ⟨ca.is ++ c.is, c.op, c.n⟩

/-! ## Vectors -/

def Ty.ll : Ty → LLVMType
  | .int w => .int w
  | .vec n w => .vec n (.int w)

/-- A constant vector with the same word in every lane. -/
def constLanes (w : IntWidth) (v : BitVec w.bits) : Nat → Operand
  | 0 => .aggNil
  | n + 1 => .aggCons (.constInt w v) (constLanes w v n)

def Ty.zeroOp : Ty → Operand
  | .int w => .constInt w 0
  | .vec n w => constLanes w 0 n

def lane (w : IntWidth) (dst n : Nat) (v : Operand) (i : Nat) : LLVMInstr :=
  .extractelement (rn dst) n (.int w) v .i64 (.constInt .i64 (BitVec.ofNat 64 i))

/-- `sel` lane by lane, from lane `i` on, `k` lanes: the interpreter has no comparison of vectors.
LLVM puts the lanes together again. `r` holds the lanes done. -/
def lowerSel (op : CmpOp) (w' w : IntWidth) (nl : Nat) (a b t e : Operand) :
    (k i : Nat) → (r : Operand) → (n : Nat) → ECode
  | 0, _, r, n => ⟨[], r, n⟩
  | k + 1, i, r, n =>
    let c := lowerSel op w' w nl a b t e k (i + 1) (reg (n + 6)) (n + 7)
    ⟨[lane w' n nl a i, lane w' (n + 1) nl b i,
      .icmp (rn (n + 2)) (cmpPred op) (.int w') (reg n) (reg (n + 1)),
      lane w (n + 3) nl t i, lane w (n + 4) nl e i,
      .select (rn (n + 5)) (reg (n + 2)) (.int w) (reg (n + 3)) (reg (n + 4)),
      .insertelement (rn (n + 6)) nl (.int w) r (reg (n + 5)) .i64
        (.constInt .i64 (BitVec.ofNat 64 i))] ++ c.is, c.op, c.n⟩

def lowerVBin (op : VBin) (nl : Nat) (w : IntWidth) (a b : Operand) (n : Nat) : ECode :=
  let one (o : VBinOp) : ECode := ⟨[.vbin (rn n) o nl w a b], reg n, n + 1⟩
  let shift (o : VBinOp) : ECode :=
    ⟨[.vbin (rn n) .and_ nl w b (constLanes w (BitVec.ofNat w.bits (w.bits - 1)) nl),
      .vbin (rn (n + 1)) o nl w a (reg n)], reg (n + 1), n + 2⟩
  match op with
  | .add => one .add
  | .sub => one .sub
  | .mul => one .mul
  | .and_ => one .and_
  | .or_ => one .or_
  | .xor => one .xor
  | .shl => shift .shl
  | .lshr => shift .lshr
  | .ashr => shift .ashr
  | .umin => lowerSel .ult w w nl a b a b nl 0 (constLanes w 0 nl) n
  | .umax => lowerSel .ult w w nl a b b a nl 0 (constLanes w 0 nl) n
  | .smin => lowerSel .slt w w nl a b a b nl 0 (constLanes w 0 nl) n
  | .smax => lowerSel .slt w w nl a b b a nl 0 (constLanes w 0 nl) n

def compressName (n : Nat) (w : IntWidth) : GlobalSym :=
  s!"llvm.experimental.vector.compress.v{n}i{w.bits}"

/-- The declaration of the intrinsic, as LLVM has it: value, mask, and what fills the other lanes. -/
def compressDecl (n : Nat) (w : IntWidth) : LLVMExtern :=
  let ty : LLVMType := .vec n (.int w)
  ⟨compressName n w, ty, [ty, .vec n (.int .i1), ty], none, []⟩

def lowerV (vm : VMap) : {nl : Nat} → {w : IntWidth} → VExp nl w → Nat → ECode
  | nl, w, .compress m v, n =>
    let ca := lowerV vm m n
    let cb := lowerV vm v ca.n
    let ty : LLVMType := .vec nl (.int w)
    ⟨ca.is ++ (cb.is ++ [.call (some (rn cb.n)) ty (compressName nl w)
      [(ty, cb.op), (.vec nl (.int .i1), ca.op), (ty, constLanes w 0 nl)]]), reg cb.n, cb.n + 1⟩
  | nl, w, .splat e, n =>
    let c := lowerExp vm e n
    ⟨c.is ++ [.insertelement (rn c.n) 1 (.int w) (constLanes w 0 1) c.op .i64 (.constInt .i64 0),
      .shufflevector (rn (c.n + 1)) 1 1 (.int w) (reg c.n) (constLanes w 0 1)
        (List.replicate nl 0)], reg (c.n + 1), c.n + 2⟩
  | nl, w, .var i, n => ⟨[], vm (.vec nl w, i), n⟩
  | nl, w, .bin op a b, n =>
    let ca := lowerV vm a n
    let cb := lowerV vm b ca.n
    let c := lowerVBin op nl w ca.op cb.op cb.n
    ⟨ca.is ++ (cb.is ++ c.is), c.op, c.n⟩
  | nl, w, .sel (w' := w') op a b t e, n =>
    let ca := lowerV vm a n
    let cb := lowerV vm b ca.n
    let ct := lowerV vm t cb.n
    let ce := lowerV vm e ct.n
    let c := lowerSel op w' w nl ca.op cb.op ct.op ce.op nl 0 (constLanes w 0 nl) ce.n
    ⟨ca.is ++ (cb.is ++ (ct.is ++ (ce.is ++ c.is))), c.op, c.n⟩
  | nl, w, .shuffle (m := m) mask a b, n =>
    let ca := lowerV vm a n
    let cb := lowerV vm b ca.n
    if m = 0 then ⟨[], constLanes w 0 nl, n⟩
    else ⟨ca.is ++ (cb.is ++ [.shufflevector (rn cb.n) m m (.int w) ca.op cb.op
      ((List.range nl).map (maskAt mask m))]), reg cb.n, cb.n + 1⟩

/-! ## Statements -/

/-- Variables that a statement may change. -/
def Stmt.assigned : Stmt → List Var
  | .skip | .store .. | .vstore .. => []
  | .seq a b | .ite _ a b => a.assigned ++ b.assigned
  | .set w x _ | .load w x _ _ | .lane _ w x _ _ => [(.int w, x)]
  | .vset n w x _ | .vload n w x _ _ => [(.vec n w, x)]
  | .while_ _ _ body => body.assigned
  | .for_ x _ _ _ body => body.assigned.filter (· ≠ (.i64, x))
  | .alloc _ _ body => body.assigned

/-- Registers `n, n+1, ...` for the variables `vs`. -/
def VMap.setRegs (vm : VMap) : Nat → List Var → VMap
  | _, [] => vm
  | n, v :: vs => (vm.setRegs (n + 1) vs).set v (reg n)

/-- One phi for each variable: `f` from block `l`, `g` from block `l'`. -/
def mkPhis (f g : VMap) (l l' : BlockLabel) : Nat → List Var → List PhiNode
  | _, [] => []
  | n, v :: vs => ⟨rn n, v.1.ll, [(f v, l), (g v, l')]⟩ :: mkPhis f g l l' (n + 1) vs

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
    let c := lowerExp vm e n
    ⟨c.is.map .ins, vm.set (.int w, x) c.op, c.n, l, cur⟩
  | .load w x src off, pm, vm, n, l, cur =>
    let c := lowerExp vm off n
    ⟨(c.is ++ [gep c.n (srcPtr pm src) c.op, .load (rn (c.n + 1)) false (.int w) (reg c.n) 1]).map
      .ins, vm.set (.int w, x) (reg (c.n + 1)), c.n + 2, l, cur⟩
  | .store w b off e, pm, vm, n, l, cur =>
    let c := lowerExp vm off n
    let d := lowerExp vm e c.n
    ⟨(c.is ++ (d.is ++ [gep d.n (pm b) c.op, .store false (.int w) d.op (reg d.n) 1])).map .ins,
      vm, d.n + 1, l, cur⟩
  | .ite c a b, pm, vm, n, l, _ =>
    let cc := lowerExp vm c n
    let ca := lowerS a pm vm cc.n (l + 3) l
    let cb := lowerS b pm vm ca.n ca.l (l + 1)
    let vs := (a.assigned ++ b.assigned).eraseDups
    ⟨cc.is.map .ins ++ (.blk (.condBr cc.op (bn l) (bn (l + 1))) (bn l) [] ::
      (ca.items ++ (.blk (.br (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ [.blk (.br (bn (l + 2))) (bn (l + 2))
        (mkPhis ca.vm cb.vm (bn ca.cur) (bn cb.cur) cb.n vs)])))),
      vm.setRegs cb.n vs, cb.n + vs.length, cb.l, l + 2⟩
  | .for_ x lo hi step body, pm, vm, n, l, cur =>
    let cl := lowerExp vm lo n
    let ch := lowerExp vm hi cl.n
    let cd := lowerExp vm step ch.n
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
    let c := lowerExp vm size n
    let cb := lowerS body (fun c' => if c' = b then reg c.n else pm c') vm (c.n + 1) l cur
    ⟨(c.is ++ [callocI c.n c.op]).map .ins ++ (cb.items ++ [.ins (freeI (reg c.n))]),
      cb.vm, cb.n, cb.l, cb.cur⟩
  | .while_ _ c body, pm, vm, n, l, cur =>
    let vs := body.assigned.eraseDups
    let vmH := vm.setRegs n vs
    let cc := lowerExp vmH c (n + vs.length)
    let cb := lowerS body pm vmH cc.n (l + 3) (l + 1)
    ⟨.blk (.br (bn l)) (bn l) (mkPhis vm cb.vm (bn cur) (bn cb.cur) n vs) ::
      (cc.is.map .ins ++ (.blk (.condBr cc.op (bn (l + 1)) (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ [.blk (.br (bn l)) (bn (l + 2)) []]))),
      vmH, cb.n, cb.l, l + 2⟩
  | .vset nl w x e, _, vm, n, l, cur =>
    let c := lowerV vm e n
    ⟨c.is.map .ins, vm.set (.vec nl w, x) c.op, c.n, l, cur⟩
  | .vload nl w x src off, pm, vm, n, l, cur =>
    let c := lowerExp vm off n
    ⟨(c.is ++ [gep c.n (srcPtr pm src) c.op,
      .load (rn (c.n + 1)) false (.vec nl (.int w)) (reg c.n) 1]).map .ins,
      vm.set (.vec nl w, x) (reg (c.n + 1)), c.n + 2, l, cur⟩
  | .vstore nl w b off e, pm, vm, n, l, cur =>
    let c := lowerExp vm off n
    let d := lowerV vm e c.n
    ⟨(c.is ++ (d.is ++ [gep d.n (pm b) c.op,
      .store false (.vec nl (.int w)) d.op (reg d.n) 1])).map .ins, vm, d.n + 1, l, cur⟩
  | .lane nl w x e i, _, vm, n, l, cur =>
    let c := lowerV vm e n
    if i < nl then
      ⟨(c.is ++ [lane w c.n nl c.op i]).map .ins, vm.set (.int w, x) (reg c.n), c.n + 1, l, cur⟩
    else ⟨[], vm.set (.int w, x) (.constInt w 0), n, l, cur⟩

/-- Clear the `size` bytes at `p`, byte by byte (LLVM makes `memset` of it): blocks `b1` (test),
`b2` (round) and `b3` (after), registers from `n` on. -/
def clearItems (p size : Operand) (n : Nat) : List Item :=
  [.blk (.br (bn 1)) (bn 1) [⟨rn n, .int .i64, [(.constInt .i64 0, bn 0), (reg (n + 3), bn 2)]⟩],
    .ins (.icmp (rn (n + 1)) .ult (.int .i64) (reg n) size),
    .blk (.condBr (reg (n + 1)) (bn 2) (bn 3)) (bn 2) [],
    .ins (gep (n + 2) p (reg n)),
    .ins (.store false (.int .i8) (.constInt .i8 0) (reg (n + 2)) 1),
    .ins (.add (rn (n + 3)) .nuw .i64 (reg n) (.constInt .i64 1)),
    .blk (.br (bn 1)) (bn 3) []]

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
  | j, .word w :: ps, vm => paramVars (j + 1) ps (vm.set (.int w, j) (reg (2 * j)))
  | j, .bytes :: ps, vm => paramVars (j + 1) ps (vm.set (.i64, j) (reg (2 * j + 1)))

/-- The parameters for the caller's buffer, after `j` others: pointer and size in bytes. -/
def Out.params (j : Nat) : Out → List LLVMParam
  | .into _ => [⟨rn (2 * j), ptrTy, []⟩, ⟨rn (2 * j + 1), .int .i64, []⟩]
  | _ => []

def Out.isInto : Out → Bool
  | .into _ => true
  | _ => false

def Out.ty : Out → LLVMType
  | .word w _ => .int w
  | .buf _ | .into _ => ptrTy

structure FCode where
  items : List Item
  op : Operand

def lowerItems (k : K) : FCode :=
  let vm := paramVars 0 k.params fun v => v.1.zeroOp
  let n := 2 * k.params.length
  match k.out with
  | .word _ e =>
    let c := lowerS k.body (fun _ => .constNull) vm n 1 0
    let r := lowerExp c.vm e c.n
    ⟨c.items ++ r.is.map .ins, r.op⟩
  | .buf size =>
    let r := lowerExp vm size n
    let c := lowerS k.body (fun b => if b = 0 then reg r.n else .constNull) vm (r.n + 1) 1 0
    ⟨(r.is ++ [callocI r.n r.op]).map .ins ++ c.items, reg r.n⟩
  | .into _ =>
    let c := lowerS k.body (fun b => if b = 0 then reg n else .constNull) vm (n + 6) 4 3
    ⟨clearItems (reg n) (reg (n + 1)) (n + 2) ++ c.items, reg n⟩

/-- The lowering, one function for all programs. -/
def lower (k : K) : LLVMFn :=
  let c := lowerItems k
  let s := split c.items (.ret (some (k.out.ty, c.op)))
  { name := k.name, retTy := k.out.ty, params := lowerParams 0 k.params ++ k.out.params k.params.length
    blocks := ⟨bn 0, [], s.1, s.2.1⟩ :: s.2.2 }

/-- Is `g` called in `fn`? -/
def calls (fn : LLVMFn) (g : GlobalSym) : Bool :=
  fn.blocks.any fun b => b.body.any fun
    | .call _ _ callee _ _ _ _ => callee == g
    | _ => false

/-- A module with one lowered program and the declarations of the allocator and of the intrinsics that
the program calls. -/
def lowerModule (k : K) : LLVMModule :=
  { externs := [⟨"calloc", ptrTy, [.int .i64, .int .i64], none, []⟩, ⟨"free", .void, [ptrTy], none, []⟩] ++
      (compressShapes.filter fun s => calls (lower k) (compressName s.1 s.2)).map fun s => compressDecl s.1 s.2
    fns := [lower k] }

end LeanNative.Loop
