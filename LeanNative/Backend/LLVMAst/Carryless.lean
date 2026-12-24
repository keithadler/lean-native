import LeanNative.Backend.LLVMAst.Syntax

namespace LeanNative.Backend.LLVMAst

def polyMul64 (x y : BitVec 64) : BitVec 128 :=
  Nat.fold 64 (fun j _ r => if y.getLsbD j then r ^^^ (x.zeroExtend 128 <<< j) else r) 0

def products (high : Bool) (a b : Vector (BitVec 64) 8) : Vector (BitVec 64) 8 :=
  Vector.ofFn fun i =>
    let j := i.val/2*2 + high.toNat
    have h : j < 8 := by unfold j; cases high <;> simp <;> omega
    ((polyMul64 a[j] b[j]) >>> (64*(i.val%2))).truncate 64

def pclName := "llvm.x86.pclmulqdq.512"
def pclTy := LLVMType.vec 8 (.int .i64)
def pclWord : LLVMVal → Option (BitVec TargetIR.IntWidth.i64.bits)
  | .bits .i64 a => some a
  | _ => none
def decodePcl (v : LLVMVal) : Option (Vector (BitVec 64) 8) := do
  let l ← v.toList?
  let xs ← l.mapM pclWord
  if h : xs.length = 8 then some (show Vector (BitVec TargetIR.IntWidth.i64.bits) 8 from ⟨xs.toArray,by simpa using h⟩) else none

def evalPcl : List LLVMVal → Option LLVMVal
  | [a,b,.bits .i8 imm] => do
    guard (imm == 0 || imm == 17)
    let r := products (imm == 17) (← decodePcl a) (← decodePcl b)
    return .ofList (r.toList.map fun x => .bits .i64 x)
  | _ => none

/-! ## Compression

`llvm.experimental.vector.compress` on sixteen words of 32 bits. The model accepts only a passthru
operand of zeros, so what the reference says about the lanes behind the kept ones is used for zero only. -/

/-- The words whose mask bit is set, in order. -/
def keptLanes (m : Vector (BitVec 1) 16) (v : Vector (BitVec 32) 16) : List (BitVec 32) :=
  (List.finRange 16).filterMap fun i => if m[i] == 1#1 then some v[i] else none

/-- The kept words from lane 0 on, then zeros. -/
def compress (m : Vector (BitVec 1) 16) (v : Vector (BitVec 32) 16) : Vector (BitVec 32) 16 :=
  let l := keptLanes m v
  Vector.ofFn fun i => l.getD i.val 0

def cmpName := "llvm.experimental.vector.compress.v16i32"
def cmpTy := LLVMType.vec 16 (.int .i32)
def cmpMaskTy := LLVMType.vec 16 (.int .i1)

def laneWord (w : TargetIR.IntWidth) : LLVMVal → Option (BitVec w.bits)
  | .bits w' a => if h : w' = w then some (h ▸ a) else none
  | _ => none

/-- Sixteen defined words of width `w`. -/
def decode16 (w : TargetIR.IntWidth) (v : LLVMVal) : Option (Vector (BitVec w.bits) 16) := do
  let l ← v.toList?
  let xs ← l.mapM (laneWord w)
  if h : xs.length = 16 then some ⟨xs.toArray, by simpa using h⟩ else none

def evalCmp : List LLVMVal → Option LLVMVal
  | [v, m, p] => do
    let z ← decode16 .i32 p
    guard (z.toList.all (· == 0))
    let r := compress (← decode16 .i1 m) (← decode16 .i32 v)
    return .ofList (r.toList.map fun x => .bits .i32 x)
  | _ => none

end LeanNative.Backend.LLVMAst
