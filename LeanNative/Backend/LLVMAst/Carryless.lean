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

end LeanNative.Backend.LLVMAst
