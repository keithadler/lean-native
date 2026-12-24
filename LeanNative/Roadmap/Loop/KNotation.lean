import LeanNative.Roadmap.Loop.WrapDesc

/-! # Notation for writing kernels of `K`: `q i` a word variable, `c n` a constant, `v`/`vc` in 8 lanes -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
abbrev Q := Exp .i64
abbrev V := VExp 8 .i64
def q (i : Nat) : Q := .var i
def c (n : Nat) : Q := .lit (BitVec.ofNat 64 n)
def v (i : Nat) : V := .var i
def vc (n : Nat) : V := .splat (c n)
instance : Add Q := ⟨.bin .add⟩
instance : Sub Q := ⟨.bin .sub⟩
instance : Mul Q := ⟨.bin .mul⟩
instance : HAnd Q Q Q := ⟨.bin .and_⟩
instance : HXor Q Q Q := ⟨.bin .xor⟩
instance : HShiftRight Q Q Q := ⟨.bin .lshr⟩
instance : HShiftLeft Q Q Q := ⟨.bin .shl⟩
instance : Add V := ⟨.bin .add⟩
instance : Mul V := ⟨.bin .mul⟩
instance : HAnd V V V := ⟨.bin .and_⟩
instance : HXor V V V := ⟨.bin .xor⟩
instance : HShiftRight V V V := ⟨.bin .lshr⟩
def block (ss : List Stmt) : Stmt := ss.foldr Stmt.seq .skip
end LeanNative.Loop.E3
