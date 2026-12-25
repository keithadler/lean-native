import LeanNative.Roadmap.Replace.Kernel
open LeanNative.Replace
def revSub (x y : UInt64) := y - x
def forward (x y : UInt64) := x - y
theorem orderProof : revSub = K.denote (.mk [.u64,.u64] (.lit (nat_lit 0)) (.lit (nat_lit 0)) .acc (.bin .sub (.param (nat_lit 1)) (.param (nat_lit 0)))) := rfl
theorem conditionalProof (_ : True) : revSub = K.denote (.mk [.u64,.u64] (.lit (nat_lit 0)) (.lit (nat_lit 0)) .acc (.bin .sub (.param (nat_lit 1)) (.param (nat_lit 0)))) := rfl
def topWord : UInt64 := 18446744073709551615
theorem width : topWord = K.denote (.mk [] (.lit (nat_lit 0)) (.lit (nat_lit 18446744073709551615)) .acc .acc) := rfl
theorem deadWide : topWord = K.denote (.mk [] (.lit (nat_lit 0)) (.lit (nat_lit 18446744073709551615)) (.lit (nat_lit 18446744073709551616)) .acc) := rfl
theorem indirect : topWord = K.denote (.mk [] (.lit (nat_lit 0)) (.lit (nat_lit 18446744073709551615)) (.lit (Nat.succ (nat_lit 2))) .acc) := rfl
opaque secretWord : UInt64 := 17
def erased : UInt64 := (fun _ : UInt64 => topWord) secretWord
theorem opaqueProof : erased = K.denote (.mk [] (.lit (nat_lit 0)) (.lit (nat_lit 18446744073709551615)) .acc .acc) := rfl
