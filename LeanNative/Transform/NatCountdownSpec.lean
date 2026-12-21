import LeanNative.IR.LNIR0

namespace LeanNative.Transform.NatCountdownSpec
open LeanNative.IR LeanNative.IR.LNIR0

/- Canonical ingest numbering for an owned Nat and one UInt64 accumulator.
   Slots 0..5 are private to the protocol; 6 exposes the predecessor. -/
def params (n a : String) : List Param :=
  [{ id := 0, name := n, ty := .obj }, { id := 1, name := a, ty := .scalar .i64 }]

def words : List Param :=
  [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]

def branch (s : ScalarTy) (x : VarId) (yes no : Code) : Code :=
  .cases x [.litAlt (.word s 1) yes, .litAlt (.word s 0) no] none

def source (k : Code) : Code :=
  .letLit 2 .obj (.imm 0) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0,2] <|
  branch .i8 3 (.rcDec 0 1 (.ret 1)) <|
  .letLit 4 .obj (.imm 1) <| .call 5 .obj "lean_native_rt_nat_sub" [0,4] <|
  .rcDec 0 1 <| .call 6 (.scalar .i64) "lean_native_rt_uint64_of_nat" [5] k

def scalarVar (x : VarId) := x == 1 || 6 ≤ x

def scalarOp : PrimOp → Bool
  | .box .. | .unbox .. | .projObj .. | .projScalar .. | .ctorTag | .isShared | .fnAddr .. => false
  | _ => true

def jump? (fn : String) : Code → Option Code
  | .letLit x (.scalar s) (.word t w) k =>
    if 6 < x && s == t then (jump? fn k).map (.letLit x (.scalar s) (.word t w)) else none
  | .letOp x (.scalar s) op xs k =>
    if 6 < x && scalarOp op && xs.all scalarVar then
      (jump? fn k).map (.letOp x (.scalar s) op xs) else none
  | .call x (.scalar .i64) f [5,y] (.ret z) =>
    if f == fn && x == z && scalarVar y then some (.jmp 0 [6,y]) else none
  | _ => none

def loop (k : Code) : Code :=
  .cases 0 [.litAlt (.word .i64 0) (.ret 1)] (some <|
    .letLit 4 (.scalar .i64) (.word .i64 1) <| .letOp 6 (.scalar .i64) (.sub .i64) [0,4] k)

def guarded (orig k : Code) : Code :=
  .call 2 (.scalar .i8) "lean_native_rt_is_scalar" [0] <| branch .i8 2
    (.call 3 (.scalar .i64) "lean_native_rt_unbox" [0] <|
      .jp 0 words (loop k) (.jmp 0 [3,1])) orig

def extract : Code → Option Code
  | .letLit 2 .obj (.imm 0) (.call 3 (.scalar .i8) f [0,2] (.cases 3
      [.litAlt (.word .i8 b) (.rcDec 0 1 (.ret 1)),
       .litAlt (.word .i8 c) (.letLit 4 .obj (.imm 1) (.call 5 .obj g [0,4]
         (.rcDec 0 1 (.call 6 (.scalar .i64) u [5] k))))] none)) =>
    if f == "lean_native_rt_nat_dec_eq" && b == 1 && c == 0 && g == "lean_native_rt_nat_sub" &&
      u == "lean_native_rt_uint64_of_nat" then some k else none
  | _ => none

def candidate (d : Decl) : Option Code :=
  match d.params, d.retTy, d.recursive, extract d.body with
  | [⟨0, _, .obj, false⟩, ⟨1, _, .scalar .i64, false⟩], .scalar .i64, true, some k =>
    jump? d.name k
  | _, _, _, _ => none

def clear (m : Module) : Prop :=
  ∀ s ∈ ["lean_native_rt_nat_dec_eq", "lean_native_rt_nat_sub", "lean_native_rt_uint64_of_nat",
    "lean_native_rt_is_scalar", "lean_native_rt_unbox"], m.decls.find? (·.name == s) = none

instance (m : Module) : Decidable (clear m) := by
  unfold clear
  exact List.decidableBAll _ _

/-- This checks module syntax only. Refinement also requires `admitted`: the entry
environment must bind accumulator slot 1 for the initial jump. `NatShimSpec` is
an IR-level oracle contract for 64-bit tags, not a proof of C shim conformance. -/
def enabled (m : Module) : Bool := m.decls.any (fun d => (candidate d).isSome) && decide (clear m)

def runDecl (d : Decl) : Decl :=
  { d with body := match candidate d with
    | some j => guarded d.body j
    | none => d.body }

def mapped (m : Module) : Module := { m with decls := m.decls.map runDecl }

def runModule (m : Module) : Module := if enabled m then mapped m else m
end LeanNative.Transform.NatCountdownSpec
