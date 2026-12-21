import LeanNative
import LeanNative.Transform.InlineCases
import LeanNative.Transform.FoldScalarInit
import LeanNative.Transform.ScalarJoinArgs
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Backend.VeIRValidator
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Optimize

/-!
# Wave 2B Executable Regression Suite (`LeanNative.Tests.Wave2BTests`)

Exercises at compile time via `#guard`:
1. Default passes including `InlineCases`, `CopyForward`, `FoldScalarInit`, `ScalarJoinArgs`,
   `UnboxScalarTuple`,
   `PerceusReuse` and `WordPeephole`,
   including adversarial regression pins for `.reuse` alias invalidation, self-shadowing bindings,
   `.isShared` borrow-cancellation exclusion, and type-checked `.obj`-only `.reuse` fusion.
2. `VeIRValidator` explicit `VeIRWord` (`.poison` vs `.bits`) leaf `LLVMFn` evaluation (positive algebraic XOR
   equivalence, overshift-poison detection, and poison-operand shift propagation).
3. `BuildExe.stripOverriddenCDefs` C definition body stripping (preventing intra-TU C inlining and
   macOS duplicate symbols) and fail-closed `--lto` validation.
4. Offline `Optimize` fail-closed `<1 ms` `FastCheck` filter, call-expanding Stage-1 `@[csimp]` pure-Lean
   renderer, Stage-2/3 `private theorem` certificate renderer, and fail-closed `parseBenchStdout`.
-/

namespace LeanNative.Tests.Wave2B

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator
open LeanNative.Driver
open LeanNative.Driver.BuildExe
open LeanNative.Driver.Optimize

-- 1. Pass 1 (`InlineCases`): inlines `leaf_inc`, folds `cases`-of-`ctor` tag 1,
--    and NEVER folds stale `cases` after in-place `.reuse` of an uncounted `copy` alias!
def leafIncDecl : Decl := {
  name := "leaf_inc"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 0#64)
      (.letOp 2 (.scalar .i64) (.add .i64) [0, 1]
        (.ret 2))
}

def callerBoxCasesDecl : Decl := {
  name := "caller_box_cases"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .call 1 (.scalar .i64) "leaf_inc" [0]
      (.alloc 2 1 [] [(1, .i64)]
        (.cases 2
          [ .ctorAlt 0 [] [(3, .i64)] (.ret 3)
          , .ctorAlt 1 [] [(4, .i64)] (.rcDec 2 1 (.ret 4)) ]
          none))
}

def sampleMod : Module := {
  moduleName := "Wave2BSample"
  decls := [leafIncDecl, callerBoxCasesDecl]
}

#guard
  let m1 := InlineCases.runModule sampleMod
  match m1.findDecl? "caller_box_cases" with
  | some d => d.body.isCallFree
  | none => false

-- Regression pin (Grok P0): `alloc y; copy x := y; reuse z x ...; cases y` must NOT fold `cases y` to `y`'s pre-reuse payload!
def aliasReuseCasesCode : Code :=
  .letLit 0 (.scalar .i64) (.word .i64 42#64)
    (.letLit 1 (.scalar .i64) (.word .i64 99#64)
      (.alloc 2 0 [] [(0, .i64)]
        (.letOp 3 .obj .copy [2]
          (.reuse 4 3 0 [] [(1, .i64)]
            (.cases 2 [ .ctorAlt 0 [] [(5, .i64)] (.ret 5) ] none)))))

#guard Code.exactEq (InlineCases.foldCasesCode [] aliasReuseCasesCode) aliasReuseCasesCode

-- 2. Pass 2 (`UnboxScalarTuple`): immediate `.i32` `box`->`unbox`, 64-bit `HeapObj` `alloc`->`projScalar 0`->`rcDec`,
--    and byte-offset `projScalar` on mixed tuples!
def boxUnboxI32Decl : Decl := {
  name := "box_unbox_roundtrip_i32"
  params := [{ id := 0, name := "x", ty := .scalar .i32 }]
  retTy := .scalar .i32
  body :=
    .letOp 1 .obj (.box .i32) [0]
      (.letOp 2 (.scalar .i32) (.unbox .i32) [1]
        (.ret 2))
}

#guard
  let d' := UnboxScalarTuple.runDecl boxUnboxI32Decl
  Code.exactEq d'.body (.letOp 2 (.scalar .i32) .copy [0] (.ret 2))

def boxUnboxI64Decl : Decl := {
  name := "box_unbox_roundtrip_i64"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .alloc 1 0 [] [(0, .i64)]
      (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [1]
        (.rcDec 1 1 (.ret 2)))
}

#guard
  let d' := UnboxScalarTuple.runDecl boxUnboxI64Decl
  Code.exactEq d'.body (.letOp 2 (.scalar .i64) .copy [0] (.ret 2))

def mixedTupleProjDecl : Decl := {
  name := "mixed_tuple_byte_offset"
  params := [
    { id := 0, name := "o", ty := .obj },
    { id := 1, name := "b", ty := .scalar .i8 },
    { id := 2, name := "w", ty := .scalar .i64 }
  ]
  retTy := .scalar .i64
  body :=
    .alloc 3 0 [0] [(1, .i8), (2, .i64)]
      (.letOp 4 (.scalar .i64) (.projScalar 9 .i64) [3]
        (.rcDec 3 1 (.ret 4)))
}

#guard
  let d' := UnboxScalarTuple.runDecl mixedTupleProjDecl
  Code.exactEq d'.body (.letOp 4 (.scalar .i64) .copy [2] (.rcDec 0 1 (.ret 4)))

-- 3. Pass 3 (`PerceusReuse`): cancels read-only RC borrow pair, blocks borrow cancel across `.isShared`,
--    fuses `rcDec 1 + alloc` on `.obj` slots, and refuses `.reuse` on scalar slots!
def borrowAcrossIsSharedCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i8) .isShared [0]
      (.rcDec 0 1
        (.ret 1)))

#guard Code.exactEq (PerceusReuse.perceusCode [0] borrowAcrossIsSharedCode) borrowAcrossIsSharedCode

def borrowAndReuseCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1
        (.rcDec 2 1
          (.alloc 3 0 [] [(1, .i64)]
            (.ret 3)))))

#guard
  let c' := PerceusReuse.perceusCode [0, 2] borrowAndReuseCode
  Code.exactEq c'
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.reuse 3 2 0 [] [(1, .i64)]
        (.ret 3)))

-- Scalar slot `2` (not in `objVars = [0]`) must NOT fuse into `.reuse`!
#guard
  let cScalar := PerceusReuse.perceusCode [0] borrowAndReuseCode
  Code.exactEq cScalar
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 2 1
        (.alloc 3 0 [] [(1, .i64)]
          (.ret 3))))

-- 4. Pass 4 (`WordPeephole`): folds `x * 8 -> x <<< 3`, and NEVER folds self-shadowed `v0 := bxor v0 v1; v2 := bxor v0 v1`!
def mul8PeepholeDecl : Decl := {
  name := "mul8_kernel"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 8#64)
      (.letOp 2 (.scalar .i64) (.mul .i64) [0, 1]
        (.ret 2))
}

#guard
  let dOpt := WordPeephole.runDecl mul8PeepholeDecl
  let fc := fastCheckDeclPair mul8PeepholeDecl dOpt
  fc.passed && fc.samplesTested > 0 && !Decl.exactEq mul8PeepholeDecl dOpt

def selfShadowXorDecl : Decl := {
  name := "self_shadow_xor"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }, { id := 1, name := "y", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letOp 0 (.scalar .i64) (.bxor .i64) [0, 1]
      (.letOp 2 (.scalar .i64) (.bxor .i64) [0, 1]
        (.ret 2))
}

#guard
  let dOpt := WordPeephole.runDecl selfShadowXorDecl
  let fc := fastCheckDeclPair selfShadowXorDecl dOpt
  fc.passed && fc.samplesTested > 0 && Code.exactEq dOpt.body selfShadowXorDecl.body

-- Opt-in ClosureUnbox: PAP arity includes both fixed arguments. Exercise the ordered set chain
-- and the escape, shadow, linkage, type, and saturation barriers.
private def papTarget : Decl := {
  name := "local", retTy := .obj, body := .ret 2
  params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i32 }, { id := 2, ty := .obj }] }

private def papCaller (idx : BitVec 64 := 1) (after : Code := .ret 11)
    (arity : BitVec 64 := 3) (f : VarId := 6) : Decl := {
  name := "caller", params := papTarget.params, retTy := .obj
  body := .letOp 3 .obj (.fnAddr "local") [] <|
    .letLit 4 (.scalar .i32) (.word .i32 arity) <|
    .letLit 5 (.scalar .i32) (.word .i32 2) <|
    .call 6 .obj "lean_native_rt_alloc_closure" [3,4,5] <|
    .letLit 7 (.scalar .i32) (.word .i32 0) <|
    .call 8 .unit "lean_native_rt_closure_set" [6,7,0] <|
    .letLit 9 (.scalar .i32) (.word .i32 idx) <|
    .call 10 .unit "lean_native_rt_closure_set" [6,9,1] <|
    .call 11 .obj "lean_native_rt_apply_1" [f,2] after }

private def papMod (d : Decl) (target : Decl := papTarget) : Module :=
  { moduleName := "pap", decls := [d, target] }

private def refused (m : Module) : Bool :=
  (ClosureUnbox.runModule m).decls == m.decls

#guard (ClosureUnbox.runModule (papMod (papCaller 1))).decls.head!.body.exactEq
  (.call 11 .obj "local" [0,1,2] (.ret 11))
#guard refused (papMod (papCaller 0))
#guard refused (papMod (papCaller 1 (.ret 6)))
#guard refused (papMod (papCaller 1 (.letOp 12 (.scalar .i8) .isShared [6] (.ret 11))))
#guard refused (papMod (papCaller 1 (.ret 11) 2))
#guard refused (papMod (papCaller 1 (.ret 11) 3 2))
#guard refused (papMod (papCaller 1) { papTarget with recursive := true })
#guard refused { papMod (papCaller 1) with externSigs := [("local", [], .obj)] }
#guard refused { papMod (papCaller 1) with decls := [papCaller 1] }
#guard refused (papMod { papCaller 1 with params := [{ id := 0, ty := .obj }] ++ papTarget.params.tail })

namespace ScalarInit

-- A nonzero constructor tag and mixed widths exercise byte offsets independently
-- of the benchmark. The dead offset and unit bindings must survive the fold.
private def zeros (k : Code) (v : BitVec 64 := 0) : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 v) <| .letLit 3 (.scalar .i8) (.word .i8 0) k

private def fixture (k : Code) (v : BitVec 64 := 0) : Module :=
  { moduleName := "MixedRecord", decls := [{
      name := "readRecord", retTy := .scalar .i64
      params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i8 }]
      body := zeros (.alloc 4 7 [] [(2,.i64), (3,.i8)] k) v }] }

private def first (k : Code) (src : VarId := 0) : Code :=
  .letLit 5 (.scalar .i32) (.word .i32 0) <|
    .call 6 .unit "lean_native_rt_ctor_set_uint64" [4,5,src] k

private def second (k : Code) (off : BitVec 64 := 8)
    (fn : String := "lean_native_rt_ctor_set_uint8") (r : VarId := 8) (src : VarId := 1) : Code :=
  .letLit 7 (.scalar .i32) (.word .i32 off) <| .call r .unit fn [4,7,src] k

private def reads (k : Code) : Code :=
  .letOp 9 (.scalar .i8) (.projScalar 8 .i8) [4] <|
    .letOp 10 (.scalar .i64) (.projScalar 0 .i64) [4] k

private def consume := reads (.rcDec 4 1 (.ret 10))

private def bindings (k : Code) : Code :=
  .letLit 5 (.scalar .i32) (.word .i32 0) <| .letLit 6 .unit .unit <|
    .letLit 7 (.scalar .i32) (.word .i32 8) <| .letLit 8 .unit .unit k

#guard
  let m := fixture (first (second consume))
  (FoldScalarInit.runModule m).decls.head!.body.exactEq
    (zeros (.alloc 4 7 [] [(0,.i64), (1,.i8)] (bindings consume))) &&
  (optimizeModuleCore m).decls.head!.body.exactEq (zeros (bindings (.ret 0)))

-- A single narrow slot supplied by a local scalar rather than a parameter.
#guard
  let body := fun (k : Code) =>
    Code.letLit 2 (.scalar .i16) (.word .i16 0) <| .letLit 3 (.scalar .i16) (.word .i16 42) k
  let k := Code.letOp 7 (.scalar .i16) (.projScalar 0 .i16) [4] (.rcDec 4 1 (.ret 7))
  let m : Module := { moduleName := "Narrow", decls := [{
    name := "small", params := [], retTy := .scalar .i16
    body := body (.alloc 4 1 [] [(2,.i16)] <| .letLit 5 (.scalar .i32) (.word .i32 0) <|
      .call 6 .unit "lean_native_rt_ctor_set_uint16" [4,5,3] k) }] }
  (FoldScalarInit.runModule m).decls.head!.body.exactEq
    (body (.alloc 4 1 [] [(3,.i16)] <| .letLit 5 (.scalar .i32) (.word .i32 0) <|
      .letLit 6 .unit .unit k))

private def unchanged (k : Code) (v : BitVec 64 := 0) : Bool :=
  let m := fixture k v
  (FoldScalarInit.runModule m).decls == m.decls

-- A malformed second write must not permit even a partial fold of the first.
#guard unchanged (first consume)
#guard unchanged (first (second consume 7))
#guard unchanged (first (second consume 0x100000008)) -- high bits outside i32
#guard unchanged (first (second consume 8 "lean_native_rt_ctor_set_usize"))
#guard unchanged (first (second consume 8 "lean_native_rt_ctor_set_uint16"))
#guard unchanged (second (first consume))
#guard unchanged (first (second consume)) 1
#guard unchanged (first (second consume) (src := 1))  -- wrong source type
#guard unchanged (first (second consume) (src := 12)) -- unbound source
#guard unchanged (first (second consume (src := 0)))  -- wrong source type
#guard unchanged (first (second consume (src := 12))) -- unbound source
#guard unchanged (first (second consume (r := 0))) -- shadows a source
#guard unchanged (first (second (.letOp 11 .obj .copy [4] consume)))
#guard unchanged (first (second (.call 11 .unit "escape" [4] consume)))
#guard unchanged (first (second (reads (.rcDec 4 1 (.call 11 .unit "use" [8] (.ret 10))))))
#guard unchanged (first (second (reads (.rcDec 4 1 (.call 11 .unit "use" [4] (.ret 10))))))
#guard unchanged (first (second (reads (.rcDec 4 2 (.ret 10)))))
#guard unchanged (first (second (reads (.ret 10))))

#guard unchanged (first (.rcInc 4 1 (second consume)))
#guard
  let m := fixture (first (second consume))
  let localSetter : Decl := {
    name := "lean_native_rt_ctor_set_uint8", params := [],
    retTy := .unit, body := .unreachable }
  let shadow := { m with decls := m.decls ++ [localSetter] }
  (FoldScalarInit.runModule shadow).decls == shadow.decls

end ScalarInit

namespace ScalarJoin

private def reads (k : Code) : Code :=
  .letOp 11 (.scalar .i32) (.projScalar 8 .i32) [10] <|
    .letOp 12 (.scalar .i64) (.projScalar 0 .i64) [10] k

private def finish : Code := .call 13 (.scalar .i64) "combine" [11,12] (.ret 13)
private def consume := reads (.rcDec 10 1 finish)

private def branches (left right : Code) : Code :=
  .letLit 3 (.scalar .i64) (.word .i64 1) <|
    .cases 0 [
      .litAlt (.word .i8 0) (.letOp 4 (.scalar .i64) (.add .i64) [1,3] left),
      .litAlt (.word .i8 1) (.letLit 5 (.scalar .i32) (.word .i32 2) right)] none

private def leftAlloc : Code := .alloc 6 0 [] [(4,.i64),(2,.i32)] (.jmp 9 [6])
private def rightAlloc : Code := .alloc 7 0 [] [(1,.i64),(5,.i32)] (.jmp 9 [7])
private def entry := branches leftAlloc rightAlloc

private def fixture (k : Code) (body : Code := consume) (borrow : Bool := false) : Module :=
  { moduleName := "Join", decls := [{
      name := "choose", retTy := .scalar .i64
      params := [{ id := 0, ty := .scalar .i8 }, { id := 1, ty := .scalar .i64 },
                 { id := 2, ty := .scalar .i32 }]
      body := .jp 9 [{ id := 10, ty := .obj, borrow := borrow }] body k }] }

-- The intermediate join rebuilds one object. Unboxing must then forward both
-- projections in byte-offset order, leaving neither a constructor nor a drop.
private def scalarized (m : Module) (k : Code) : Bool :=
  let x := m.decls.head!.maxVar + 1 + 2 * 10
  let y := x + 1
  let joinWith := fun (body : Code) => Code.jp 9
    [{ id := x, ty := .scalar .i64 }, { id := y, ty := .scalar .i32 }] body k
  (ScalarJoinArgs.factorModule m).decls.head!.body.exactEq
    (joinWith (.alloc 10 0 [] [(x,.i64),(y,.i32)] consume)) &&
  (ScalarJoinArgs.runModule m).decls.head!.body.exactEq
    (joinWith (.letOp 11 (.scalar .i32) .copy [y] <| .letOp 12 (.scalar .i64) .copy [x] finish))

#guard scalarized (fixture entry) (branches (.jmp 9 [4,2]) (.jmp 9 [1,5]))

-- Like Flag, the last field is written first. The offset and setter results
-- disappear, but the arm-local literal bindings preceding the allocation stay.
private def zeros (k : Code) : Code :=
  .letLit 14 (.scalar .i64) (.word .i64 0) <| .letLit 15 (.scalar .i32) (.word .i32 0) k

private def setters (reordered : Bool) (off : BitVec 64 := 8) (src : VarId := 5)
    (lowOff : BitVec 64 := 0) : Code :=
  let high := fun (k : Code) => Code.letLit 16 (.scalar .i32) (.word .i32 off) <|
    .call 17 .unit "lean_native_rt_ctor_set_uint32" [7,16,src] k
  let low := fun (k : Code) => Code.letLit 18 (.scalar .i32) (.word .i32 lowOff) <|
    .call 19 .unit "lean_native_rt_ctor_set_uint64" [7,18,1] k
  zeros <| .alloc 7 0 [] [(14,.i64),(15,.i32)] <|
    if reordered then low (high (.jmp 9 [7])) else high (low (.jmp 9 [7]))

-- Jump arguments follow the layout, not the order of writes.
#guard [false, true].all fun reordered =>
  scalarized (fixture (branches leftAlloc (setters reordered)))
    (branches (.jmp 9 [4,2]) (zeros (.jmp 9 [1,5])))

private def unchanged (m : Module) : Bool :=
  (ScalarJoinArgs.factorModule m).decls == m.decls && (ScalarJoinArgs.runModule m).decls == m.decls

private def rejectRight (right : Code) : Bool := unchanged (fixture (branches leftAlloc right))

-- One unsupported predecessor must veto the whole rewrite, including the good arm.
#guard
  let m := fixture (branches leftAlloc (.jmp 9 [8]))
  let d := m.decls.head!
  unchanged { m with decls := [{ d with params := d.params ++ [{ id := 8, ty := .obj }] }] }
#guard rejectRight (.alloc 7 1 [] [(1,.i64),(5,.i32)] (.jmp 9 [7]))
#guard rejectRight (.alloc 7 0 [] [(5,.i32),(1,.i64)] (.jmp 9 [7]))
#guard rejectRight (.alloc 7 0 [] [(5,.i64),(5,.i32)] (.jmp 9 [7])) -- wrong source type
#guard rejectRight (.alloc 7 0 [] [(4,.i64),(5,.i32)] (.jmp 9 [7])) -- other arm's local
#guard rejectRight (.alloc 7 0 [] [(1,.i64),(5,.i32)] (.jmp 9 [7,7]))
#guard rejectRight (.alloc 7 0 [] [(1,.i64),(5,.i32)] (.jmp 8 [7]))
#guard rejectRight (setters false 0 (lowOff := 8)) -- swapped field offsets
#guard rejectRight (setters true 0) -- both writes target offset zero
#guard rejectRight (setters false 4)
#guard rejectRight (setters false 8 1)
#guard rejectRight (.alloc 6 0 [] [(1,.i64),(5,.i32)] (.jmp 9 [6])) -- duplicate binder
#guard unchanged (fixture entry consume true)
#guard unchanged (fixture entry (reads (.rcDec 10 1 (.ret 4)))) -- not in the captured environment
#guard rejectRight (.alloc 7 0 [] [(1,.i64),(5,.i32)] <|
  .letOp 20 .obj .copy [7] (.jmp 9 [20]))
#guard rejectRight (zeros <| .alloc 7 0 [] [(14,.i64),(15,.i32)] <|
  .letLit 16 (.scalar .i32) (.word .i32 8) <|
  .call 17 .unit "lean_native_rt_ctor_set_uint32" [7,16,5] (.jmp 9 [7]))
#guard unchanged (fixture entry (.letOp 20 (.scalar .i32) (.projScalar 4 .i32) [10] consume))
#guard unchanged (fixture entry (reads finish))
#guard unchanged (fixture entry (reads (.rcDec 10 2 finish)))
#guard unchanged (fixture entry (.letOp 20 .obj .copy [10] <| reads <| .rcDec 10 1 <|
  .call 21 .unit "escape" [20] finish))
#guard unchanged (fixture entry (reads (.rcDec 10 1 (.call 20 .unit "escape" [10] finish))))

end ScalarJoin

-- The first unbox exposes aliases of the two boxes. Only the second round
-- can forward their payloads and delete all three allocations.
private def nestedPair : Decl := {
  name := "nestedPair", params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .alloc 2 0 [] [(0,.i64)] <| .alloc 3 0 [] [(1,.i64)] <|
    .alloc 4 0 [2,3] [] <| .letOp 5 .obj .copy [4] <| .letOp 6 .obj .copy [5] <|
    .letOp 7 .obj (.projObj 0) [6] <| .letOp 8 .obj (.projObj 1) [6] <|
    .letOp 9 (.scalar .i64) (.projScalar 0 .i64) [7] <|
    .letOp 10 (.scalar .i64) (.projScalar 0 .i64) [8] <|
    .rcDec 6 1 <| .letOp 11 (.scalar .i64) (.add .i64) [9,10] (.ret 11) }

#guard
  let first := UnboxScalarTuple.runDecl (CopyForward.runDecl nestedPair)
  let out := optimizeModuleCore { moduleName := "pair", decls := [nestedPair] }
  (match first.body with | .alloc 2 _ _ _ (.alloc 3 ..) => true | _ => false) &&
    out.decls.head!.body.exactEq
    (.letOp 9 (.scalar .i64) .copy [0] <| .letOp 10 (.scalar .i64) .copy [1] <|
      .letOp 11 (.scalar .i64) (.add .i64) [9,10] (.ret 11))

-- 5. Full pipeline + `stripOverriddenCDefs` + `--lto` validation:
#guard
  let (mOpt, receipts) := Transform.optimizeModule sampleMod
  receipts.map (·.passName) == (["inline-cases", "copy-forward", "fold-scalar-init",
    "scalar-join-args", "unbox-scalar-tuple", "copy-forward", "unbox-scalar-tuple", "perceus-reuse", "word-peephole",
    "nat-countdown-spec"].flatMap fun n => [n,n]) &&
  match mOpt.findDecl? "caller_box_cases" with
  | some d =>
    d.body.isCallFree &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

#guard
  let sampleC := "LEAN_EXPORT uint64_t l_keep(uint64_t a){\nreturn a;\n}\nLEAN_EXPORT uint64_t l_drop(uint64_t a){\nif (a){\nreturn a + 1;\n}\nreturn 0;\n}\n"
  let stripped := stripOverriddenCDefs sampleC ["l_drop"]
  (stripped.splitOn "LEAN_EXPORT uint64_t l_drop(uint64_t a);").length == 2 &&
  (stripped.splitOn "return a + 1;").length == 1 &&
  (stripped.splitOn "return a;").length == 2

#guard (planBackendDispatch .hybrid "M" [] "bogus_lto").isOk == false

-- 6. `VeIRValidator` explicit `VeIRWord` (`.poison` vs `.bits`) leaf `LLVMFn` checks:
def veirSafeFn : LLVMFn := {
  name := "safe_shl"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .and_ "m" .i64 (.reg "b") (.constInt .i64 63#64),
      .shl "r" .none .i64 (.reg "a") (.reg "m")
    ]
    term := .ret (some (.int .i64, .reg "r"))
  }]
}

def veirOvershiftFn : LLVMFn := {
  name := "overshift_shl"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [.shl "r" .none .i64 (.reg "a") (.reg "b")]
    term := .ret (some (.int .i64, .reg "r"))
  }]
}

#guard evalVeIRLeafFn veirSafeFn [5#64, 64#64] == .ok (.bits .i64 5#64)
#guard evalVeIRLeafFn veirOvershiftFn [5#64, 64#64] == .ok .poison
#guard stepVeIRInstr [("a", .poison), ("b", .bits .i64 1#64)] (.shl "r" .none .i64 (.reg "a") (.reg "b")) ==
  some [("r", .poison), ("a", .poison), ("b", .bits .i64 1#64)]

-- 7. Offline `Optimize` call-expanding Stage-1/2 renderers & fail-closed `parseBenchStdout`:
def callerWithCallDecl : Decl := {
  name := "l_caller_with_call"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .call 1 (.scalar .i64) "mul8_kernel" [0] (.letOp 2 (.scalar .i64) (.not .i64) [1] (.ret 2))
}

#guard
  (renderPureLeanBody? callerWithCallDecl.body [mul8PeepholeDecl]).isSome &&
  (renderBitVecCertBody? callerWithCallDecl.body [mul8PeepholeDecl]).isSome &&
  medianNat [50, 10, 30, 20, 40] == 30 &&
  parseBenchStdout "1000000 0 98765\n" == (1000000, 0, 98765) &&
  (parseBenchStdout "unparseable\n").2.1 == 1 &&
  (parseBenchStdout "").2.1 == 1

end LeanNative.Tests.Wave2B
