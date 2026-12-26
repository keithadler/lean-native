import LeanNative
import LeanNative.Proofs.SimdLoweringProofs
import LeanNative.Tests.F2SimdKernelTests

/-!
# Wave 2 Core SIMD Regression Suite (`LeanNative.Tests.Wave2CoreSimdTests`)

Executable `#guard`s for the S1 LLVM-vector lowering of
`LeanNative.Backend.SimdLower`:

1. Positive witnesses run through the LLVM evaluator (`v4i32` add wrap,
   `v16i8` masked `shl` by `9`, `v2i64` extract/insert, `v4i32` shuffle
   `[0,4,1,5]`, `v4i32` add-reduction `= 10`).
2. Concrete replays of the implementation mutants whose kernel refutations
   live in `LeanNative.Proofs.SimdLoweringProofs` (cross-lane carry add,
   unmasked shift, wrapped extract index, wrapped shuffle index, dropped
   reduction lane), plus the `≥ 2^32` shuffle-mask refusal.
3. A `vbin` module roundtrips through `PP.ppModule` / `parseModule` and
   evaluates to the same vector before and after.
-/

namespace LeanNative.Tests.Wave2CoreSimd

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdLower
open LeanNative.Semantics.Wave2Specs
open LeanNative.Proofs.SimdLowering

/-! ## 1. Positive witnesses (real LLVM-vector runs) -/

#guard lanewiseCand .add v4i32 [0xFFFFFFFF#64, 1#64, 2#64, 3#64] [1#64, 1#64, 1#64, 1#64] =
  some [0#64, 2#64, 3#64, 4#64]

#guard shiftCand .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64) =
  some (List.replicate 16 0x82#64)

#guard extractCand v2i64 [5#64, 6#64] 1 = some 6#64
#guard insertCand v2i64 [5#64, 6#64] 0 7#64 = some [7#64, 6#64]
#guard extractCand v2i64 [5#64, 6#64] 2 = none
#guard insertCand v2i64 [5#64, 6#64] 2 7#64 = none

#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 4, 1, 5] =
  some [1#64, 5#64, 2#64, 6#64]
#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 8] = none

#guard reduceCand .add v4i32 [1#64, 2#64, 3#64, 4#64] = some 10#64
#guard reduceCand .add v16i8 (List.replicate 16 0x80#64) = some 0#64
#guard reduceCand .mul v4i32 [1#64, 2#64, 3#64, 4#64] = some 24#64

-- Agreement with the frozen references on the same inputs.
#guard lanewiseCand .sub v8i32 (List.range 8 |>.map (BitVec.ofNat 64)) (List.replicate 8 3#64) =
  simdLanewiseRef .sub v8i32 (List.range 8 |>.map (BitVec.ofNat 64)) (List.replicate 8 3#64)
#guard shiftCand .ashr v4i32 [0x80000000#64, 1#64, 2#64, 3#64] [33#64, 1#64, 1#64, 1#64] =
  simdShiftRef .ashr v4i32 [0x80000000#64, 1#64, 2#64, 3#64] [33#64, 1#64, 1#64, 1#64]
#guard reduceCand .bxor v2i64 [0xF0#64, 0x0F#64] = reduceRef .bxor v2i64 [0xF0#64, 0x0F#64]

/-! ## 2. Implementation mutants

Kernel refutations (`¬ <contract> mutant`) live in
`LeanNative.Proofs.SimdLoweringProofs`; these `#guard`s replay the same
mutants against the lowered implementation on concrete inputs. -/

#guard carryAddMutant .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] = some [0#64, 1#64]
#guard lanewiseCand .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] = some [0#64, 0#64]

#guard unmaskedShiftMutant .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64) = none
#guard (shiftCand .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64)).isSome

#guard wrapExtractMutant v2i64 [5#64, 6#64] 3 = some 6#64
#guard extractCand v2i64 [5#64, 6#64] 3 = none

#guard wrapShuffleMutant v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 9] =
  some [1#64, 2#64]
#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 9] = none

#guard dropLaneReduceMutant .add v4i32 [1#64, 2#64, 3#64, 4#64] = some 6#64
#guard reduceCand .add v4i32 [1#64, 2#64, 3#64, 4#64] = reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64]
#guard dropLaneReduceMutant .add v4i32 [1#64, 2#64, 3#64, 4#64] ≠
  reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64]

/-- Shuffle mask entries `≥ 2^32` have no `i32` encoding (LLVM would truncate
`i32 4294967297` to `1`), so the lowering refuses them before emission. -/
def wideMask : List Nat := [0, 2 ^ 32 + 1]

#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] wideMask = none
#guard shuffleInstr .i32 4 wideMask = none
#guard shuffleInstr .i32 4 [0, 4, 1, 5] =
  some [.shufflevector outReg 4 4 (.int .i32) (.reg aReg) (.reg bReg) [0, 4, 1, 5]]

/-- Every mask the lowering can emit prints entries `< 2^32` only. -/
def emittedShuffleText (mask : List Nat) : String :=
  match shuffleInstr .i32 4 mask with
  | some ins => String.intercalate "\n" (ins.map PP.ppInstr)
  | none => ""

#guard emittedShuffleText wideMask = ""
#guard ((emittedShuffleText [0, 4, 1, 5]).splitOn "<i32 0, i32 4, i32 1, i32 5>").length = 2
#guard ((emittedShuffleText wideMask).splitOn "4294967297").length = 1

/-! ## 3. `vbin` module roundtrip (PP → Parse → evaluator) -/

def v4i32Ty : LLVMType := .vec 4 (.int .i32)

/-- `define <4 x i32> @vadd(<4 x i32> %a, <4 x i32> %b)` with a real `vbin add`,
`vbin and` and `vbin shl` chain. -/
def vbinModule : LLVMModule :=
  { fns :=
    [ { name := "vadd"
        retTy := v4i32Ty
        params := [{ name := "a", ty := v4i32Ty }, { name := "b", ty := v4i32Ty }]
        blocks :=
          [ { label := "entry"
              body :=
                [ .vbin "s" .add 4 .i32 (.reg "a") (.reg "b")
                , .vbin "m" .and_ 4 .i32 (.reg "s") (.reg "b")
                , .vbin "r" .shl 4 .i32 (.reg "m") (.reg "b") ]
              term := .ret (some (v4i32Ty, .reg "r")) } ] } ] }

def vecArg (xs : List Nat) : LLVMVal :=
  LLVMVal.agg (xs.map fun x => .bits .i32 (BitVec.ofNat 32 x))

def runVadd (m : LLVMModule) : Option ExecOutcome :=
  m.fns.head?.map fun fn => execFn m fn [vecArg [1, 2, 3, 4], vecArg [1, 1, 1, 1]] 8

#guard parseModule (PP.ppModule vbinModule) = some vbinModule
#guard ((PP.ppModule vbinModule).splitOn "add <4 x i32>").length = 2
#guard runVadd vbinModule = some (.returned (some (vecArg [0, 2, 0, 2])))
#guard ((parseModule (PP.ppModule vbinModule)).bind runVadd) = runVadd vbinModule

/-! ## 4. `undef`, missing lanes and memory without a store have no value

LLVM lets each use of `undef` choose another value, so no instruction may read a number from it. Each call of
`llvm.experimental.vector.compress` below has `undef` in one operand (a lane, the whole operand, or a register that
got it from another instruction) and has no result in both evaluators; the call with defined operands has one. -/

def compressCall (value mask passthru : Operand) : LLVMInstr :=
  .call (some "r") v4i32Ty "llvm.experimental.vector.compress.v4i32"
    [(v4i32Ty, value), (.vec 4 (.int .i1), mask), (v4i32Ty, passthru)]

def lanesOp (w : IntWidth) (l : List (Option Nat)) : Operand :=
  l.foldr (fun x t => .aggCons (x.elim .constUndef fun n => .constInt w n) t) .aggNil

/-- The value of `r` after the instructions, in the evaluator for functions. -/
def seqR (is : List LLVMInstr) : Option LLVMVal :=
  match execInstrs {} 4 {} is with
  | .inr st => st.regs.lookup "r"
  | .inl _ => none

/-- The same in the evaluator for GPU workgroups. -/
def wgR (is : List LLVMInstr) : Option LLVMVal :=
  let lane : WgLane := { st := {}, lds := {}, pc := none, prev := none, done := false }
  let run := is.foldl (init := some lane) fun l i => l.bind fun l =>
    match wgStepInstr { workgroupSize := 1, workgroupId := 0 } 0 l i with
    | .ok l' _ => some l'
    | .ub _ => none
  run.bind (·.st.regs.lookup "r")

def bothR (is : List LLVMInstr) : Option LLVMVal × Option LLVMVal := (seqR is, wgR is)

def valueOp : Operand := lanesOp .i32 [some 5, some 6, some 7, some 8]
def maskOp : Operand := lanesOp .i1 [some 0, some 1, some 0, some 1]

#guard bothR [compressCall valueOp maskOp .constZero] = (some (vecArg [6, 8, 0, 0]), some (vecArg [6, 8, 0, 0]))
#guard bothR [compressCall .constUndef maskOp .constZero] = (none, none)
#guard bothR [compressCall valueOp .constUndef .constZero] = (none, none)
#guard bothR [compressCall valueOp maskOp .constUndef] = (none, none)
#guard bothR [compressCall (lanesOp .i32 [none, some 6, some 7, some 8]) maskOp .constZero] = (none, none)
#guard bothR [compressCall valueOp (lanesOp .i1 [some 0, some 1, none, some 1]) .constZero] = (none, none)
#guard bothR [compressCall valueOp maskOp (lanesOp .i32 [some 0, some 0, some 0, none])] = (none, none)
#guard bothR [.select "u" (.constInt .i1 1) v4i32Ty .constUndef .constZero, compressCall valueOp maskOp (.reg "u")]
  = (none, none)
#guard bothR [.insertelement "u" 4 (.int .i1) .constUndef (.constInt .i1 1) .i32 (.constInt .i32 0),
  compressCall valueOp (.reg "u") .constZero] = (none, none)
-- Lanes, elements and fields that an operand does not list are `poison`, as in the printed text.
#guard bothR [compressCall valueOp (lanesOp .i1 [some 1]) .constZero] = (none, none)
#guard bothR [compressCall (lanesOp .i32 [some 5, some 6, some 7]) maskOp .constZero] = (none, none)
#guard PP.ppTypedOperand v4i32Ty (lanesOp .i32 [some 5, some 6, some 7]) =
  "<4 x i32> <i32 5, i32 6, i32 7, i32 poison>"
#guard evalTypedOperand {} (.array 2 (.int .i8)) (lanesOp .i8 [some 1]) = .agg [.bits .i8 1, .poison]
#guard evalTypedOperand {} (.structFields false (.cons (.int .i8) (.cons (.ptr 0) .nil))) (lanesOp .i8 [some 1])
  = .agg [.bits .i8 1, .poison]
-- A new stack slot is undefined, and so are the padding of a struct and the bytes after a three-lane vector.
def slotOf (ty : LLVMType) (before : List LLVMInstr) : List LLVMInstr :=
  .alloca "p" ty 16 :: before ++ [.load "v" false v4i32Ty (.reg "p") 16 5]
def putSlot (ty : LLVMType) (v : Operand) : LLVMInstr := .store false ty v (.reg "p") 16 5
def pairTy : LLVMType := .structFields false (.cons (.int .i32) (.cons (.int .i64) .nil))
def readMask : List LLVMInstr := [.alloca "p" (.vec 4 (.int .i1)) 16, .load "m" false (.vec 4 (.int .i1)) (.reg "p") 16 5]

#guard bothR (slotOf v4i32Ty [putSlot v4i32Ty valueOp] ++ [compressCall (.reg "v") maskOp .constZero])
  = (some (vecArg [6, 8, 0, 0]), some (vecArg [6, 8, 0, 0]))
#guard bothR (slotOf v4i32Ty [] ++ [compressCall (.reg "v") maskOp .constZero]) = (none, none)
#guard bothR (readMask ++ [compressCall valueOp (.reg "m") .constZero]) = (none, none)
#guard bothR (slotOf pairTy [putSlot pairTy .constZero] ++ [compressCall (.reg "v") maskOp .constZero]) = (none, none)
#guard bothR (slotOf (.vec 3 (.int .i32)) [putSlot (.vec 3 (.int .i32)) .constZero] ++
  [compressCall (.reg "v") maskOp .constZero]) = (none, none)
-- A type that does not fill its last byte leaves the other bits of that byte undefined, and only such a store can be
-- read back as such a type: a load may not drop bits, nor read bits that the store left open.
def reread (src : LLVMType) (v : Operand) (dst : LLVMType) : List LLVMInstr :=
  [.alloca "p" (.int .i32) 16, .store false src v (.reg "p") 16 5, .load "m" false dst (.reg "p") 16 5]
def sevens : Operand := lanesOp .i32 [some 7, some 7, some 7, some 7]
def firstLane (b : Operand) : List LLVMInstr :=
  [.insertelement "k" 4 (.int .i1) .constZero b .i32 (.constInt .i32 0), compressCall sevens (.reg "k") .constZero]
def bitsTy (n : Nat) : LLVMType := .vec n (.int .i1)
def i8Op (n : Nat) : Operand := .constInt .i8 n
def seven : Option LLVMVal := some (vecArg [7, 0, 0, 0])

#guard bothR (reread (.int .i1) (.constInt .i1 1) (.int .i1) ++ firstLane (.reg "m")) = (seven, seven)
#guard [1, 5, 245].all fun n => bothR (reread (.int .i8) (i8Op n) (.int .i1) ++ firstLane (.reg "m")) = (none, none)
#guard bothR (reread (bitsTy 4) maskOp (bitsTy 4) ++ [compressCall valueOp (.reg "m") .constZero])
  = (some (vecArg [6, 8, 0, 0]), some (vecArg [6, 8, 0, 0]))
#guard [5, 245].all fun n => bothR (reread (.int .i8) (i8Op n) (bitsTy 4) ++ [compressCall sevens (.reg "m") .constZero])
  = (none, none)
-- The low four bits of a byte: known after a store of `i8`, not after a store of `i1` or `<4 x i1>`.
def lowFour (ty : LLVMType) (v : Operand) : List LLVMInstr :=
  reread ty v (.int .i8) ++ [.bitcast "b" (.int .i8) (.reg "m") (bitsTy 8),
    .shufflevector "s" 8 4 (.int .i1) (.reg "b") .constZero [0, 1, 2, 3], compressCall sevens (.reg "s") .constZero]
#guard bothR (lowFour (.int .i8) (i8Op 1)) = (seven, seven)
#guard bothR (lowFour (.int .i1) (.constInt .i1 1)) = (none, none)
#guard bothR (lowFour (bitsTy 4) maskOp) = (none, none)
-- A full byte of lanes and an open one; `i1` against vectors of another length.
def lanesUpTo (n : Nat) : Operand := lanesOp .i1 ((List.range n).map fun i => some (i % 2))
#guard [1, 7, 8, 9, 12, 16, 17].all fun n => bothR ((reread (bitsTy n) (lanesUpTo n) (bitsTy n)).dropLast ++
    [.load "r" false (bitsTy n) (.reg "p") 16 5]) =
  let v := some (LLVMVal.agg ((List.range n).map fun i => .bits .i1 (BitVec.ofNat 1 (i % 2)))); (v, v)
#guard [(9, 12), (12, 9), (5, 4), (4, 5), (8, 4), (16, 12)].all fun (n, k) =>
  bothR ((reread (bitsTy n) (lanesUpTo n) (bitsTy k)).dropLast ++ [.load "r" false (bitsTy k) (.reg "p") 16 5]) =
  let v := some (LLVMVal.agg (List.replicate k .poison)); (v, v)
-- Only the same type at the same address reads such a store: not the last byte of a longer one, not `i1` as `<1 x i1>`,
-- not bytes that several stores wrote.
def loadAt (k : Nat) (dst : LLVMType) : List LLVMInstr :=
  [.getelementptr "q" false (.int .i8) (.reg "p") [(.i64, .constInt .i64 k)], .load "m" false dst (.reg "q") 1 5]
def storeAt (k : Nat) (src : LLVMType) (v : Operand) : List LLVMInstr :=
  [.getelementptr s!"w{k}" false (.int .i8) (.reg "p") [(.i64, .constInt .i64 k)], .store false src v (.reg s!"w{k}") 1 5]
def slot4 : LLVMInstr := .alloca "p" (.int .i32) 16
def allPoison (n : Nat) : Option LLVMVal × Option LLVMVal :=
  let v := some (LLVMVal.agg (List.replicate n .poison)); (v, v)
#guard bothR (slot4 :: storeAt 0 (bitsTy 12) (lanesUpTo 12) ++ loadAt 1 (bitsTy 4) ++ [compressCall valueOp (.reg "m") .constZero])
  = (none, none)
#guard bothR (slot4 :: storeAt 0 (bitsTy 9) (lanesUpTo 9) ++ loadAt 1 (.int .i1) ++ firstLane (.reg "m")) = (none, none)
def loadR (k n : Nat) : List LLVMInstr :=
  [.getelementptr "q" false (.int .i8) (.reg "p") [(.i64, .constInt .i64 k)], .load "r" false (bitsTy n) (.reg "q") 1 5]
#guard bothR (slot4 :: storeAt 0 (.int .i1) (.constInt .i1 1) ++ loadR 0 1) = allPoison 1
#guard bothR (slot4 :: storeAt 0 (.int .i8) (i8Op 5) ++ storeAt 1 (bitsTy 4) maskOp ++ loadR 0 12) = allPoison 12
#guard bothR (slot4 :: storeAt 1 (bitsTy 4) maskOp ++ loadR 0 12) = allPoison 12
#guard [0, 1].all fun k => bothR (slot4 :: storeAt k (bitsTy 12) (lanesUpTo 12) ++ storeAt (1 - k) (bitsTy 12) (lanesUpTo 12) ++
  loadR k 12) = allPoison 12
#guard bothR (slot4 :: storeAt 0 (bitsTy 12) (lanesUpTo 12) ++ loadR 0 8) = allPoison 8
#guard bothR (slot4 :: storeAt 0 (.int .i16) (.constInt .i16 0xAA) ++ loadR 0 16) =
  let v := some (LLVMVal.agg ((List.range 16).map fun i => .bits .i1 (BitVec.ofNat 1 (if i < 8 then i % 2 else 0)))); (v, v)
-- Workgroup memory starts undefined too.
#guard (do
  let lane ← wgInitLane "entry" {} [] { name := "f", params := [], retTy := .void, blocks := [] } 16 16 []
  match wgStepInstr { workgroupSize := 1, workgroupId := 0 } 0 lane (.load "r" false (.int .i32) (.constNull) 4 3) with
  | .ok l _ => l.st.regs.lookup "r"
  | .ub _ => none) = some .poison
#guard bothR [.add "r" .none .i32 .constUndef (.constInt .i32 1)] = (some .poison, some .poison)
#guard LLVMVal.undefOf (.structFields false (.cons (.int .i64) (.cons (.ptr 0) .nil))) = .agg [.poison, .poison]

end LeanNative.Tests.Wave2CoreSimd
