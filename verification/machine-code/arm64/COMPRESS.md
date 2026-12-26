# `compress` in the loop language, with LLVM and ARM64 lowerings: result

The general result of the ARM64 lowering and its limits are in `RESULT.md`; they hold here too. `VExp.compress m v` packs the lanes of `v` whose mask bit is set to the front, zeros after them.
The theorems keep their statements and now cover it: `lower_correct` and `lower_into_correct` for LLVM, and for ARM64

```lean
theorem compile_correct {k : K} {bytes : List (BitVec 8)} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) (prog : CpuProgram) {s : St} (hs : Before k xs bytes s) :
    StepReaches prog (After k xs s) s
```

## Bases
The numbers below were measured on `main` at 90761282 with the ARM model at a858af62. Since then
`Loop/Mach` lost one theorem without content and one bound variable has a new name; no other file of the ARM64 lowering changed.

## What it adds to the shared LLVM evaluator
One LLVM intrinsic, `llvm.experimental.vector.compress`, in three shapes: `.v16i32`, `.v4i32`, `.v2i64`. They are three new cases
of `intrinsicResult` in `LeanNative/Backend/LLVMAst/Eval.lean`, with the helpers `laneWords` and `compressResult` (25 lines). The
model gives a result only if no lane of the three operands is poison and the third operand (passthru) is all zeros; any other
call has no result there and stays an unmodelled call. `wgRunCall`, the evaluator for GPU workgroups, also uses
`intrinsicResult` and so knows the three names too.

Undefined values. A call must not get a definite result from an operand whose lanes LLVM leaves open. The evaluator read
several such values as zeros. All of these are poison now, for every instruction and in both evaluators:
- `undef` of every type (`LLVMVal.undefOf` in `Syntax.lean`);
- lanes, elements and fields that an operand does not list (the printer writes them as `poison`);
- the bytes of a new `alloca` slot and of workgroup memory, until the program stores to them;
- the padding of structs and the bytes after the lanes of a vector, when such a value is stored.

Types that do not fill their last byte (`i1`, `<4 x i1>`). LLVM 23 writes zeros in the other bits of that byte on a store, and a load
that would drop a set bit gives poison. Older versions, which the driver also accepts, leave those bits open and define a load of
such a type only after a store of the same type. The model takes what holds in all of them:
- the store marks each of its bytes with the type and the number of the byte (`MemByte.part`); a load of any other type gives poison;
- a load of such a type gives a value only if all its bytes are marked with this type and count up from 0. Then one store of the same
  type at the same address wrote them all. Otherwise every lane is poison, also if one of the bytes is poison.

The model is stricter than LLVM 23 there, not wrong: `i8 1` read back as `i1` is poison, and so is a `bitcast` between `i1` and
`<1 x i1>`, which the evaluator computes through these bytes.

The `check` of the loop language refuses `i1` in memory, so its programs never do this.

`Tests/Wave2CoreSimdTests.lean` checks all of this in both evaluators. Globals keep their printed initializer.

The theorems about `alloca` in `verification/lean-mlir-bridge` are adapted. CI does not build that project. The changed
theorems were checked with Lean 4.37.1 against a small stand-in for the `LLVM.IntW` type, not with the project's own toolchain.

**Limit.** The LLVM theorems are about this evaluator. They do not cover `llc`, which LLVM uses to turn the text into machine
code. `llc` has a known fault here: it miscompiles this intrinsic on ARM with SVE (llvm-project #256225). The ARM64 theorems
do not depend on it, because their bytes do not come from `llc`.

## Files changed outside the ARM64 part (`Loop/Mach/`, `verification/machine-code/arm64/`)
- `LeanNative/Backend/TargetIR.lean`, `LeanNative/Backend/LLVMAst/{Eval,Syntax}.lean`, and their copies in `verification/lean-mlir-bridge/`: the cases above and undefined values.
- `LeanNative/Proofs/Par/LL/{Model,Calc}.lean`: the list of names that the evaluator handles itself gets the three names.
- `LeanNative/Roadmap/Loop/`: `Lang` (constructor, meaning, `check` allows the three shapes, three reserved names), `Lower` (the
  call; `lowerModule` declares the intrinsic if it is called), `ExprProof` (`RunCall` is now a handler that gives intrinsics
  their meaning), `VecProof` (the proof), `Flow`, `Main`, `Static`, `StmtProof` (1 to 4 lines each).
- Generated snapshots, and the source pin `TREE` in `verification/continuity/report.py`. The pin asks for a review of these
  files; it was recomputed, and that is not a review.

## ARM64
- 4 x u32 and 2 x u64: SVE `PTRUE` with a fixed count, `CMPNE`, `COMPACT`, proved for every vector length. **16 lanes are not
  lowered to ARM64**: vectors have 128 bits there and `compile` gives `none` (`compress32x16_refused`).
- `ArmLower/Compress.lean`: `compress32_correct`, `compress64_correct`, each one application of the theorem; `compress_witness` meets
  all hypotheses with a concrete call; `compress_mutants_refused` refuses three changed `COMPACT` words in the kernel.
- The code needs a CPU with SVE. `compact32K` and `compact64K` do the same task with NEON only and stay. No theorem says that the
  two programs denote the same value.

## Numbers (16 cores, Lean 4.37.1, fresh clone)
- `lake build` in `lower/`, with the root modules it needs: 139 jobs, 2 min 23 s, at most 2.7 GiB in a process. `LeanNative`, `Proofs`,
  `Tests`, `Roadmap` and the AMDGPU, Metal, CUDA, TPU and SPIR-V libraries build too. `leanchecker` on 25 modules: 99 s, 9.6 GiB.
- Axioms of the theorems named here: `propext`, `Classical.choice`, `Quot.sound`.
- Code size: 348 bytes (u32) and 340 (u64); NEON 692 and 476. Speed was not measured. Nothing ran on real hardware.
- Lines: 3280 in `Loop/Mach`, 3380 in `lower/ArmLower`, 418 in `lower/test`.
- qemu against `K.denote`, `test/run.sh 505 5000`: 18656 cases at each of 4 SVE vector lengths (16, 32, 64, 256 bytes), 0 failures;
  444 of the 5000 random programs are refused. The harness reports all 3 planted faults.
- Changed bytes, `test/Tamper.lean`: 725220 changes in 11 programs, 0 accepted.
- LLVM route, `test/Llvm.lean`: the three modules against `K.denote`, 72 cases, 0 failures, with the clang 23.1.3 of the Lean toolchain
  (`-O0`, `-O2`, `-O3`) and with LLVM 19.1.7 for x86-64 and, under qemu, aarch64. LLVM 18 does not know the intrinsic: linking fails.

## Commands
    git fetch origin mc/arm64-compress; git checkout FETCH_HEAD; cd verification/machine-code/arm64/lower; lake build
    QEMU=<qemu-aarch64> test/run.sh 1 300; lake env lean --run test/Tamper.lean
