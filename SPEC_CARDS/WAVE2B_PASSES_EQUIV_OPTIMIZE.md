# Spec Card — Wave 2B: Verified Default Passes, Two-Mode Equivalence, `VeIR` Leaf LLVM Validator & Offline `optimize`

- **Repository**: `lfglabs-dev/lean-native`, scalar join base `ec56b0869d25093dd7d9453bc05028ad2271baa7`, countdown base `73525220062a52156e82df7ef80f20c0e73047b5`
- **Track**: Wave 2B (`feat/v2-wave2b-passes-equiv-hybrid-optimize`)

## 1. Covered Files & Boundary

- **Ten deterministic stages (`LeanNative/Transform/`)**:
  - `Pipeline.lean` records a `PassStepReceipt` for each stage of `defaultPasses`, in order: `inline-cases`, `copy-forward`, `fold-scalar-init`, `scalar-join-args`, `unbox-scalar-tuple`, `copy-forward`, `unbox-scalar-tuple`, `perceus-reuse`, `word-peephole`, `nat-countdown-spec`.
  - `InlineCases.lean` (1): inline DAG call cones and simplify `cases` on constructors and literals.
  - `CopyForward.lean` (2, 6): forward same-type aliases when neither name is rebound. Mismatched copies remain visible to the typed lowerer.
  - `FoldScalarInit.lean` (3): replace consecutive aligned byte-offset setters of a fresh zero-filled, scalar-only record by its final operands. Require layout order, exact widths, pre-bound sources, no shim override and a non-escaping projection/drop tail. Preserve offset and unit bindings.
  - `ScalarJoinArgs.lean` (4): factor a two-slot allocation through a single owned object formal. Every literal branch must end with the same tag and layout and an immediate jump, possibly after two exact setters in either order (`JoinInit.lean`). Pass the final words in layout order. Reject stale operands, aliasing, recursion, unsupported control flow, misaligned writes, wrong projections and missing or nonterminal drops. The next stage removes the reconstructed allocation.
  - `UnboxScalarTuple.lean` (5, 7): eliminate scalar `box`/`unbox` pairs and unbox non-escaping flat tuples. The second round follows aliases exposed by the first.
  - `PerceusReuse.lean` (8): cancel RC borrow pairs and fuse `rc == 1` reuse.
  - `WordPeephole.lean` (9): simplify algebraic, bitwise and power-of-two operations.
  - `NatCountdownSpec.lean` (10): canonical two-parameter ingest numbering only. Test the owned object once, unbox a small Nat, and jump with the predecessor and UInt64 accumulator. Keep the original body on a guard miss. Reject local definitions of any of the five shim names.
- **Two-Mode Equivalence & Pass/Mutant Proofs (`LeanNative/Proofs/`)**:
  - `LeanNative/Proofs/Passes/CopyForwardProofs.lean`: `copyForward_passSound` holds for all modules. `forward_rebound_mutant_not_modRefines` shows why source rebinding matters: the reference returns the saved input `1`, while the mutant returns `2`.
  - `FoldScalarInitProofs.lean`: `foldScalarInit_passSound` assumes `ScalarSetter.SetterSpec`. A successful fresh setter takes the exact word type, updates just its field and returns unit. `ScalarSetter.lean` proves this, normalization and renaming for a concrete partial oracle. This is not a C refinement theorem. `PipelineRefines.init_firing` witnesses allocation and drop removal. Ownership composition accepts the law or a proof that stages 3 and 4 together did not change their input (`InitOK`).
  - `JoinInitProofs.sources_sim` and `ScalarJoinArgsProofs.factor_passSound` preserve the exact heap and postcondition under `SetterSpec`. `scalarJoinArgs_passSound` composes with the unbox simulation under `ExtRename`, `ExtNorm` and `unboxAdm`. `PipelineRefines.join_firing` pins the optimized two-arm join, including the byte-8-before-byte-0 arm: both jumps pass `[1,2]`, and the join returns its second scalar. `Wave2BTests.ScalarJoin` checks rejection mutants. `AllocRcBenchTests` pins Flag A/D/W = 0/2/0 and reachable 26/59/27. These are static sites, not executed counts or speed measurements.
  - `LeanNative/Proofs/Passes/PipelineRefines.lean`: `twoRounds_refines` composes both rounds. `optimizeModule_refines_noCountdown` requires a normalizing, address-insensitive oracle satisfying `SetterSpec`, inline refinement, `LocalUnique` on the input to Perceus and no countdown firing. `InlComp.lean` checks the same no-fire boundary in `pipeOwnOK` for downstream ownership proofs. `optimizeModule_refines` covers firing modules with the following additional conditions.
  - `LeanNative/Proofs/Passes/NatCountdownSpecProofs.lean`: `natCountdownSpec_passSound` requires accumulator slot 1 bound at canonical entries (`admitted`). Internal calls bind it automatically. `NatShimSpec` is a heap-preserving IR oracle contract for 64-bit targets: `is_scalar` selects exactly `.imm n` with `n < 2^63`; `unbox`, `eq`, `sub` and `cast` require that bound on every immediate operand. Oversized tags, pointers and non-object values take the fallback. The equations do not model owned-argument decrements inside C shims. C conformance, LLVM execution and speed are outside the theorem.
  - **Countdown statement changes:** `optimizeModule_refines` adds `NatShimSpec ext` and intersects `pipelineAdm AdmI` with `admitted`. `optimizeModule_refines_of_inlineId` requires `enabled (beforeCountdown m) = false`. `pipeOwnOK` adds the same no-fire check for the entire module: one firing declaration excludes even untouched declarations from `optimizeModule_modRefinesOn_own` and downstream ownership proofs. `optimizeModuleCore_refines_of_passes` requires `hJoin` at stage four and `hNat` at stage ten.
  - **Reachable and refuted:** `model_spec`, `countdown_fires` and `countdown_positive` exhibit a one-step countdown from `(1,9)` returning `0`. `unguarded_not_modRefines` uses a live pointer accepted by the reference zero test: unconditional unboxing gets stuck. The pointer oracle is a semantic countermodel, not a claim about canonical C Nat encodings.
  - `LeanNative/Proofs/Equivalence/CutpointSim.lean` (Mode 1: `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`, `hashConeOpt_refines_parametric`)
  - `LeanNative/Proofs/Equivalence/DisposableSpec.lean` (Mode 2: `PhiDetObsOn`, `refines_of_disposable_spec`, `equiv_of_disposable_spec`, `diffSquares_equiv_via_phi`)
  - `LeanNative/Proofs/Passes/PassProofsAndMutants.lean` (`inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`, two-sided `aliasedReuseMutant_not_refines`, `peephole_*`, `multiPassPipeline_refines`)
- **Hybrid Graduation, `VeIR` Leaf LLVM Validator & Offline `optimize` Loop**:
  - `LeanNative/IR/LCNFIngest.lean` (`matchRuntimeShimFap?` graduating `Nat`/`Array` `p5_lane4_coverage_and_lto.json` cones through `--backend=hybrid`)
  - `LeanNative/Backend/VeIRValidator.lean` + `LeanNative/Proofs/VeIRValidatorProofs.lean` (`evalVeIRLeafFn`, `VeIRLeafRefines2`, `veir64_add_agrees_llvmAst`, `veir_xorDirect_refines_xorViaArith`, `veir_unmaskedShiftMutant_not_refines`)
  - `LeanNative/Driver/Optimize.lean` (`lean-native optimize`: hot-cone profiler -> `<1 ms` `FastCheck` filter -> Stage-1 `@[csimp]` pure-Lean replacement module + Stage-2/3 `certs/` Lake target with `private theorem` certificates proved by `simp only` over kernel-checked `BitVec` lemmas + 11-run interleaved A/B + A/A control `certs/receipts.json`)

## 2. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Disposable intermediate spec `Phi` (`0` TCB leak)** | `equiv_of_disposable_spec` (`DisposableSpec.lean`) | If `cRef |= Phi` and `cOpt |= Phi` for an observably deterministic `Phi` (`PhiDetObsOn Admitted Phi`) under `ExternSerial` + `ExternDet`, then `EquivOn progRef progOpt Admitted cRef cOpt` holds in both directions — `Phi` does not appear in `EquivOn` and never enters the TCB. |
| **Cutpoint simulation across external calls** | `cutpoint_extern_call_step` (`CutpointSim.lean`) | When `cRef` and `cOpt` reach an external call cutpoint `fn` with equal argument values and heap, refinement holds parametrically over *every* external oracle `prog.extCall`. |
| **Perceus alias safety vs. `aliasedReuseMutant`** | `perceusSafeUpdate_refines`, `aliasedReuseMutant_not_refines` (`PassProofsAndMutants.lean`) | Incrementing a caller-aliased reference before `reuse` preserves every caller root's `ValTree`, whereas omitting the alias `rcInc` (`aliasedReuseMutant`) clobbers caller root `0` in-place and is kernel-refuted (`¬ RefinesOn`). |
| **Sequential pass composition** | `multiPassPipeline_refines` (`PassProofsAndMutants.lean`) | Pass refinements compose directly via `RefinesOn.trans` over quotient `ObsEquiv`. |
| **`VeIR` poison-aware leaf LLVM validation** | `VeIRLeafRefines2`, `veir64_*_agrees_llvmAst` (`VeIRValidatorProofs.lean`) | `evalVeIRLeafFn` models LLVM `poison` (`VeIRWord.poison`) vs. UB (`.ub`) over `BitVec` operations reducible by `bv_decide` and agrees with `LLVMAst.stepInstr` across defined, overshift-to-poison, and poison-operand shifts. |
| **Offline split-certificate `optimize` loop** | `runOptimizePipeline` (`Optimize.lean`) | Runs zero LLMs during builds; filters cones fail-closed via `<1 ms` `FastCheck`; emits C-FFI-free Stage-1 `@[csimp]` pure-Lean modules (`0` compiler deps, expanding internal call cones) and Stage-2/3 `certs/` `private theorem` certificates + 11-run interleaved A/B + A/A `receipts.json` (`beats_control_2x ↔ error_count == 0 ∧ work_units_matched ∧ digests_matched ∧ ab_gain > 0 ∧ ab_gain >= 2 * aa_spread`). |

## 3. Reachable Concrete Positive Traces

1. **Disposable Spec `Phi` Kernel Equivalence**: `diffSquares_equiv_via_phi` proves `(a + b)^2 - (a - b)^2` equivalent to `(a * b) <<< 2` across all `2^128` 64-bit inputs via `equiv_of_disposable_spec`, erasing `diffSquaresPhi` completely from the theorem type.
2. **Parametric Cutpoint Simulation**: `hashConeOpt_refines_parametric` proves pre-call strength reduction (`x + x → x <<< 1`) and post-call algebraic cancellation (`(h + y) - y → h`) around an opaque external call `"ext_hash_u64"` for *all* external oracles `prog`.
3. **4-Pass Composed Pipeline**: `multiPassPipeline_refines` composes `InlineCases` + `UnboxScalarTuple` (`inlineAndCasesCtor_refines`) with `WordPeephole` (`callerCtorCasesOpt_to_peephole`) via `RefinesOn.trans`.
4. **`VeIR` Leaf LLVM TV**: `veir_xorDirect_refines_xorViaArith` proves `(a | b) - (a & b)` refined by `a ^ b` at the `LLVMFn` SSA level across all `2^128` 64-bit inputs.

## 4. Epistemic Partition

### Proved (`kernel-checked`, audited by `#verify_lean_native_axioms`)
- **Guarded countdown (pure kernel)**: `natCountdownSpec_passSound`, `model_spec`, `countdown_fires`, `countdown_positive`, `unguarded_not_modRefines`, `optimizeModule_refines_noCountdown`, `joint_firing`. The last applies `optimizeModule_refines` and identifies the guarded output on the same module. Its oracle `model'` drops the pointer exception so that `model'_rename`, `model'_norm` and `model'_spec` hold together.
- **Pure Lean kernel (`only [propext, Classical.choice, Quot.sound]`)**: `refines_of_disposable_spec`, `equiv_of_disposable_spec`, `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`, `inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`, `unboxExec_i64_refines`, `unbox_box_roundtrip_i32`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`, `perceusInPlaceExec_refines`, `aliasedReuseMutant_not_refines`, `veir64_add_agrees_llvmAst`, `veir64_xor_agrees_llvmAst`, `veir64_shl_inrange_agrees_llvmAst`, `veir64_shl_overshift_agrees_llvmAst`, `veir64_shl_poison_lhs_agrees_llvmAst`, `veir_unmaskedShiftMutant_not_refines`.
- **Lean kernel + `bv_decide` LRAT certificate (`TRUSTED.md` line-locked)**: `diffSquares_equiv_via_phi`, `hashConeOpt_refines_parametric`, `peephole_mul8_eq_shl3`, `peephole_udiv8_eq_lshr3`, `peephole_urem8_eq_band7`, `peephole_xor_cancel_right`, `peephole_not_not_neg_neg`, `callerCtorCasesOpt_to_peephole`, `multiPassPipeline_refines`, `optimizeModule_fourPass_exec_refines`, `veir_xorDirect_refines_xorViaArith`.

### Counterexample / Mutant-Refuted
- `aliasedReuseMutant_not_refines`: proves `¬ RefinesOn {} {} AdmittedLiveScalarBox perceusSafeUpdateCode aliasedReuseMutant` when caller retains root `0` (`42#64` clobbered in-place to `99#64`).
- `veir_unmaskedShiftMutant_not_refines`: proves `¬ VeIRLeafRefines2 llvmMaskedShiftFn llvmUnmaskedShiftMutantFn` on `(a = 1, b = 64)` where unmasked `shl i64` yields LLVM `poison`.

### Unchecked (Caller Obligations & TCB — listed in [`TRUSTED.md`](../TRUSTED.md))
- Whole-pass universal quantified soundness over arbitrary cyclic `jp`/`jmp` CFGs in `InlineCases.runModule` / `UnboxScalarTuple.runModule` / `PerceusReuse.runModule` / `WordPeephole.runModule`: per-transformation soundness theorems and concrete multi-pass `RefinesOn.trans` witnesses are kernel-proved, while `lean-native optimize` emits per-cone Stage-1 `@[csimp]` and Stage-2/3 `private theorem` proofs for eligible scalar cones that pass the timing gate. The receipt fields `certified` and `certified_cone_count` cover only landed, eligible cones after every selected cone renders, endpoint readback succeeds and stock Lean accepts both generated files. A rendering or elaboration failure aborts the batch and clears the owned artifacts and receipt. Independent untrusted kernel replay requires a separate audit.
- Host OS scheduling jitter during the 11-run interleaved A/B + A/A benchmark (mitigated by rejecting any speedup below `2 ×` the measured A/A control spread).

### Outside Scope
- Interprocedural heap escape analysis across indirect higher-order closure calls (`pap`/`fvar`, which remain delegated to stock Lake/LLVM in `--backend=hybrid`).
