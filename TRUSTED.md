# Trusted code

Everything `lean-native` trusts and does not prove in the pure Lean kernel is listed here.
A property of a compiled binary or optimization certificate is only as strong as this list.
Add an entry in the same change that adds trusted code.

Each entry names its files with their exact line counts, which `lean-native lint --fix` writes and
`lean-native lint` checks (rules `trusted-listed` and `trusted-size`), followed by:

- **Does:** what the code does.
- **Trusted:** what a reader takes on trust beyond the Lean 4 kernel.
- **Not tested:** remaining gaps.

`lean-native lint` also enforces `no-sorry` (`0 sorry`, `0 admit`, `0 sorryAx`), `no-forbidden-tcb`
(`0 native_decide`, `0 +native`, `0 ofReduceBool`, `0 ofReduceNat`, `0 trustCompiler`), `twins`
(zero replacement twin declarations or comments retaining replaced code), and `layering`
(executable Core `LeanNative` modules never import proofs, tests, or opt-in GPU/embedded targets).

## Trusted by every Lean program and native build

The Lean 4 (`v4.36.0`) kernel, elaborator, LCNF compiler frontend, and runtime (`lean.h`,
`libleanshared`), `clang` / LLVM (`llc`, `lld`, `objcopy`, `nm`), the operating system, and the
host CPU hardware.

## Native C runtime shim

### `lean.h` ABI forwarding shim and Stage C1 scalar pool

`runtime/lean_native_rt.c`, 556 lines

- **Does:** Exports 165 non-inline C symbols (`lean_native_rt_*`) in 1-to-1 bijection with
  `LeanNative/Backend/RuntimeAbi.lean` forwarding `static inline` helpers from Lean 4's `<lean/lean.h>`
  (scalar boxing/unboxing, reference-count `lean_inc`/`lean_dec`, tagged-scalar-safe exclusivity probe
  `lean_native_rt_is_exclusive_obj`, constructor allocation, Perceus in-place conditional slot reuse
  `lean_native_rt_reuse_or_alloc_ctor`, `uint8`/`uint16`/`uint32`/`uint64` field getters/setters,
  closures, and `Nat`/`Int`/`String`/`Array`/`ByteArray`/`ST.Ref`/`IO` primitives) so `LLVMAst`
  modules emitted by `LeanNative.Backend.LLVMLower` link cleanly against Lean's runtime ABI. It
  declares the prototypes of 11 `libleanshared` exports that `lean.h` does not declare
  (`lean_byte_array_copy_slice`, `lean_get_stdout`/`stderr`, `lean_io_getenv`, `lean_io_rename`,
  `lean_io_mono_ms_now`/`nanos_now`, `lean_st_ref_ptr_eq`, `lean_string_to_utf8`,
  `lean_string_validate_utf8`, `lean_string_from_utf8_unchecked`). `BuildExe` resolves a
  pre-compiled `lean_native_rt.bc` (for `--lto=thin`) or `lean_native_rt.o` (for `--lto=off`) when
  installed in the runtime search path, falling back to compiling `runtime/lean_native_rt.c` to
  bitcode and linking it into `lnir.o` with `-mlink-builtin-bitcode`.
- **Trusted:**
  - Each `lean_native_rt_*` C function forwards its `<lean/lean.h>` primitive unchanged, so
    ownership is the primitive's own (the `b_lean_obj_arg` / `lean_obj_arg` / `lean_obj_res`
    spellings are documentation macros for `lean_object *`), and matches the closed signature table
    in `LeanNative/Backend/RuntimeAbi.lean` (checked in CI by `scripts/check_runtime_abi_sync.py`).
    The Wave 1 shims' slot types were read from each `@[extern]` declaration's impure signature in
    the 4.36 toolchain, the same signature `LCNFIngest` lowers the call site from.
  - The 11 `libleanshared` prototypes match the declarations `EmitC` emits for the same functions
    (world tokens erased).
  - `lean_native_rt_is_exclusive_obj` checks `!lean_is_scalar(a0) && lean_is_exclusive(a0)` before
    reading `m_rc`, matching `OmniEval`'s `evalPrimOp .isShared` and `evalGuard .isUniqueObj` on
    both heap pointers and tagged scalar immediates.
  - `clang -O2 -DNDEBUG` lowers `runtime/lean_native_rt.c` faithfully to the LLVM IR whose core
    `box`/`unbox`, `box_uint32`/`unbox_uint32`, `is_scalar`, `is_exclusive_obj` (tagged scalar and
    heap `m_rc` branches), and `ctor_get_uint64`/`ctor_set_uint64` bodies are proved in
    `RuntimeShimLLVMProofs`. `ParsedObjRuntime` models the 8-byte `HeapMemS` header (unconstrained
    `m_cs_sz`), fresh allocation and single-threaded RC fast path. Heap stays L2: C forwarders
    delegate to `libleanshared`; linked allocation and recursive `lean_del_object` remain trusted.
- **Not tested:** Concurrent multi-threaded `m_rc < 0` (`MT`) atomic reference-count transitions
  inside `OmniEval`, which models single-threaded positive reference counts (`rc ≥ 1`).

**Scalar pool (same runtime file).**

`ln_pool_sumsq` is a separate hybrid project entry, outside the 165 lean.h
forwarders. Trust its 17 UInt64 arguments (n, W and 15 padded interior cuts),
its unsigned square/add loop and ordered slot reduction at L1 only. Trust POSIX
`pthread_create`/`pthread_join`, the OS online CPU count and scheduler, and C11
atomics: one CAS reserves the team including the caller, each worker publishes
its own result with release, and the caller acquires after joining. A failed
join aborts because stack ownership cannot safely be recovered. An unavailable
team, including nested entry, returns zero for inline sequential replay.

Workers receive only C stack slots, never `lean_object*`, shared mutable heap
objects or borrowed `ByteArray` slices. Future buffer support requires parent
`lean_inc_ref` before dispatch, strictly read-only `const` views, no worker RC
and parent `lean_dec_ref` only after all joins. No shared RC proof is assumed.

**Equal-work pool (same runtime file).**

`ln_pool_eqwork` is a second separate hybrid project entry, again outside the 165
lean.h forwarders. Trust its 17 `UInt64` arguments (n, W and 15 padded interior
cuts), the `__attribute__((noinline, used))` SplitMix64 chunk kernel
`ln_eqwork_chunk` with its `#pragma clang loop vectorize(disable)` loop, and the
ordered slot reduction at L1 only. Trust the same POSIX
`pthread_create`/`pthread_join`, OS online CPU count and C11 atomics assumptions as
`ln_pool_sumsq`: one CAS on `ln_eqwork_active` reserves the team including the
caller, each worker publishes its own slot with release, and the caller acquires
after joining. The `W = 1` arm runs that same kernel inline with no team, so both
measured arms execute one compiled loop. `ln_eqwork_status` is thread-local
(`_Thread_local`, `thread_local` under C++) and is written only by the calling
thread (`ln_pool_eqwork` and `ln_eqwork_refuse`), never by a worker; every
success path sets it to 0 explicitly, a refusal publishes its reason code on the
caller's thread and returns the sentinel 0, and it is read back by
`ln_pool_eqwork_status(uint64_t ignored)`, whose argument the C entry discards.
A nested refusal on a worker thread therefore cannot overwrite the outer
caller's code. No worker receives a `lean_object*`, a shared mutable heap object
or a borrowed buffer, so the future-buffer precondition above is still not
exercised.

## Compiler CLI driver

### Initializer execution for frontend elaboration

`LeanNative/Driver/Main.lean`, 492 lines

- **Does:** Parses CLI commands (`lint`, `self-test`, `backend-plan`, `fast-check`, `emit-llvm`,
  `build-exe`, `optimize`, `census`) and invokes `unsafe Lean.enableInitializersExecution`
  immediately before running `Lean.Elab.runFrontend` on user `.lean` modules (again before each
  Wave 1 row program and the native `Nat` countdown regression in `self-test`, because every
  `importModules` clears the flag).
- **Trusted:** `Lean.enableInitializersExecution` is Lean 4's standard driver hook enabling builtin
  parser/elaborator initializers when hosting `Lean.Elab.runFrontend` inside a standalone CLI binary.
  Pure compilation passes (`LCNFIngest`, `InlineCases`, `CopyForward`, `UnboxScalarTuple`,
  `PerceusReuse`, `WordPeephole`, `NatCountdownSpec`, `LLVMLower`, `VeIRValidator`, `FastCheck`,
  `Lint`) do not use `unsafe` or `partial`.
- **Not tested:** Elaborating untrusted third-party metaprograms that execute arbitrary `IO` inside
  `initialize` blocks during compilation.

### Nullary constant reads and project FFI calls

`LeanNative/IR/LCNFIngest.lean`, 823 lines\
`LeanNative/Driver/BuildExe.lean`, 1116 lines

- **Does:** A call to a nullary non-extern constant becomes a call to `__lnir_const_<sym>`, and
  `BuildExe.constReadWrappers` appends `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <expr>; }`
  to `stock.c` for each constant a native declaration reads. An `@[extern]` declared outside the
  toolchain (`Init`/`Std`/`Lean`/`Lake`) is called directly by its C name. `BuildExe.withImportedOlean`
  also invokes `unsafe Lean.enableInitializersExecution` before `Lean.importModules` when hydrating
  impure LCNF from pre-elaborated `.olean` artifacts (`--from-olean` / `LEAN_NATIVE_USE_PREBUILT_OLEAN=1`).
- **Trusted:**
  - `<expr>` is the expression `EmitC.emitLeanFunReference` emits for the constant: the
    `const lean_object*` of a simple ground value, `lean_<ty>_once(&sym, &sym_once, _init_sym)` for a
    closed term, and the global `sym` (set by the module initializer) otherwise.
  - A project FFI function's C signature is its impure signature with erased and world parameters
    dropped, as in the call `EmitC` emits.
- **Not tested:** Executing project FFI calls (`lean-sys`, `lean-ui`): `build-exe` does not link
  project C libraries, so those calls are exercised only by the coverage census.

### Generated kernels of the automatic algorithm rewrites

`LeanNative/Rewrite/Kernel.lean`, 34 lines\
`LeanNative/Rewrite/Emit.lean`, 84 lines\
`LeanNative/Rewrite/Sym.lean`, 222 lines\
`LeanNative/Rewrite/KeystreamRule.lean`, 180 lines\
`LeanNative/Rewrite/ContractRule.lean`, 95 lines\
`runtime/ln_kernel.h`, 106 lines\
`runtime/ln_divisors.h`, 48 lines\
`runtime/ln_max_subarray.h`, 87 lines\
`runtime/ln_contract.h`, 99 lines\
`runtime/ln_gpu.h`, 52 lines\
`runtime/ln_contract.cu`, 36 lines

- **Does:** With `--enable-dataflow`, `build-exe` replaces a definition by a faster one when the
  kernel accepts `original = optimized`. Every rule
  ends in a kernel: a Lean definition (`smallDivisors`, `Keystream.xorBytes`, `MaxSubarray.best`,
  `Contract.contract`) marked `@[extern]`, whose compiled code is the C printed or included here,
  built for the host CPU with SIMD and a thread pool. `Contract.contract` also has a CUDA version,
  built by `nvcc` when `build-exe` finds it.
- **Trusted:**
  - Each C or CUDA kernel computes its Lean definition. The definitions are proved equal to the
    user's program, and the way the C splits the work is justified by `Keystream.wordsLanes_eq`,
    `MaxSubarray.seg_cat`/`join_seg` and `Contract.entry_split`, but no theorem relates the C text
    to them. The divisor kernel tests divisibility with double
    division below 2^53, by the argument in `runtime/ln_divisors.h`. `MaxSubarray` kernels use 32-bit lanes after checking that every element of the block
    is below 2^19 in magnitude, and 64-bit sums otherwise.
  - The kernels read boxed scalars straight from `lean_array_object`, write in place only when the
    message is exclusive, and publish work through C11 atomics and POSIX threads.
  - For GPU kernels: `nvcc`, the NVIDIA driver and `libcuda.so.1` (opened with `dlopen`), the GPU,
    and its coherent access to host memory. The GPU is used only when the driver reports that it
    uses the host page tables; any driver error falls back to the CPU kernel.
  - `partial` functions in the rule files only search for a rewrite. A wrong result is rejected by
    the kernel and the program is compiled as written.
- **Not tested:** x86-64 hosts, GPUs other than the GB10, several GPUs, and arrays near the 2^30
  and 2^31 size limits. `scripts/check_rewrites.py` compares optimized and ordinary binaries on 23
  sizes and checks that four broken kernels are caught.

### Fail-closed extern ingestion regression

`LeanNative/Tests/Wave1CoverageTests.lean`, 194 lines

- **Does:** Declares real `@[extern c inline "…"]`, `@[extern "…"]` and `@[extern inline "…"]`
  probes and asserts at elaboration time that `calleeInfo?` rejects the `c`-backend `inline` and
  `adhoc` entries core's `EmitC` cannot mirror, while `standard`, `opaque` and `none` still lower.
- **Trusted:** The `extern` markers are test fixtures only; no probe is called at runtime.
- **Not tested:** An `@[extern]` (adhoc) declaration in a C-compiled module, which core's own
  `EmitC` refuses to emit (`failed to emit extern application`); the adhoc entry is installed on a
  real declaration with `Lean.externAttr.setParam` and the environment is restored afterwards.

### Cone-audit rejection fixture

`LeanNative/Tests/AxiomConeTests.lean`, 235 lines

- **Does:** Declares a local `axiom coneProbeAxiom` and asserts at elaboration time that
  `auditCone` rejects a theorem reaching it through an instance and an auxiliary definition, and an
  inductive reaching it through its constructor list. A regression smoke test also checks that the
  walk reaches it from the inductive's recursor; this does not isolate the `recInfo.all` edge,
  because the recursor's type already names the inductive.
- **Trusted:** The axiom is a test fixture only. It is not in `pureKernelTheorems`,
  and no shipped or registered declaration depends on it.
- **Not tested:** Nothing beyond the probes above; the fixture is not imported by
  `LeanNative` or `LeanNativeProofs`.

## Not trusted

`benchmarks/G10Pool.lean`, 114 lines

Standalone WL-PAR-SUMSQ pool benchmark fixture compiled by `benchmarks/g10_pool_scaling.py`
through `lean-native build-exe --backend=hybrid`. Declares `@[extern "ln_pool_sumsq"]` to
invoke the Stage C1 bounded pthread pool in `runtime/lean_native_rt.c` and uses `partial`
for its CLI shot loop. Neither the compiler nor any kernel proof imports or relies on this
fixture; outputs are checked against an independent Python digest oracle.

`benchmarks/G10EqWork.lean`, 158 lines

Standalone WL-PAR-MIXSUM equal-work pool benchmark fixture compiled by
`benchmarks/g10_eqwork_scaling.py` through `lean-native build-exe --backend=hybrid`.
Declares `@[extern "ln_pool_eqwork"]` and `@[extern "ln_pool_eqwork_status"]` to
invoke the Stage C2 equal-work pool in `runtime/lean_native_rt.c`, and uses `partial`
for its CLI shot loop. The status extern passes one `UInt64` argument that the
C entry declares and discards, so the call site cannot be constant-folded.
The CLI takes exactly `<mode> <n> <workers> <shots>` and refuses a missing,
malformed, zero or oversized argument instead of defaulting it.
Neither the compiler nor any kernel proof imports or relies on this fixture; its
digests are checked against an independent Python oracle and against its own
pure-Lean `ref` fold.

`benchmarks/g10_progressive.c`, 117 lines

Standalone OpenMP benchmark compiled by `benchmarks/g10_progressive_bench.py`.
Only the measurements rely on GCC, OpenMP and the host clock. The driver checks
native results against serial computations and a Lean affine fixture.

`runtime/lean_native_par_rt.c`, 81 lines

Standalone G10 measurement driver, compiled only by `benchmarks/g10_scaling.py`.
It is not linked into the compiler or its generated executables. Neither the kernel
proofs nor compiler correctness rely on this driver. Its results depend on the host
C compiler, POSIX threads and clock, and are checked against an independent oracle.

Checked directly in the pure Lean 4 kernel (`only [propext, Classical.choice, Quot.sound]`):
- `OmniEval` meta-theory (`OmniEval.mono`, `OmniEval.nonempty`, `OmniEval.conj`),
- Observational value-tree refinement (`RefinesOn.refl`, `RefinesOn.trans`, zero-rollback
  `RefinesOn.guard_intro`, `RefinesOn.guard_intro_general`),
- Two-Mode Equivalence meta-theorems (`refines_of_disposable_spec`, `equiv_of_disposable_spec`,
  `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`),
- Pass & mutant theorems (`inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`,
  `unbox_box_roundtrip_i32`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`,
  `aliasedReuseMutant_not_refines`),
- `VeIRValidator ↔ LLVMAst` agreement and poison mutant refutation (`veir64_add_agrees_llvmAst`,
  `veir64_xor_agrees_llvmAst`, `veir_unmaskedShiftMutant_not_refines`),
- Lossless `LLVMAst` pretty-printer/parser inversion (`ppModule_roundtrip`,
  `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`),
- Closed `RuntimeAbi` registry uniqueness and fail-closed validation (`allRuntimeShimAbis_noDup`,
  `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_bad_arity_and_ret`),
- Interprocedural `ObjPipe` `ByteMem` (`HeapMemS`) simulation across internal scalar DAG callees and
  parsed `<lean/lean.h>` core runtime shim LLVM IR (`pipeline_lower_sim_fn_obj_calls_mem`,
  `sipRoundV1Boxed_pipeline_bytemem_correct`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`,
  `coreRuntimeShimsLL_parses`, `unmaskedExclusiveMutantLL_parses`,
  `rt_llvm_box_unbox_uint32_roundtrip`, `rt_llvm_box_unbox_uint64_roundtrip`,
  `rt_llvm_is_exclusive_obj_tagged_scalar_safe`, `rt_llvm_is_exclusive_obj_heap_rc`,
  `rt_llvm_ctor_set_get_uint64_roundtrip`, `rt_llvm_ctor_set_get_uint64_offset_roundtrip`,
  `rt_llvm_is_exclusive_unmasked_mutant_refuted`),
- Two-sided mutant refutation (`forcedTrueGuardMutant_not_refines`),
- External formal bisimulation bridges (`verification/lean-mlir-bridge` against `opencompl/lean-mlir`,
  `verification/lnsym-bridge` against `leanprover/LNSym`, and `verification/sail-riscv-bridge`
  against `opencompl/sail-riscv-lean`).
