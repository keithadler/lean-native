<p align="center">
  <img src="logo.svg" alt="lean-native" width="96" />
</p>

# `lean-native`

Formally verified optimizing compiler, automatic parallelization & schedule-synthesis engine, and autonomous optimization research platform for Lean 4 (`v4.36.0`).

> **In a world of infinite intelligence, the fastest programs will be written in pure mathematics.**
>
> **Compilers will discover parallelism, allocate it onto your hardware, and formally prove equivalence.**
>
> **Going lower-level is the wrong direction — write the mathematics in Lean 4.**

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <b>lean-native</b> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

## Why Pure Mathematics Wins

Low-level systems languages force humans and AI agents to manually tangle **what** a program computes with **how** it is laid out in memory, vectorized across SIMD lanes, partitioned across CPU threads or GPU warps, and synchronized. Doing so destroys the high-level algebraic structure a compiler needs to transform algorithms safely.

`lean-native` is an experimental Lean 4 optimizing compiler pursuing proof-directed execution synthesis, separating mathematical meaning from schedule discovery, certificate verification, and target lowering, while keeping demonstrated guarantees on `main` (`8d8d054`) strictly separated from isolated branches and draft PRs:

1. **You write pure mathematics in Lean 4** — using dependent types and user- or AI-proved algebraic laws (`MonoidLaw`, associativity, and `@[csimp]` equivalences). Downstream user projects may depend on libraries such as `Mathlib`, while `lean-native` itself stays lean-core + `lean-sys` only. *(Today on `main`, `Dataflow.extract` recognizes a single syntactic `UInt64` range-`foldl` shape, and the square/add range fold is wired into `Driver/BuildExe` behind the opt-in `--enable-dataflow` flag, off by default; general verified pre-erasure `Expr`/`Mono` extraction is open target [`LN-G10-01`](ROADMAP.md) / `TASK-G10-001`.)*
2. **Untrusted planners and AI search engines propose schedules and rewrites** (chunking, tree reductions, two-phase prefix scans, task DAGs, cache tiling, GPU grid launches, and e-graph/DAG rewrites) outside the Trusted Computing Base.
3. **Kernel-checked legality gates and separate benchmark profitability gates govern admission**: small, kernel-proved Lean 4 checkers (**2,449 pure-kernel theorems** in [`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean); `0 sorryAx`, `0 bv_decide`, `0 native_decide`, `0 Lean.trustCompiler`) decide semantic legality and fall back fail-closed (`CertifiedGate.withFallback`) whenever a certificate check returns `false`. Profitability is enforced separately by cost models and reproducible `N >= 11` interleaved A/A + A/B [`benchmarks/lab/`](docs/BENCHMARKING.md) gates (`ab_gain_permille >= 2 * aa_spread_permille`).
4. **Explicit per-target assurance boundaries across CPU, GPU, and standalone target models** (tracked across `10 targets x 8 distinctions` in [`observatory/REPORT.md`](observatory/REPORT.md)):
   - **Verified lowering + binary/ISA translation validation (`main`)**: `LLVMAst` (`1.161x` `@[csimp] ppModuleFast` + fail-closed `parseModule` roundtrip), `x86-64` / `Arm64` (`LNSym`) / `Sail RV32IMAC` ELF CFG translation validation, `AMDGPU` (`gfx1036` RDNA2 / `gfx942` CDNA3 `.hsaco` ELF64 TV), and `Binary SPIR-V 1.5` (`.spv` word codec, structured-CFG SIMT validator, and exact-int tensor tiles).
   - **Evaluator-level / weak-memory formal models (no binary TV on `main`)**: `CUDA PTX` (SIMT evaluator + `Lachesis` 2-lane CTA barrier-safety bridge; PTX-to-SASS binary TV unverified) and `Apple Metal` (MSL AST + universal SIMT evaluator proofs; `.metallib` binary TV unsupported).
   - **Standalone formal IR / target specifications (not yet wired to `LNIR0` lowering or `AxiomAudit` on `main`)**: `OpenXLA StableHLO (TPU)` standalone parser/evaluator and `LeanNativeEmbedded` freestanding 32-bit MCU target specifications (`thumbv6m`, `thumbv8m.main`, `riscv32imac`).

## Where `lean-native` Fits (`Lake` vs. `turbo-lean` vs. `lean-native`)

| Tool | Role | Analogy |
| :--- | :--- | :--- |
| **`lake`** | Lean 4's package manager and build system: reads `lakefile.lean`, resolves dependencies, and invokes `lean`. | `cargo` |
| **[`turbo-lean`](https://github.com/Th0rgal/turbo-lean)** | Parallel build orchestrator, portable `.tlpack` CAS cache, persistent Zygote proof server, and PR/spec gate on top of Lake projects *(not a codegen compiler)*. | `sccache` / Bazel + proof daemon |
| **`lean-native`** *(this repo)* | Optimizing **compiler backend**: compiles and optimizes elaborated Lean `LCNF` down to native CPU binaries or accelerator/MCU targets. | LLVM / GCC backend for Lean 4 |

- **Replaces codegen, not Lake or Lean's elaborator**: `lake` (or `turbo-lean`) and stock `lean` still handle dependencies, type-checking, and elaborating `.lean → LCNF`. `lean-native` replaces Lean's default codegen (`IR → C → clang`) with a verified pipeline (`LCNF → LNIR0 → LLVMAst → clang`) or accelerator/freestanding lowering.
- **Works with both plain `lake` and `turbo-lean`**: Completely standalone — invoke directly on a Lake project (`--backend=lnir|lake-llvm|hybrid`), or plug optionally into `turbo-lean` as an external worker.
- **No `lake` or `lean` compiler required at execution time**: Hosted native CPU executables run standalone without `lake` or the `lean` compiler toolchain (currently linking against Lean's shared runtime `libleanshared`), while freestanding MCU and GPU kernel artifacts (`.hsaco`, `.spv`, `.ptx`, `.metal`) carry zero Lean runtime dependency.

## Compilation Pipeline: `LCNF` → `LNIR0` → Targets

1. **What is `LCNF`, and who produces it?**
   `LCNF` (*Lean Compiler Normal Form*, `Lean.Compiler.LCNF`) is produced by the stock Lean 4 compiler (`lean`) after type-checking and erasing all proofs (`Prop`) and types. Every sub-expression is `let`-bound (A-Normal Form) and control flow is explicit (`cases`, join points `jp`/`jmp`). `lean-native` hooks in at `.impure` LCNF — right before Lean's stock C codegen, where boxing and reference counting are already explicit.
2. **Why `LNIR0` sits between `LCNF` and LLVM**:
   `lean-native` ingests `.impure` LCNF 1-to-1 (`0 partial`) into **`LNIR0`**, a clean-room 13-constructor ANF intermediate representation (`letLit`, `letOp`, `alloc`/`reuse`, `rcInc`/`rcDec`, `call`, `cases`, scoped `jp`/`jmp`, pre-mutation `guard cond fast refFallback`, `ret`, `unreachable`):
   - **Small, provable semantics**: Proving optimizations sound against `LNIR0`'s ~110-LOC big-step `OmniEval` semantics (`+ lnir_wp`) is vastly simpler than proving passes directly on raw LLVM IR.
   - **Optimize once, lower anywhere**: Passes and kernel-checked rewrite certificates optimize `LNIR0` once, then lower to verified `LLVMAst` (`clang` for CPU/DSP targets) or directly to opt-in accelerator and freestanding ASTs.

```mermaid
flowchart TD
    Src["Lean 4 Mathematics (.lean + user/AI-proved algebraic laws)"]
    Mono["Elaborated Expr & LCNF (.mono -> .impure; standalone PerceusCert proofs)"]
    DF["G10 Semantic Dataflow IR (LeanNative.Dataflow: map/reduce/scan/GEMM/DAG)"]
    Gate["Kernel Legality Checkers (checkScheduleLegal, CongruenceDag, AiPcc)"]
    LNIR["LNIR0 Core ANF IR (13 constructors, ~110-LOC OmniEval, 10-stage default pipeline)"]
    Par["Multicore CPU Chunks (standalone pthread/OpenMP receipts; BuildExe wiring in Wave v5)"]
    GPUBridge["Dataflow.GPUBridge VectorPlan (Metal universal proof + per-input CUDA/SPIR-V/AMDGPU TV)"]
    LLVM["Verified LLVMAst (ppModuleFast @[csimp] 1.161x + fail-closed parseModule roundtrip)"]
    ELF["CPU Binaries + ELF TV (x86-64, Arm64 LNSym, Sail RV32IMAC, MultiIsaCFGTV)"]
    Standalone["Standalone Opt-In Target Specs (OpenXLA StableHLO TPU, Freestanding 32-bit MCUs — no LNIR0 lowering yet)"]

    Src --> Mono
    Src -.->|"Syntactic UInt64 range-foldl slice today; verified extraction in Wave v5"| DF
    DF --> Gate
    Gate -.->|"Checked CPU schedule (standalone slice)"| Par
    Gate -.->|"Hand-built VectorPlan today; unified in Wave v5"| GPUBridge
    Gate -->|"Fail-closed fallback"| LNIR
    Mono -->|"1-to-1 LCNFIngest"| LNIR
    LNIR --> Gate
    LNIR --> LLVM -->|"clang / lld (+ libleanshared on hosted CPU)"| ELF
```

Key TCB invariants:
- **Line-locked [`TRUSTED.md`](TRUSTED.md)**: `lean-native lint` enforces `0 sorryAx`, `0 native_decide` (`0 ofReduceBool`), `0 Lean.trustCompiler`, `0` replacement `twins`, strict Core layering, and exact line counts for every file in [`TRUSTED.md`](TRUSTED.md).
- **In-kernel axiom audit**: [`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) (`#verify_lean_native_axioms`) audits transitive axioms via `Lean.collectAxioms`.
- **Plain idiomatic Lean 4**: `autoImplicit := false`, zero external specification-wrapper dependencies.

## Modular Lake Targets (`lakefile.lean`)

Building `lean-native` itself uses `turbo-lean` on top of Lake (or stock `lake`). Only the core compiler (`LeanNative` + `lean-native` CLI) is marked `@[default_target]`; the other 13 libraries are opt-in Lake targets (note: `LeanNative` currently pulls in 9 lightweight `GPU`/`SPIRV`/`CUDA`/`Metal` AST modules via `Dataflow.GPUBridge`, while skipping `LeanNativeProofs`, `LeanNativeTests`, `LeanNativeAMDGPU`, `LeanNativeTPU`, and `LeanNativeEmbedded` unless explicitly requested via `turbo-lean build LeanNativeAMDGPU`, etc.):

| Target | Default | Purpose |
| :--- | :---: | :--- |
| `LeanNative` & `lean-native` | **Yes** (`@[default_target]`) | Clean CPU compiler core (`LNIR0`, `LCNFIngest`, `LeanNative.Dataflow`, default passes, `CongruenceDag`/`DagLand`, `RuntimeAbi`, verified `LLVMLower` + `ppModuleFast`, `<1 ms` `FastCheck`, `twins`/`TRUSTED.md` linter, `--backend=lnir\|lake-llvm\|hybrid` linker). |
| `LeanNativeProofs` | Opt-in | `HeapAndPrim`, ~110-LOC `OmniEval`, `PerceusCert`, `Dataflow` schedule/tiling/GPU-bridge proofs, `MultiIsaCFGTV`, `LLVMAst` roundtrip & lowering proofs, two-sided mutants, and `#verify_lean_native_axioms` (2,449 pure-kernel theorems). |
| `LeanNativeTests` | Opt-in | Executable unit, `FastCheck`, `LLVMLower` roundtrip, 1-to-1 LCNF ingest, `Dataflow` spec-locks, `twins`, and line-locked `TRUSTED.md` regression suite. |
| `LeanNativeCUDA` | Opt-in | NVIDIA CUDA PTX 8.0 AST, SIMT/CTA-order evaluator, and `Lachesis` weak-memory barrier-safety bridge. |
| `LeanNativeAMDGPU` | Opt-in | AMD RDNA2 (`gfx1036`) & CDNA3 (`gfx942`) GPUOpen ISA semantics and `.hsaco` ELF64 translation validation. |
| `LeanNativeSPIRV` | Opt-in | Khronos Binary `SPIR-V 1.5` `.spv` word codec, structured-CFG SIMT evaluator, and validation gates. |
| `LeanNativeGPU` | Opt-in | Unified `@[gpu_kernel]` portable DSL and exact-integer Hopper/CDNA3 tensor-tile contracts across `CUDA`, `Metal`, `SPIR-V`, and `AMDGPU`. |
| `LeanNativeMetal` | Opt-in | Apple Metal 3.0 AST, SIMT/memory-model evaluator, and kernel proofs. |
| `LeanNativeTPU` | Opt-in | OpenXLA StableHLO tensor IR, evaluator, and algebraic proofs. |
| `LeanNativeEmbedded` | Opt-in | Freestanding 32-bit MCU target specifications (`thumbv6m`, `thumbv8m.main`, `riscv32imac`). |
| `LeanNativeRoadmap` | Opt-in (Tier-0 built) | Additive Wave 2-4 roadmap contracts (`IR-02..IR-15`, including RFC 1950 `IR-06` Adler-32). |
| `LeanNativeEntryToReturn` | Opt-in | Lane A compositional entry-to-return `Joined61` proofs (18 pure-kernel theorems, `audit-spec` 144/144 tight, `leanchecker` verified). |
| `Wave3Dogfood` | Opt-in | Three `@[csimp]` kernels, their axiom audits and the recorded receipt gate. |
| `Wave3DogfoodTests` | Opt-in | Rejection tests for the dogfood audits and receipt gate. |

## Backend Modes (`--backend=lnir|lake-llvm|hybrid`)

| Mode | Behavior | Failure & Receipt Semantics |
| :--- | :--- | :--- |
| `--backend=lnir` | Verified `LCNF → LNIR0 → LLVMAst` native pipeline (default). | **Fail-closed** if any declaration in the closure falls outside native `LNIR0` (`fallback_decls = []`). |
| `--backend=lake-llvm` | Delegates cleanly to Lean 4's stock C/LLVM backend. | Compiles via stock `emitC` + `clang -O3`; records `proved_decls = []`, `compiled_decls = []`, `fully_proved_closure = false`. |
| `--backend=hybrid` | Compiles supported call-cones via verified `LNIR0 → LLVMAst` and delegates remaining declarations to stock Lake/LLVM via `objcopy --weaken-symbols` (verified by `nm`). | Emits a structured JSON receipt (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`). |

## What Actually Runs, What Is Proved, What Is Assumed

This snapshot covers `main` at `8d8d054` (Lean `v4.36.0`), including the 26 non-CI PRs merged in `66fc9764..8d8d054` through #332, #330 and #331 (#333 is CI infrastructure). Benchmark numbers below belong to the revisions that were measured.

| Layer | What runs on `main` | What is proved or checked | What remains assumed / open |
| :--- | :--- | :--- | :--- |
| Kernel & IR audit | `2,449` `pureKernelTheorems` in `AxiomAudit.lean`; `LNIR0.Code` stays at `13` constructors | Registered roots: `0 sorryAx`, `0 bv_decide`, `0 native_decide`, `0 Lean.trustCompiler`. Separately, `18` opt-in `Joined61` theorems in `LeanNativeEntryToReturn`: `144/144` tight `audit-spec`, `leanchecker` verified | Lean kernel and elaborator, `AxiomCone` detection and imported-declaration opacity ([trust boundary](TRUSTED.md)) |
| Production `BuildExe` | The 10-stage default pipeline includes `CopyForward`, `FoldScalarInit` (#327), `ScalarJoinArgs` (#329) and guarded `NatCountdownSpec`. Only the fast arm gets `!llvm.loop.unroll.disable` (#331) | Fail-closed `IngestValidate.validateDecl` (#294), `LNIR0` lowering and `LLVMAst` roundtrip for admitted cones | Hybrid fallback uses stock `emitC`. Clang, linker, loader and Lean runtime ABI remain trusted |
| Dataflow & admission | Opt-in `--enable-dataflow` rewrites the square/add range fold (#309, #314, #319, #324). Four `AdmissionContract` clients: `runLoop`, `sumSquares`, `adler32` (#328) and `maxSegmentSum` (#332) | Checked candidate pairing and fallback; three linked native ELF differential demos: [IR-01](verification/demo_ir01_sum_squares.py), [IR-06](verification/demo_ir06_adler32.py), [IR-11](verification/demo_ir11_max_segment_sum.py). `--dataflow-workers=W` runs the square/add fold on W threads: [card](SPEC_CARDS/P1_PARALLEL_LOOPS.md), [demo](verification/demo_par_sum_squares.py) | Admission and linked tests do not establish full production lowering for the remaining `IR-02..IR-15` work |
| Runtime | Stage C1 square/add (#322) and C2 equal-work SplitMix64 (#330) pools are staged and reachable from tests, not enabled by default | `bounds_spec` (coverage and non-overlap) and `EqualWorkPool` proofs are kernel-checked outside `pureKernelTheorems` | POSIX threads and runtime ABI; production pool integration |
| Benchmarks & performance | `Wave3Dogfood` (#300), `AllocRcBench` (#297), `HotPoly` v2 (#321) and Stage C2 scaling harnesses | `CertifiedGate.withFallback` checks legality separately from profitability. Digest checks test correctness, not speed | `TASK-G1-005` and `TASK-G4-007` are now marked `done`; the measurements below do not establish a general speedup |
| Open drafts / blocked tracks | Draft #307 (Lean 4.37.1) is **not on main** | On that branch, `341/354` strict roots pull in `Classical.choice` via stock `Init/WF.lean` | The strict audit blocks migration |

### Benchmark evidence by revision

- **AllocRcBench (`TASK-G4-007`):** `l_stagePair`, `l_stageCell` and `l_stageFlag` each have `0` static `.alloc` sites on `main` (pinned by `AllocRcBenchTests`). On a quiet 2-vCPU `leanci:small` VM (AMD Ryzen 9 9950X) at `8d8d054a`, the single-shot `runs = 11` gate recorded `24.052 ms` ref vs `14.802 ms` opt (`ab_gain_permille = 384`, `1.62x`), `aa_spread_permille = 2`, `certified_cone_count = 4/4` with `certs_emitted = true`, `beats_control_2x = true`, `error_count = 0` and `36/36` exact digests: `gate_passed = true`. Separate compile wall was `0.54 s` (ref) vs `0.93 s` (opt) and median executable RSS `24,692 KB` (ref) vs `24,636 KB` (opt); those separate builds ran at the driver defaults (`-O3`, LTO off) because the `--opt=`/`--lto=` equals forms were not parsed, so the ns-resolution `optimize` gate figures above are the precise runtime comparison. The earlier single-shot 8-vCPU `boat:large` run at `6ccff766` is preserved as a noisy-host negative: `53.12 ms` ref vs `39.23 ms` opt (`+26.1%` A/B speedup), and with `aa_spread = 131` the gain of 261 permille missed the required 262 by 1 permille, so `gate_passed = false`.
- **HotPoly v2:** At `aaf522f8`, a 4-vCPU lean.ci VM on AMD Ryzen 9 9950X at `-O2 --lto=off` recorded `1.137 ms` ref vs `1.231 ms` opt (`ab_gain_permille = 0`), `gate_passed = false`. Clang 23 unrolled the loop 4x and `LoopStrengthReduce` added induction work (`13/12`). #331 fixed that regression by disabling unrolling only on the scalar fast-arm latch. On a quiet 2-vCPU `leanci:small` VM at `8d8d054a`, the single-shot `runs = 11` steady-state run recorded `1.139 ms` ref vs `1.133 ms` opt (`ab_gain_permille = 5`, `aa_spread_permille = 0`, `digests_matched = true`, `error_count = 0`): `gate_passed = true`, confirming that #331 eliminated the `8.27%` (`82.7` permille) Zen 5 regression. The earlier negative result is preserved as evidence; the passing margin is small (about `6.6 us` per run) and the fix is not a profitability pass.
- **Registry closures:** `TASK-G1-005` is marked `done` (PR #300, `c20b2098`, integrated `Wave3Dogfood` into `AxiomAudit` with passing `N >= 11` receipts and `0` `TRUSTED.md` changes) and `TASK-G4-007` is marked `done` on the quiet `leanci:small` `AllocRcBench` gate receipt above.
- **Stage C2 `WL-PAR-SUMSQ` (#323):** All `64/64` digests matched, but Clang `-O3` reduced the worker loop to a closed form (`equal_work_loop_scaling = false`).
- **Stage C2 `WL-PAR-MIXSUM` (#330):** The equal-work SplitMix64 run at `dd671fa` on a 16-vCPU Boat VM (`box-node-eb28aa4cc0eae889`) passed Gate A (disassembly), Gate B (`ratio = 0.9908`) and Gate C (`2,816/2,816` exact digests). Speedup was `9.65x` at `W = 16`, but `1.695x` at `W = 2`. Derived Gate D: **FAIL**, short of `1.70x` by `0.0047x` before rounding.

Reproduce a machine-readable JSON + Markdown evidence report from any pinned revision (without modifying the repo):

```bash
python3 verification/evidence_report.py --repo . --rev HEAD --out-dir /tmp/ln-evidence
```

The IR-01 unchanged `sumSquares` path is a separate untimed linked-execution check, not part of that read-only report, and it does not close the IR-01 exit test in PLAN. `verification/demo_ir01_sum_squares.py` builds the same Lean file with production `build-exe --backend=hybrid` once with `--enable-dataflow` and once without it, then builds a cube negative control with the flag. At N = 4,194,304 both square binaries must print 6,148,905,895,144,194,048. The dataflow receipt must record `enable_dataflow: true` and `dataflow_rewritten >= 1`, including `l_sumSquares` in `compiled_decls`. The stock receipt must record `enable_dataflow: false` and `dataflow_rewritten: 0`. The cube receipt must record `dataflow_rewritten: 0` and `dataflow_fallback >= 1`, and its binary must still print the stock cube sum. Two further batteries run against the linked binaries. ELF symbol verification with `objdump -d` reads only the direct `call`/`jmp` targets of each symbol: it requires `l_sumSquares` in the dataflow binary to reference no `l_List_range`, `l_sumSquares` in the stock binary to still reference `l_List_range`, and `_lean_main` to call `l_sumSquares` in both. The checked rewrite (`squareBodyParam`) replaces the range `foldl` with a scalar loop that makes no runtime list calls, and `clang -O3` reduces that loop to a closed form in the linked binary; this observes which body was compiled and linked and is not a proof of the closed form. Four mutation controls run beside the clean binaries: three source controls built with the flag at N = 64 must refuse the rewrite and run the stock body (a range mutation `List.range (n.toNat + 1)`, a body mutation `acc + x * x + 1`, and a non-constant seed `n` instead of `0`, each recording `dataflow_rewritten: 0` and `dataflow_fallback >= 1` and printing 89,440 or 85,408), plus a same-run linked-byte control (`mutate-bytes`) that pins `l_sumSquares` bytes from the clean dataflow ELF and verifies a 1-byte flip is refused by the demo checker (not an independent golden pin or loader gate, and the mutant is not executed). `LeanNative/Proofs/Dataflow/CheckedSoundness.lean` proves facts about `tryCheckedDataflow` on one declaration, and `LeanNative/Proofs/Dataflow/WireSoundness.lean` proves facts about `wireCheckedDataflowModule`, `dataflowCandidates` / `mangleDeclName` lookup pairing, unsupported-plan fallback, admission pin-mutation refusal, and changed-byte stock dispatch. No theorem covers mangling collisions, the optimizer and LLVM codegen applied to the rewritten body, or linking.

```bash
python3 verification/demo_ir01_sum_squares.py
python3 verification/demo_ir01_sum_squares.py --self-test
python3 verification/evidence_report.py --self-test --repo . --rev HEAD --out-dir /tmp/ln-evidence
```

## Quickstart

Requires Lean `v4.36.0` (managed by `elan` via `lean-toolchain`), `clang` (>= 16) + `binutils` (`objcopy`, `nm`), and Python 3.11+.

```bash
# 1. Pre-warm local CAS & .lake/build from the rolling `turbo-lean-cache` Pre-Release, then build
turbo-lean cache pull
turbo-lean build
# (Stock fallback without turbo-lean: `LEAN_NUM_THREADS=2 lake build`)

# 2. Run mechanical TCB, TRUSTED.md line-lock, twins, and layering gates
./.lake/build/bin/lean-native lint

# 3. Run compiler self-tests, FastCheck filter, and verified LLVM emission
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check
./.lake/build/bin/lean-native emit-llvm

# 4. Run offline `lean-native optimize` (Wave 3 gate: FastCheck -> N >= 11 A/B benchmark -> @[csimp] + certs/).
#    First deletes the six previous-run artifacts (<Stem>Optimized.lean, certs/Certs/<Stem>Cert.lean,
#    certs/Certs.lean, certs/lakefile.lean, certs/lean-toolchain, certs/receipts.json); if any of them is a
#    directory or cannot be inspected, it fails without deleting any. It then fails with no receipts.json on
#    `--runs` < 11, ingestion failure, FastCheck refutation or a benchmark crash. Otherwise it writes a fresh
#    certs/receipts.json and emits certificates (exit 0) only when the benchmark wins (N >= 11, error_count = 0,
#    matching work units and digests, ab_gain_permille > 0 and >= 2 * aa_spread_permille); a gate failure
#    exits 1 with gate_reason in receipts.json, the expected outcome when the optimized build does not win.
./.lake/build/bin/lean-native optimize benchmarks/HotPolyBenchmark.lean --out-dir /tmp/lean-native-opt --runs 11 \
  || jq '{gate_passed, gate_reason, certified_cone_count}' /tmp/lean-native-opt/certs/receipts.json

# 5. Build formal proofs & test suite on demand
turbo-lean build LeanNativeProofs LeanNativeTests
# (Stock fallback: `LEAN_NUM_THREADS=2 lake build LeanNativeProofs LeanNativeTests`)

# 6. Build opt-in accelerator / embedded targets on demand
turbo-lean build LeanNativeCUDA LeanNativeAMDGPU LeanNativeSPIRV LeanNativeGPU LeanNativeMetal LeanNativeTPU LeanNativeEmbedded

# 7. Verify C runtime ABI, external ISA/IR bridges, Research Registry, Observatory, and Static Dashboard
python3 -B scripts/check_runtime_abi_sync.py
python3 -B scripts/check_lean_mlir_bridge_sync.py
python3 -B scripts/check_lnsym_bridge_sync.py
python3 -B scripts/check_sail_riscv_bridge_sync.py
python3 -B scripts/check_lachesis_bridge_sync.py
python3 -B scripts/check_amdgpu_isa_sync.py
python3 -B scripts/check_spirv_grammar_sync.py
python3 -B registry/validate_registry.py --check-index
python3 -B observatory/collect_observatory.py --check
python3 -B site/build_site.py --check
```

## Build telemetry

Set `LEAN_NATIVE_TELEMETRY=off` or `SANDBOXED_TELEMETRY_MODE=off` to disable uploads.
By default, each successful `lean-native build-exe` sends one anonymous
`lean-native.telemetry.v1` event to `https://telemetry.thomas.md/v2/ns/community/ingest`.
It includes a random event ID, command, backend, elapsed milliseconds and compiled,
proved and fallback declaration counts. Source code, paths and names stay local.
The CLI starts `curl` with a two-second timeout and exits without waiting for delivery.

The driver reads `~/.config/sandboxed-telemetry/config.json` first, then
`/etc/sandboxed-telemetry/config.json`. Each file can set `url` (base URL), `namespace`,
`token` and `mode` (`"off"` disables uploads). If neither file is available, it uses
`SANDBOXED_TELEMETRY_URL`, `SANDBOXED_TELEMETRY_NAMESPACE` and `SANDBOXED_TELEMETRY_TOKEN`.

## What is proven / what is trusted

The pipeline proofs start with an `LNIR0` declaration and end with execution of
the optimized, lowered function in the Lean `LLVMAst` interpreter. If the source
run terminates with postcondition `Q` under `OmniEval`, the interpreter returns
a value related to a source result satisfying `Q`, given sufficient fuel.
Diverging or stuck source runs carry no such guarantee.

Each theorem requires a successful fragment check, admissible ownership
(`pipeOwnAdm`), an observation-closed postcondition (`ObsClosed`), and matching
arguments. The external-call oracle must satisfy `ExtRename`, `ExtNorm`,
`ExtOwnSig` and `ExternDet`.

### Scalar code

- [`pipeline_lower_sim`](LeanNative/Proofs/Lowering/PipeLower.lean) covers selected
  declarations in a whole module. `pipeLowerOK` checks `pipeOwnOK` on the source,
  then `callModOK` and successful `lowerModuleFrag` on the optimized module.
  [`tCode`](LeanNative/Proofs/Lowering/LowerTree.lean) admits returns, word and
  unit literals, supported scalar operations, simple guards, word-literal cases
  without a default arm, and internal calls in a checked order.
- [`pipeline_lower_sim_fn` and `pipeline_lower_sim_decl`](LeanNative/Proofs/Lowering/PipeLowerDecl.lean)
  restrict lowering to the function's callee closure (`pipeLowerFnOK`) or an
  explicitly supplied closed subset (`pipeLowerDeclOK`). This lets a function
  qualify even when unrelated declarations fail the whole-module check.
  In both `callWit_end_to_end` and `declWit_end_to_end`, the lowered `f 3`
  returns `i64 6`.

### Boxed objects, heap memory and reference counting

[`pipeline_lower_sim_fn_obj` and `pipeline_lower_sim_fn_obj_mem`](LeanNative/Proofs/Lowering/ObjPipe.lean)
compose `optimizeModule_modRefinesOn_own` with `lowerModuleChecked` on one
declaration's optimized callee closure. `pipeLowerFnObjOK` requires a
straight-line optimized body with no remaining user calls. Supported operations
include projections, reference-count decrements and allocation.

The proofs assume a runtime oracle satisfying `ObjShims`, a well-formed heap
(`HInv`), matching byte memory (`HeapMemS`) and enough allocation space.
The first theorem runs `execFn` from initialized memory. The second runs the
entry block from any matching memory and relates the final heap to the final
memory. [`swz_end_to_end`](LeanNative/Proofs/Lowering/ObjWitness.lean) applies
the second theorem to JsonTape's `swarZeroByte___boxed` with the Lean runtime
model `rtOracleC`. The wrapper reads a boxed word, decrements its reference
count and returns a boxed mask marking the zero bytes.

### Ingest from impure LCNF

[`IngestCert`](LeanNative/Proofs/Ingest/IngestCert.lean) checks syntax.
`validateDecl` compares the ingest result with a second traversal of the input.
Alongside returns and reference-count operations, `normCode` handles supported
forms of literals and erased values (`.lit`, `.erased`), projections (`.oproj`,
`.uproj`, `.sproj`), `.isShared`, `.box`, `.unbox`, `.ctor`, applications
(`.fvar`, `.fap`), updates (`.oset`, `.uset`, `.sset`, `.setTag`), `.cases` and
join points (`.jp`, `.jmp`).

**Uniqueness and operational simulation.** If `lowerImpureDecl` produces `d` and
`validateDecl` accepts it, `ingest_validated_unique` proves that every declaration
accepted for the same input and settings equals `d`. [`IngestSoundFinal`](LeanNative/Proofs/Ingest/IngestSoundFinal.lean)
(`ingest_sound_final`) and [`IngestEmitContinuity`](LeanNative/Proofs/Continuity/IngestEmitContinuity.lean)
(`lcnf_pipeline_emit_llvm_sim_fn`, `inc64_lcnf_emitted_end_to_end`) compose operational
`LCNFEval` semantics directly with `OmniEval` and emitted `LLVMAst` execution on the
supported fragment, while [`ExprToLCNFContinuity`](LeanNative/Proofs/Continuity/ExprToLCNFContinuity.lean)
proves first-order kernel `Lean.Expr` (`ExprDenote`) to `x86-64` machine-byte continuity on
`SipRound`. Running `validateDecl` fail-closed on every production CLI invocation (`LN-G1-04` in [`ROADMAP.md`](ROADMAP.md)) landed on `main` in `#294`.

### Trust boundary

[`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) checks all registered main-package
theorems (`pureKernelTheorems`, `0 bv_decide`) — including the scalar pipeline theorems,
interprocedural `ObjInterproc` `ByteMem` theorems (`pipeline_lower_sim_fn_obj_calls_mem`,
`sipRoundV1Boxed_emitted_llvm_bytemem_correct` under `ObjShims oracle`), parsed `<lean/lean.h>`
core runtime shim proofs (`RuntimeShimLLVMProofs`), `ppModule_roundtrip`, `ingest_sound_final`,
and `x86-64` ELF translation-validation theorems — against the pure-kernel allowlist
(`propext`, `Classical.choice`, `Quot.sound`) plus a direct `ConstantInfo` cone audit
(`AxiomCone.auditCone`). Standalone external bridge packages (`verification/{lean-mlir,lnsym,sail-riscv,lachesis}-bridge/`)
define their own pure-kernel `#verify_*_bridge_axioms` audits (`RV32` Official Sail, `Arm64` `LNSym`,
`lean-mlir`, and `Lachesis` 2-lane CTA barrier safety), while Python sync/token/pin gates
(`scripts/check_*_bridge_sync.py`) enforce byte-identical slice/AST sync in `roadmap-conformance.yml`
and `tier1-bridges`. Deliberate negative test fixtures (such as `coneProbeAxiom` in
`LeanNativeTests`) are line-locked in [`TRUSTED.md`](TRUSTED.md) and isolated from `LeanNative`
and `LeanNativeProofs` by `TrustedGate` target layering.

The proofs rely on the Lean 4.36.0 kernel. Producing and running a native binary outside
ELF-validated cones also trusts the Lean front end on higher-order/polymorphic passes,
agreement between `LLVMAst.Eval` and `clang`/LLVM, the system linker, and the C runtime
and FFI implementations listed in [`TRUSTED.md`](TRUSTED.md). Floating-point behavior and
multithreaded negative-`m_rc` reference counting fall outside these guarantees.

## Program Documentation & Specification Cards

- [`ROADMAP.md`](ROADMAP.md) — Live dispatch board, active path reservations, and open contribution targets.
- [`docs/ROADMAP_V4.md`](docs/ROADMAP_V4.md) — v4 program architecture, workstreams (`G1`–`G10`), transition matrix, and milestones (`M0`–`M5`).
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — IR pipeline, Lake target isolation, extension points, and shared JSON schemas.
- [`docs/VERIFICATION.md`](docs/VERIFICATION.md) — Semantic contracts, 8-dimension hardware assurance matrix, and coverage denominators.
- [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md) — Reproducible `N >= 11` interleaved A/A + A/B benchmark laboratory methodology.
- [`docs/OPTIMIZATION_RESEARCH.md`](docs/OPTIMIZATION_RESEARCH.md) — Untrusted optimization discovery, candidate evaluation, and research registry lifecycle.
- [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md) — Playbook for external contributors and autonomous AI agents.
- [`docs/GOVERNANCE.md`](docs/GOVERNANCE.md) & [`docs/DECISIONS/`](docs/DECISIONS/) — Three-model independent review policy and Architecture Decision Records (`ADR-0004` defines Workstream `G10` verified semantic dataflow, schedule legality, and mixed sequential/parallel execution; Vertical Slices 1 & 2 landed in `#288` and `#289`, with compiler-driver `BuildExe` integration tracked in [`ROADMAP.md`](ROADMAP.md)).
- [`registry/INDEX.md`](registry/INDEX.md), [`observatory/REPORT.md`](observatory/REPORT.md) & [`site/README.md`](site/README.md) — Machine-validated optimization research registry (43 records), `10 targets x 8 distinctions` verification observatory, and offline zero-database HTML/SVG dashboard.
- [`TRUSTED.md`](TRUSTED.md) & [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) — Line-locked TCB manifest (`0 bv_decide`, checked by `lean-native lint`) and external bridge walkthrough.
- [`SPEC_CARDS/README.md`](SPEC_CARDS/README.md) — Human Specification Cards indexing epistemic boundaries (`Proved`, `Mutant-refuted`, `Unchecked / TCB`, `Outside scope`).

## The Verity Lean Stack

`lean-native` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** — an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`lfglabs-dev/lean-native`](https://github.com/lfglabs-dev/lean-native) *(this repo)* | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with `233/233` kernel-checked layout, damage, focus, glyph-atlas, and Shared Verified Widget Kit specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull && turbo-lean pr-verify
```

[Find available work, see who has claimed it, or request a maintainer decision.](CONTRIBUTING.md#start-here)

## License

MIT — see [`LICENSE`](LICENSE).
