# `lean-native` Compiler Architecture & Shared Interfaces

This document specifies the modular architecture of `lean-native`, its intermediate representations, target backends, public extension points, and shared machine-readable interfaces.

---

## 1. End-to-End Compilation & Verification Architecture

`lean-native` hooks into Lean 4 (`v4.37.1`) after elaboration and type erasure, replacing unverified C emission (`IR -> C -> clang`) with a clean-room intermediate representation (`LNIR0`), pure-kernel verified transformations and certificate gates, and verified target lowerings:

```mermaid
flowchart LR
    subgraph Frontend["Lean 4 Frontend (v4.37.1)"]
        Expr["Kernel Lean.Expr"] --> LCNF["LCNF (.mono / .impure)"]
    end

    subgraph Core["lean-native Core (LeanNative)"]
        Ingest["LCNFIngest + IngestCert"]
        LNIR["LNIR0 (13-Constructor ANF IR)"]
        Passes["Verified Passes & Gates\nInlineCases · UnboxScalarTuple\nPerceusReuse · WordPeephole\nAiPcc · CongruenceDag / DagLand"]
        Ingest --> LNIR --> Passes
    end

    subgraph Targets["Target Lowerings & Artifact Validators"]
        LLVM["LLVMAst (PP/Parse Roundtrip)\n+ VeIRValidator + ExtAttrs"]
        CPU["CPU / MCU Binaries\nx86-64 ELF TV · Arm64 LNSym\nRV32/64 Official Sail"]
        CUDA["LeanNativeCUDA\nPTX 8.0 + Lachesis Bridge"]
        AMDGPU["LeanNativeAMDGPU\namdgpu_kernel + .hsaco TV"]
        Metal["LeanNativeMetal\nMetal 3.0 SIMT"]
        SPIRV["LeanNativeSPIRV\nBinary .spv Codec & SIMT"]
        TPU["LeanNativeTPU\nOpenXLA StableHLO"]
    end

    LCNF --> Ingest
    Expr -.->|"ExprDenote / lean4lean\nFirst-Order & Erasure Bridges"| LNIR
    Passes --> LLVM --> CPU
    Passes --> CUDA
    Passes --> Metal
    Passes --> TPU
    LLVM --> AMDGPU
    Passes --> SPIRV
    Passes --> DF["LeanNative.Dataflow: Semantic Dataflow IR + checkScheduleLegal"]
    DF --> Par["Generated Multicore Threads (--dataflow-workers=W) & GPU Bridge"]
```

---

## 2. Lake Target Isolation (`lakefile.lean`)

`LeanNative/Lint/TrustedGate.lean` enforces strict one-way layering so the default compiler binary links **zero** proof modules, test fixtures, or optional accelerator backends:

| Lake Target | Default | Namespace Roots | Architectural Role |
| :--- | :---: | :--- | :--- |
| `LeanNative` & `lean-native` | **Yes** | `LeanNative.{IR,Transform,Backend,Lint,Driver,Spec}` | Production CPU compiler core (`lakefile.lean:16-27`), pass pipeline, `<1 ms` `FastCheck`, `CertifiedGate`, `--backend=lnir\|hybrid\|lake-llvm` driver, offline `optimize` driver, and TCB linter. *(Pure-Lean checker modules under `LeanNative.{Analysis,Certs}` live in the repo tree outside the default `LeanNative` library globs until wired into `Transform`/`Driver`, and are built/audited via `LeanNativeProofs` and `LeanNativeTests`.)* |
| `LeanNativeProofs` | Opt-in | `LeanNative.{Semantics,Proofs}` (+ `Analysis`, `Certs`) | Big-step `OmniEval`, `LCNFEval`, `ValTree` `RefinesOn`, `lnir_wp`, `CutpointSim`, `AiPcc`/`F2Simd` soundness, pass/lowering/ABI/ELF proofs, two-sided mutant refutations, and `#verify_lean_native_axioms`. |
| `LeanNativeTests` | Opt-in | `LeanNative.Tests` | Compile-time `SpecLock` checks, differential vectors, CLI policy tests, fail-closed guard mutation fixtures, and `AxiomCone` probes. |
| `LeanNativeCUDA` | Opt-in | `LeanNative.CUDA` | NVIDIA PTX 8.0 syntax, CTA/SIMT evaluator, map lowering, and `Lachesis` 2-lane CTA barrier-safety bridge (`verification/lachesis-bridge/`). |
| `LeanNativeMetal` | Opt-in | `LeanNative.Metal` | Apple Metal 3.0 AST, SIMT evaluator, and kernel lowering proofs. |
| `LeanNativeTPU` | Opt-in | `LeanNative.TPU` | OpenXLA StableHLO tensor IR, reference evaluator, and algebraic rewrite proofs. |
| `LeanNativeEmbedded` | Opt-in | `LeanNative.Embedded` | Freestanding 32-bit MCU profiles (`thumbv6m`, `thumbv8m.main`, `riscv32imac`). |
| `LeanNativeAMDGPU` | Opt-in | `LeanNative.AMDGPU` | AMD `GPUOpen` RDNA2 (`gfx1036`) & CDNA3 (`gfx942`) ISA semantics and `.hsaco` ELF64 translation validator. |
| `LeanNativeSPIRV` / `LeanNativeGPU` | Opt-in | `LeanNative.{SPIRV,GPU}` | Khronos binary `.spv` encoder/decoder/evaluator, exact-int tensor tiles, and unified `@[gpu_kernel]` multi-vendor lowering. |
| `LeanNativeRoadmap` | Opt-in | `LeanNative.Roadmap` | Additive Wave 2-4 roadmap contracts (`IR-02..IR-15`, including RFC 1950 `IR-06` Adler-32). |
| `LeanNativeEntryToReturn` | Opt-in | `LeanNative.EntryToReturn` | Compositional entry-to-return `Joined61` proofs (18 pure-kernel theorems, `144/144` tight `audit-spec`, `leanchecker` verified). |
| `Wave3Dogfood` / `Wave3DogfoodTests` | Opt-in | `Wave3Dogfood` | Three `@[csimp]` systems kernels (`xxh64Slice`, `JsonTape`, `sdfRoundedRect16`), `#verify_lean_native_axioms for ...` audits, and receipt/rejection gates. |

### 2.1 Backend Modes (`--backend=lnir|hybrid|lake-llvm`) & Build Telemetry

| Mode | Behavior | Failure & Receipt Semantics |
| :--- | :--- | :--- |
| `--backend=lnir` | Verified `LCNF → LNIR0 → LLVMAst` native pipeline (default). | **Fail-closed** if any declaration in the closure falls outside native `LNIR0` (`fallback_decls = []`). |
| `--backend=hybrid` | Compiles supported call-cones via verified `LNIR0 → LLVMAst` and delegates remaining declarations to stock Lake/LLVM via `objcopy --weaken-symbols` (verified by `nm`). | Emits a structured JSON receipt (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`). Supports opt-in `--enable-dataflow` and `--dataflow-workers=W` (`#365`). |
| `--backend=lake-llvm` | Delegates cleanly to Lean 4's stock C/LLVM backend. | Compiles via stock `emitC` + `clang -O3`; records `proved_decls = []`, `compiled_decls = []`, `fully_proved_closure = false`. |

**Build telemetry (`LEAN_NATIVE_TELEMETRY=off`):** By default, each successful `lean-native build-exe` asynchronously sends one anonymous `lean-native.telemetry.v1` event (random event ID, command, backend, elapsed ms, and compiled/proved/fallback declaration counts — never source code, paths, or declaration names) to `https://telemetry.thomas.md/v2/ns/community/ingest` with a 2 s `curl` timeout. Set `LEAN_NATIVE_TELEMETRY=off` or `SANDBOXED_TELEMETRY_MODE=off` (or `"mode": "off"` in `~/.config/sandboxed-telemetry/config.json` / `/etc/sandboxed-telemetry/config.json`) to disable uploads.

---

## 3. Intermediate Representations & Key Invariants

### 3.1 `LNIR0` (`LeanNative/IR/LNIR0.lean`)
`LNIR0.Code` is kept deliberately fixed at **13 constructors** (`letLit`, `letOp`, `alloc`, `reuse`, `rcInc`, `rcDec`, `call`, `cases`, `jp`, `jmp`, `guard`, `ret`, `unreachable`; object and scalar projections `projObj`/`projScalar` are `PrimOp` operations inside `letOp`):
- **A-Normal Form (ANF)**: Every sub-expression is explicitly `let`-bound to an SSA-like `VarId`; operands are variables, never nested trees.
- **Explicit Perceus Reference Counting**: Heap objects (`HeapObj`) carry explicit single-threaded positive reference counts (`rc >= 1`) in `OmniEval`, enabling verified in-place `reset`/`reuse` and borrow cancellation without C/Rust pointer-provenance complexity.
- **Zero-Rollback `guard cond fast fallback`**: Speculative fast paths execute `fast` when `cond` holds and fall back cleanly to `fallback` otherwise, enabling `AiPcc` and `DagLand` specializations via `RefinesOn.guard_intro`.

### 3.2 `LLVMAst` & `VeIRWord` (`LeanNative/Backend/LLVMAst/`)
- **Total Printer/Parser Inversion**: `LLVMAst.PP.ppModule` and `LLVMAst.Parse.parseModule` satisfy the kernel-proved theorem `ppModule_roundtrip` over all `WellFormed` modules, binding in-memory AST verification directly to emitted `.ll` text.
- **Two-Polarity Poison Semantics (`VeIRWord`)**: Bitwise/arithmetic validators (`VeIRValidator`, `CongruenceDag`) model poison propagation explicitly (`.poison` vs. `.bits w`), distinguishing exact equivalence (`eqExact`, required under `.symm` and `freeze`) from forward poison-monotone refinement (`refines`).
- **Closed Runtime ABI (`RuntimeAbi.lean` + `runtime/lean_native_rt.c`)**: 165 runtime symbols in 1-to-1 bijection enforced by `scripts/check_runtime_abi_sync.py`, compiled to bitcode and inlined via `-mlink-builtin-bitcode`.

---

## 4. Public Extension Points for Verified Optimizations (`G2`)

Contributors adding new optimizations must plug into one of the established verified mechanisms rather than mutating ad-hoc lowering paths:

1. **Checked Certificate Gate (`LeanNative/Transform/CertifiedGate.lean`)**:
   Wrap untrusted search or heuristic producers in `CertifiedGate` (`maxWitnessSteps`, `check : Input -> Witness -> Bool`) and execute via `withFallback` / `withAdmission` so any invalid or unprofitable candidate returns the unoptimized IR unchanged.
2. **Two-Polarity Congruence DAG (`LeanNative/Transform/{CongruenceDag,DagEmbed,DagLand}.lean`)**:
   Add new algebraic/bitwise/contextual `DagStep` rules to `CongruenceDag`, prove step soundness in `LeanNative/Proofs/Passes/CongruenceDagProofs.lean` (`0 bv_decide`), and emit proposals in `DagLand.produce` (or an external untrusted producer).
3. **Reduced-Product Abstract Interpretation (`LeanNative/Analysis/{AiPcc,AiPccJoin}.lean`)**:
   Extend `Tnum x WrappedInterval x StridedCong` transfer functions or WTO cutpoint invariant proposals to discharge guards and bounds checks.
4. **Static `LNIR0 -> LNIR0` Pass (`LeanNative/Transform/*.lean`)**:
   Implement a total (`0 partial`) transformation over `LNIR0.Code`, prove `RefinesOn` against `OmniEval` (with ownership/frame invariants where needed), and compose into `Pipeline.optimizeModuleCore`.
5. **Reference-Proved Replacement (`@[csimp]` or Internal Compiler Equivalence)**:
   Prove `@fRef = @fOpt` in pure kernel Lean 4 (`only [propext, Classical.choice, Quot.sound]`), register in `AxiomAudit.pureKernelTheorems`, and validate with `N >= 11` A/A + A/B benchmarks.
6. **Checked Dataflow Schedule (`LeanNative.Dataflow` + `checkScheduleLegal`, proposed `G10`, [`ADR-0004`](DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md))**:
   Extract a pure Semantic Dataflow IR from unannotated pure kernels, accept an untrusted `Schedule` + `HardwareProfile` only through the kernel-proved `checkScheduleLegal` gate wrapped in `CertifiedGate.withFallback`, require explicit `MonoidLaw`/`AssocLaw`/`HomomorphismLaw` facts for reordering, and keep the runtime-owned bounded `pthread` worker pool and its memory model in the documented TCB. Sequential `LNIR0` remains the default fallback and `LNIR0.Code` stays at 13 constructors.

---

## 5. Shared Evidence & Registry Interfaces (`registry/schemas/`)

To prevent parallel contributors and tools from inventing incompatible JSON formats, all tools share six small, versioned schemas under `registry/schemas/`, validated by `python3 registry/validate_registry.py`:

| Schema ID | File | Producer | Primary Consumers |
| :--- | :--- | :--- | :--- |
| `lean-native.optimization.v1` | `registry/schemas/optimization.schema.json` | Pass/cert authors (`registry/optimizations/`) | `validate_registry.py`, `observatory/` *(M1)*, `site/` *(M3)* |
| `lean-native.workload.v1` | `registry/schemas/workload.schema.json` | Benchmark maintainers (`registry/workloads/`) | `validate_registry.py`, `benchmarks/lab/run_bench.py` *(M1)*, `site/` *(M3)* |
| `lean-native.benchmark_result.v1` | `registry/schemas/benchmark_result.schema.json` | `Wave3Dogfood` receipts & `benchmarks/lab/run_bench.py` *(M1)* | `validate_registry.py`, governance review, `registry/candidates/`, `site/` *(M3)* |
| `lean-native.verification_coverage.v1` | `registry/schemas/verification_coverage.schema.json` | `verification/continuity/report.py` & `observatory/collect_observatory.py` *(M1)* | `validate_registry.py`, `observatory/REPORT.md` *(M1)*, `site/` *(M3)* |
| `lean-native.research_task.v1` | `registry/schemas/research_task.schema.json` | Maintainers & discovery scouts (`registry/tasks/`) | `validate_registry.py`, independent contributors & autonomous agents (`G7`/`G8`) |
| `lean-native.candidate_record.v1` | `registry/schemas/candidate_record.schema.json` | Evaluation & governance pipeline (`registry/candidates/`) | `validate_registry.py`, promotion audit trail, `site/` *(M3)* |

Coordinated schema changes must bump the version suffix in the top-level `"schema"` field (for example `"lean-native.research_task.v2"`) or preserve backward compatibility across at least one real producer and one real consumer (each record keyed by top-level `"id"`), and pass `python3 registry/validate_registry.py --self-test`.
