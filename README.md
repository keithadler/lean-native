<p align="center">
  <img src="logo.svg" width="144" alt="lean-native" />
</p>

<h1 align="center">lean-native</h1>

<p align="center">
  <strong>Experimental formally verified optimizing compiler backend for Lean 4 (<code>v4.36.0</code>).</strong>
</p>

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a> ·
  <a href="https://veritylabs.dev/lean-native-benchmark"><b>Live Benchmarks</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <b>lean-native</b> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

> **In a world of infinite intelligence, the fastest programs will be written in pure mathematics.**
>
> **Compilers will discover parallelism, allocate it onto your hardware, and formally prove equivalence.**

`lean-native` compiles elaborated Lean 4 programs to native machine code without going through Lean's stock C backend. It hooks into `.impure` LCNF right after type-checking and proof erasure, translates declarations 1-to-1 into a 13-constructor A-Normal Form intermediate representation (`LNIR0`), runs kernel-checked optimization passes and fail-closed schedule gates, and emits verified LLVM IR (`LLVMAst → clang`) or opt-in GPU and embedded artifacts.

The goal is to reach hand-tuned SIMD, multicore, and GPU throughput from simple, high-level Lean 4 definitions, with a machine-checked proof for every transformation (`0 sorryAx`, `0 bv_decide`, `0 native_decide`, `0 Lean.trustCompiler`). It is not at expert-C speed across general programs yet; [Benchmarks](#benchmarks) and [What is proven, and what is not](#what-is-proven-and-what-is-not) spell out where `main` stands today.

> [!NOTE]
> `lean-native` is experimental and moves fast. Every guarantee and measurement below refers strictly to `main`; unmerged research branches and open optimization tracks are kept separate (see [`ROADMAP.md`](ROADMAP.md)).

## Benchmarks

<p align="center">
  <a href="https://veritylabs.dev/lean-native-benchmark">
    <img src="docs/assets/benchmark-race.svg" alt="native-benchmarks race: expr_trees on AMD Ryzen 9 9950X" width="100%" />
  </a>
</p>

[**`native-benchmarks`**](https://github.com/Th0rgal/native-benchmarks) ([interactive races](https://veritylabs.dev/lean-native-benchmark)) compares 13 small programs written the same naive way in **Lean 4, C, Rust, Zig, Rattle, and Python** against hand-tuned SIMD/multicore **Expert C** and **CUDA C** on an AMD Ryzen 9 9950X (`lean.ci`) and an NVIDIA DGX Spark (11 interleaved rounds, every output digest verified):

| Suite / Workload | Result on `main` | What it measures & how to reproduce |
| :--- | :--- | :--- |
| **`native-benchmarks`**: `expr_trees` (`n = 20`, 1 core) | **`52.5 ms`** (`4.3×` faster than naive C, `5.9×` faster than naive Rust; `6.2×` behind `8.49 ms` expert C) | 8-pass algebraic tree transformation; Perceus in-place reuse avoids naive `malloc`/`free` churn ([`RESULTS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/RESULTS.md)) |
| **`native-benchmarks`**: 13-program median (1 core) | **`~1.0×` stock Lean** · `4.2×` slower than naive C · `345×` behind expert SIMD C | Baseline gap before general algorithmic, SIMD, thread, and PTX passes land ([`GAPS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/GAPS.md) → issues [`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)) |
| **`lean-native optimize`**: `EqualArgsBenchmark` | **`6.1×` speedup** (`7.9 ms` vs `48.4 ms` baseline, 2/2 cones `@[csimp]`-certified) | Inlines and folds cones exceeding `clang -O2`'s inlining threshold (`lean-native optimize benchmarks/EqualArgsBenchmark.lean --runs 11`) |
| **`Wave3Dogfood`**: `@[csimp]` systems kernels | **`1.98×`** `xxh64Slice` · **`1.61×`** `sdfRoundedRect16` · **`1.38×`** `JsonTape` | Kernel-audited `@[csimp]` replacements with `N >= 11` interleaved A/A + A/B receipts (`lean --run benchmarks/Wave3Dogfood/Runner.lean`) |
| **`AllocRcBench`** & **`ppModuleFast`** | **`1.62×`** (`0` static `.alloc` sites) · **`1.16×`** LLVM printing (`-16.2%` peak RSS) | Perceus allocation elision and `@[csimp] ppModule_eq_fast` O(N) accumulator fusion ([`docs/BENCHMARKING.md`](docs/BENCHMARKING.md)) |

## Quick Start

Requires Lean `v4.36.0` (via `elan` and `lean-toolchain`), `clang` (>= 16), `binutils` (`objcopy`, `nm`), and Python 3.11+.

```bash
# 1. Hydrate from the rolling CAS pre-release and build the core compiler (fallback: LEAN_NUM_THREADS=2 lake build)
turbo-lean cache pull && turbo-lean build

# 2. Run TCB / line-lock linter, differential self-tests, and <1 ms FastCheck filter
./.lake/build/bin/lean-native lint
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check

# 3. Compile a Lean executable (--backend=lnir|hybrid|lake-llvm; optional checked multi-threading)
./.lake/build/bin/lean-native build-exe MyProg.lean --backend=hybrid --enable-dataflow --dataflow-workers=4

# 4. Run offline certified optimization (FastCheck -> N >= 11 A/A + A/B gate -> @[csimp] certs/)
./.lake/build/bin/lean-native optimize benchmarks/EqualArgsBenchmark.lean --out-dir /tmp/ln-opt --runs 11

# 5. Build the pure-kernel proof audit (2,449 theorems) and test suite on demand
turbo-lean build LeanNativeProofs LeanNativeTests
```

## How it works

```text
.lean ──lean──▶ .impure LCNF ──ingest──▶ LNIR0 ──checked passes & schedules──▶ LLVMAst ──clang──▶ native binary
       stock frontend           1-to-1     13-ctor ANF (~110-LOC OmniEval)     roundtrip          (or GPU / MCU)
```

- **Replaces codegen, not Lake or Lean's elaborator.** `lake` (or [`turbo-lean`](https://github.com/Th0rgal/turbo-lean)) and stock `lean` still resolve dependencies, type-check proofs, and elaborate `.lean → LCNF`. Hosted CPU binaries run standalone without `lake` or `lean` (linking `libleanshared`); GPU and MCU artifacts carry zero Lean runtime dependency.
- **Small `LNIR0` core and fail-closed gates.** `.impure` LCNF is ingested 1-to-1 (`0 partial`, checked on every CLI run by `IngestValidate.validateDecl`) into `LNIR0`. Untrusted planners and e-graphs propose rewrites and parallel schedules outside the TCB; kernel-proved checkers (`CertifiedGate.withFallback`, `CongruenceDag`, `AiPcc`, `checkScheduleLegal`, `threadsOk`) reject invalid candidates and fall back cleanly to sequential `LNIR0`.
- **Three backend modes.** `--backend=lnir` (default) requires pure native `LNIR0 → LLVMAst` closure (`fallback_decls = []`); `--backend=hybrid` compiles supported cones natively and delegates remaining declarations to stock codegen with a JSON receipt; `--backend=lake-llvm` runs stock `EmitC + clang -O3` as a control baseline.
- **Modular Lake targets.** The default build compiles only the clean CPU compiler core (`LeanNative` + `lean-native` CLI); proofs (`LeanNativeProofs`), tests (`LeanNativeTests`), and accelerator/embedded backends (`CUDA`, `AMDGPU`, `SPIR-V`, `GPU`, `Metal`, `TPU`, `Embedded`) are opt-in targets. Full details, receipt schemas, and telemetry flags (`LEAN_NATIVE_TELEMETRY=off`) live in [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md).

## What is proven, and what is not

[`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) (`#verify_lean_native_axioms`) audits **2,449 registered theorems** against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) plus a direct `ConstantInfo` cone walk, paired with two-sided mutant refutations (`turbo-lean audit-spec`):

- **LCNF ingest & continuity:** syntactic uniqueness and operational simulation (`IngestValidate.validateDecl`, `ingest_sound_final`, end-to-end `inc64` LCNF-to-LLVM emission, and first-order `Lean.Expr` to `x86-64` byte continuity on `SipRound`).
- **`LNIR0` passes, dataflow & threads:** `OmniEval` refinement (`optimizeModule_modRefinesOn_own`) across `InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`, `CongruenceDag`, and `AiPcc`; dataflow schedule legality (`checkedSound`); and generated thread lowering (`ThreadRules.markPar_sound`, `installPar_observes`, `threads_ok_checked`).
- **LLVM lowering & binary validation slices:** `LNIR0 → LLVMAst` scalar and straight-line boxed-object simulation (`pipeline_lower_sim_fn`, `ObjPipe`), lossless `LLVMAst` printer/parser inversion (`ppModuleFast_roundtrip`), ELF/binary translation-validation slices (`x86-64`, `Sail RV32IMAC`, `AMDGPU .hsaco`, `SPIR-V .spv`), and 2-lane CTA PTX barrier safety (`Lachesis`).

What this does **not** mean:

- **Theorem counts are hygiene inventory, not end-to-end coverage.** Stage percentages are never added or averaged. Live per-stage contracts, unresolved premises, and the `10 targets × 8 distinctions` hardware matrix are generated and checked in [`observatory/REPORT.md`](observatory/REPORT.md) and [`docs/VERIFICATION.md`](docs/VERIFICATION.md).
- **Trusted Computing Base ([`TRUSTED.md`](TRUSTED.md)):** Lean 4.36.0's kernel and general higher-order `Expr → LCNF` frontend passes, `clang`/LLVM and the system linker outside ELF-validated slice cones, `libleanshared` / C runtime shims / POSIX `pthreads`, and the OS/hardware remain trusted (`lean-native lint` line-locks every trusted file).
- **Outside proof scope today:** `Float`/`Float32` (delegated to stock Lean in `hybrid` mode), concurrent negative-`m_rc` atomic reference counting, divergence/stuck-run equivalence (theorems prove partial correctness on terminating runs), and bare-metal NVIDIA/Apple GPU execution in CI.

## Where things are

| Path | Contents |
| :--- | :--- |
| [`LeanNative/`](LeanNative/) | Core IR (`LNIR0`, `LCNFIngest`), verified passes, `Dataflow`, `LLVMLower` + `LLVMAst`, CLI driver, TCB linter, and opt-in GPU/TPU/MCU backends |
| [`LeanNative/Semantics/`](LeanNative/Semantics/), [`Proofs/`](LeanNative/Proofs/) | `OmniEval`, `LCNFEval`, `X86Machine`, `RV32Scalar`, lowering/pass/schedule proofs, mutant refutations, and [`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) |
| [`benchmarks/`](benchmarks/), [`verification/`](verification/) | `N >= 11` benchmark laboratory (`benchmarks/lab/`), `Wave3Dogfood`, differential ELF demos, and external formal bridges (`lean-mlir`, `LNSym`, `sail-riscv`, `Lachesis`) |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | Pipeline architecture, all 14 Lake targets, `--backend` receipt format, telemetry configuration, and optimization extension points |
| [`docs/VERIFICATION.md`](docs/VERIFICATION.md) | Stage semantic contracts, theorem guide, scope boundaries, and reproduction commands |
| [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md) | Interleaved `N >= 11` A/A + A/B statistical gate and cross-language [`native-benchmarks`](https://github.com/Th0rgal/native-benchmarks) protocol |
| [`observatory/REPORT.md`](observatory/REPORT.md), [`site/`](site/) | Auto-checked verification observatory (`10 targets × 8 distinctions`, prominent unverified regions) and offline HTML/SVG dashboard |
| [`ROADMAP.md`](ROADMAP.md), [`registry/`](registry/) | Live contribution targets, active path reservations, open benchmark-gap issues ([`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)), and validated JSON research registry |
| [`SPEC_CARDS/`](SPEC_CARDS/README.md) | Human Specification Cards (`Proved`, `Mutant-refuted`, `Unchecked / TCB`, `Outside scope`) |
| [`TRUSTED.md`](TRUSTED.md), [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) | Line-locked TCB manifest (`lean-native lint`) and external bridge walkthrough |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review). Details and rules are in [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md):

```bash
turbo-lean cache pull
turbo-lean pr-verify --base origin/main
```

[Find available work in `ROADMAP.md` and open issues (`#353`–`#363`), see claimed targets, or request a maintainer decision.](CONTRIBUTING.md#start-here)

## License

MIT — see [`LICENSE`](LICENSE).

## The Verity Lean Stack

`lean-native` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)**, an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`lfglabs-dev/lean-native`](https://github.com/lfglabs-dev/lean-native) *(this repo)* | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/AMDGPU/SPIR-V/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | GPU-accelerated native UI engine in Lean 4 (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType, `LeanUI.Kit`, optional WPE DMA-BUF WebView) with kernel-checked specifications for layout, damage, focus, text, selection, and widget kernels |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |
