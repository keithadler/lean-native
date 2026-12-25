<p align="center">
  <img src="logo.svg" width="144" alt="lean-native" />
</p>

<h1 align="center">lean-native</h1>

<p align="center">
  <strong>Experimental verified optimizing compiler backend for Lean 4.</strong>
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

`lean-native` compiles Lean 4 programs to native executables without going through Lean's default C backend, lowering type-checked code into a small intermediate language (`LNIR`), optimizing it with machine-checked proofs, and emitting LLVM IR (or optional GPU and embedded code). The goal is to reach hand-tuned SIMD, multicore, and GPU speed from simple Lean 4 definitions; [Benchmarks](#benchmarks) and [What is proven, and what is assumed](#what-is-proven-and-what-is-assumed) show where things stand today.

> [!NOTE]
> `lean-native` is experimental and moves fast. Results below explicitly distinguish `main` from unmerged prototype branches; active work is tracked in [`ROADMAP.md`](ROADMAP.md).

## Benchmarks

<p align="center">
  <a href="https://veritylabs.dev/lean-native-benchmark">
    <img src="docs/assets/benchmark-race.svg" alt="native-benchmarks race: pipeline (map, filter, map, fold over 16.8M numbers) on AMD Ryzen 9 9950X" width="100%" />
  </a>
</p>

[**`native-benchmarks`**](https://github.com/Th0rgal/native-benchmarks) ([live races](https://veritylabs.dev/lean-native-benchmark)) compares 13 naive programs in **Lean 4, C, Rust, Zig, Rattle, and Python** against hand-tuned **Expert C** and **CUDA C** on an AMD Ryzen 9 9950X and an NVIDIA DGX Spark:

| Benchmark | Measured result | Status & notes |
| :--- | :--- | :--- |
| **`pipeline` (`map → filter → map → fold`)** | **`1.44 ms`** vs `1.51 ms` Expert C (`24×` faster than Rust/C/Zig, **`68×` faster** than `98.0 ms` stock Lean) | **Prototype (`exp/int-12`)**: fuses 4 passes and sums 16-bit halves in 32-bit SIMD lanes (`18/39` expert-C passes; `main` today: `105.3 ms`) |
| **13-program suite on `main`** (1 core) | **`~1.0×` stock Lean** median (`4.3×` faster than naive C on `expr_trees`; `345×` median behind Expert C) | Baseline before `exp/int-*` passes merge ([`RESULTS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/RESULTS.md), [`GAPS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/GAPS.md) → [`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)) |
| **Offline optimizer & compiler passes** | **`6.1×`** `EqualArgs` · **`1.62×`** allocation elision · **`1.16×`** LLVM printing | **On `main`**: proved inlining/folding, Perceus reuse, and linear-time `.ll` formatting ([`docs/BENCHMARKING.md`](docs/BENCHMARKING.md)) |
| **Verified library kernels** | **`1.98×`** xxHash64 · **`1.61×`** 2D SDF shapes · **`1.38×`** JSON scanner | **On `main`**: drop-in `@[csimp]` kernels for [`lean-sys`](https://github.com/Th0rgal/lean-sys) and [`lean-ui`](https://github.com/Th0rgal/lean-ui) (`lean --run benchmarks/Wave3Dogfood/Runner.lean`) |

## Quick Start

Requires Lean `v4.37.1` (via `elan`), `clang` (>= 16), `binutils`, and Python 3.11+.

```bash
turbo-lean cache pull && turbo-lean build                    # fallback without turbo-lean: LEAN_NUM_THREADS=2 lake build
./.lake/build/bin/lean-native lint && ./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native build-exe MyProg.lean --backend=hybrid --enable-dataflow --dataflow-workers=4
./.lake/build/bin/lean-native optimize benchmarks/EqualArgsBenchmark.lean --out-dir /tmp/ln-opt --runs 11
turbo-lean build LeanNativeProofs LeanNativeTests            # build kernel proofs and tests on demand
```

## How it works

```text
your .lean code ──lean──▶ compiler IR ──ingest──▶ LNIR ──optimize──▶ LLVM IR ──clang──▶ native binary
                type-check & erase proofs       pure Lean  verified  pure Lean          (or GPU / MCU)
```

- **Replaces codegen, not `lake` or `lean`.** Lean handles packages, type-checking, and proofs; compiled CPU binaries run standalone without `lake` or `lean`.
- **Untrusted search, verified gates.** Heuristics, e-graphs, and parallel schedulers propose rewrites outside the trust base; Lean checkers verify each rewrite and fall back to sequential code if any check fails.
- **Three backend modes & optional targets.** `--backend=lnir` compiles purely through `LNIR`; `--backend=hybrid` compiles supported functions natively and delegates the rest to stock Lean; `--backend=lake-llvm` runs stock Lean. GPU (`CUDA`, `AMDGPU`, `SPIR-V`, `Metal`), `TPU`, and 32-bit MCU targets build on demand ([`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)).

## What is proven, and what is assumed

**Proven in Lean's kernel** (audited against standard Lean axioms in [`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) and paired with negative mutation tests):

- **IR ingest & optimization passes:** Translating supported Lean compiler declarations into `LNIR`, and running the default passes (case/function inlining, scalar-tuple unboxing, single-threaded reference-count reuse, fixed-width arithmetic/bitwise peepholes, and checked rewrite DAGs), preserves evaluation outputs on terminating runs.
- **Parallel loop splitting (`--dataflow-workers=W`):** Splitting a recognized `UInt64` sum-of-squares loop across `W` worker threads (with inline caller fallback when thread creation is refused) returns the sequential sum and leaves caller memory unchanged.
- **LLVM emission & validated binary slices:** Lowering non-recursive scalar functions and call-free boxed-object wrappers to LLVM IR (including `.ll` text printing and parsing back) preserves results; decoded machine code is verified on fixed `x86-64` (`SipRound`), `RV32IMAC` (Sail), `AMDGPU` (`.hsaco` fixtures), `SPIR-V` (`.spv` word codec), and 2-lane PTX barrier (`Lachesis`) slices.

**Assumed without proof** (line-locked in [`TRUSTED.md`](TRUSTED.md); full `10 targets × 8 distinctions` matrix in [`observatory/REPORT.md`](observatory/REPORT.md)):

- **Lean frontend:** Lean `v4.37.1`'s kernel, elaborator, `@[csimp]` replacement dispatch, and general `Expr → LCNF` compiler passes.
- **Toolchain, runtime & OS:** `clang`/LLVM codegen outside the validated binary slices above, the system linker (`lld`, `objcopy`, `nm`), Lean's C runtime (`libleanshared`, `<lean/lean.h>` layout, FFI), POSIX `pthreads`, the C11/CPU weak memory model, and hardware.
- **Out of scope today:** `Float`/`Float32` (delegated to stock Lean in `hybrid` mode), concurrent reference counting on shared heap objects, non-terminating runs, and physical GPU execution in CI.

## Where things are

| Path | Contents |
| :--- | :--- |
| [`LeanNative/`](LeanNative/) | Core IR, passes, parallel dataflow, LLVM backend, CLI driver, linter, and optional GPU/TPU/MCU targets |
| [`LeanNative/Semantics/`](LeanNative/Semantics/), [`Proofs/`](LeanNative/Proofs/) | Operational semantics, pass/lowering/thread proofs, mutation refutations, and [`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) |
| [`benchmarks/`](benchmarks/), [`verification/`](verification/) | `N >= 11` benchmark lab, `@[csimp]` kernels, differential ELF demos, and external ISA bridges |
| [`docs/`](docs/) | [`ARCHITECTURE.md`](docs/ARCHITECTURE.md) (targets, receipts, telemetry), [`VERIFICATION.md`](docs/VERIFICATION.md), and [`BENCHMARKING.md`](docs/BENCHMARKING.md) |
| [`observatory/REPORT.md`](observatory/REPORT.md), [`site/`](site/) | Auto-checked verification matrix, open proof gaps, and static HTML dashboard |
| [`ROADMAP.md`](ROADMAP.md), [`SPEC_CARDS/`](SPEC_CARDS/README.md), [`TRUSTED.md`](TRUSTED.md) | Open tasks and issues ([`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)), human spec summaries, and line-locked trust manifest |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (Spec Brief + maintainer review). See [`CONTRIBUTING.md`](CONTRIBUTING.md):

```bash
turbo-lean cache pull && turbo-lean pr-verify --base origin/main
```

[Browse open tasks in `ROADMAP.md` and issues `#353`–`#363`, check claimed work, or request a maintainer decision.](CONTRIBUTING.md#start-here)

## License

MIT — see [`LICENSE`](LICENSE).

## The Verity Lean Stack

`lean-native` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)**:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Incremental Lean 4 build engine, shared CAS cache, background proof workers, and sandboxed PR/spec verification |
| [`lfglabs-dev/lean-native`](https://github.com/lfglabs-dev/lean-native) *(this repo)* | Verified optimizing compiler backend for Lean 4 (`lnir`, `hybrid`, and `lake-llvm` modes, offline `optimize`, and optional GPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone verified systems and networking runtime for Lean 4 (WAL/LSM storage, shared-memory IPC, JSON/HTTP, Landlock) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | GPU-accelerated Wayland/Vulkan 1.3 desktop UI framework in Lean 4 with kernel-checked layout, damage, and widget specs |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform backed by a Lean 4 decision kernel, native desktop shell, and Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Verified EVM smart-contract compiler and DSL in Lean 4 with Solidity import and differential testing |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | In-process Lean 4 multimedia engine with verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Local-first photo library and Fujifilm camera bridge built on `lean-sys`, `lean-ui`, and Android |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with a `lean-ui` desktop shell and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Lean 4-to-RTL hardware assurance chain for a scalar coprocessor (`LSC-1` and Tiny Tapeout `LSC-1µ`) |
