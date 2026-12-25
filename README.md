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

`lean-native` compiles Lean 4 code directly to native executables without going through Lean's default C backend. After Lean finishes type-checking your program, `lean-native` lowers it into a small intermediate language, optimizes it, and emits LLVM IR (or optional GPU and embedded code) — checking its transformations with machine-checked proofs in Lean itself.

The goal is to reach hand-tuned C, SIMD, multicore, and GPU speed from simple, readable Lean 4 code, while proving that every optimization preserves what your program computes. It is not at expert-C speed across general programs yet; [Benchmarks](#benchmarks) and [What is proven, and what is not](#what-is-proven-and-what-is-not) show where things stand today.

> [!NOTE]
> `lean-native` is experimental and moves fast. Everything below describes what runs on `main` today; active work is tracked in [`ROADMAP.md`](ROADMAP.md).

## Benchmarks

<p align="center">
  <a href="https://veritylabs.dev/lean-native-benchmark">
    <img src="docs/assets/benchmark-race.svg" alt="native-benchmarks race: expr_trees on AMD Ryzen 9 9950X" width="100%" />
  </a>
</p>

[**`native-benchmarks`**](https://github.com/Th0rgal/native-benchmarks) ([interactive races](https://veritylabs.dev/lean-native-benchmark)) compares 13 small programs written the same straightforward way in **Lean 4, C, Rust, Zig, Rattle, and Python** against hand-tuned SIMD/multicore **Expert C** and **CUDA C** on an AMD Ryzen 9 9950X and an NVIDIA DGX Spark:

| Benchmark | Result on `main` | Notes |
| :--- | :--- | :--- |
| **Tree transforms (`expr_trees`)** | **`52.5 ms`** (`4.3×` faster than naive C, `5.9×` faster than naive Rust; `6.2×` behind `8.49 ms` expert C) | Eight passes over an expression tree; in-place memory reuse avoids repeated heap allocation ([`RESULTS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/RESULTS.md)) |
| **13-program suite median** (1 core) | **`~1.0×` stock Lean** · `4.2×` slower than naive C · `345×` behind expert SIMD C | Current gap before general algorithmic, SIMD, thread, and GPU passes land ([`GAPS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/GAPS.md) → issues [`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)) |
| **Offline optimizer (`EqualArgs`)** | **`6.1×` faster** (`7.9 ms` vs `48.4 ms` baseline) | Inlines and folds arithmetic chains that `clang -O2` leaves unoptimized (`lean-native optimize benchmarks/EqualArgsBenchmark.lean`) |
| **Verified library kernels** | **`1.98×`** xxHash64 · **`1.61×`** 2D SDF shapes · **`1.38×`** JSON scanner | Proved drop-in replacements used across [`lean-sys`](https://github.com/Th0rgal/lean-sys) and [`lean-ui`](https://github.com/Th0rgal/lean-ui) (`lean --run benchmarks/Wave3Dogfood/Runner.lean`) |
| **Memory reuse & LLVM printing** | **`1.62×`** allocation suite · **`1.16×`** faster LLVM output (`-16%` peak RAM) | Verified allocation elision and linear-time LLVM IR formatting ([`docs/BENCHMARKING.md`](docs/BENCHMARKING.md)) |

## Quick Start

Requires Lean `v4.36.0` (managed automatically by `elan` via `lean-toolchain`), `clang` (>= 16), `binutils`, and Python 3.11+.

```bash
# 1. Pull cached build artifacts and build the compiler (without turbo-lean: LEAN_NUM_THREADS=2 lake build)
turbo-lean cache pull && turbo-lean build

# 2. Run the trust-boundary linter and differential self-tests
./.lake/build/bin/lean-native lint
./.lake/build/bin/lean-native self-test

# 3. Compile a Lean file to a native binary (optionally running checked loops across 4 threads)
./.lake/build/bin/lean-native build-exe MyProg.lean --backend=hybrid --enable-dataflow --dataflow-workers=4

# 4. Benchmark and optimize a file offline (emits proof certificates only when measurably faster)
./.lake/build/bin/lean-native optimize benchmarks/EqualArgsBenchmark.lean --out-dir /tmp/ln-opt --runs 11

# 5. Build the formal proof suite and tests on demand
turbo-lean build LeanNativeProofs LeanNativeTests
```

## How it works

```text
your .lean code ──lean──▶ compiler IR ──ingest──▶ LNIR ──optimize──▶ LLVM IR ──clang──▶ native binary
                type-check & erase proofs       pure Lean  verified  pure Lean          (or GPU / MCU)
```

- **Works alongside `lake` and `lean`.** Lean still handles packages, type-checking, and proofs; `lean-native` only replaces the final code-generation step. Compiled CPU executables run standalone without `lake` or `lean` installed.
- **Aggressive search, verified checks.** Heuristics, rewrite engines, and parallel schedulers can propose optimizations without being trusted: small Lean checkers verify each transformation and fall back cleanly to safe sequential code whenever a check fails or does not win on benchmarks.
- **Gradual adoption (`hybrid` mode).** `--backend=lnir` (default) compiles everything through the verified pipeline and fails if a feature is unsupported; `--backend=hybrid` compiles supported functions natively and hands the rest to Lean's stock C backend; `--backend=lake-llvm` runs stock Lean as a baseline.
- **Optional GPU and embedded targets.** By default only the CPU compiler builds. Experimental backends for CUDA, AMDGPU, SPIR-V, Apple Metal, StableHLO (TPU), and 32-bit microcontrollers can be built on demand (see [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)).

## What is proven, and what is not

Lean's kernel checks **2,449 theorems** across the compiler ([`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean)) with zero `sorry` or compiler-trust shortcuts, paired with mutation tests ensuring the specifications reject broken code:

- **Compiler passes & parallel loops:** Optimization passes (inlining, tuple unboxing, reference-count reuse, bitwise peepholes, rewrite certificates) and multi-threaded loop splitting preserve program results on terminating runs.
- **LLVM emission & machine-code slices:** Lowering from the intermediate representation to LLVM IR (and formatting/parsing the emitted `.ll` text) is proved for the supported scalar and straight-line object fragments, with machine-code validation on selected x86-64, RISC-V, AMDGPU, and SPIR-V slices.

What this does **not** mean:

- **Not every stage or program is proved end to end.** Theorem counts measure proof hygiene, not full-compiler coverage. Exact per-stage and per-target status (`10 targets × 8 distinctions`) is tracked automatically in [`observatory/REPORT.md`](observatory/REPORT.md) and [`docs/VERIFICATION.md`](docs/VERIFICATION.md).
- **External tools remain trusted ([`TRUSTED.md`](TRUSTED.md)).** Lean's type-checker and frontend passes, `clang`/LLVM and the system linker outside validated machine-code slices, the C runtime and POSIX threads, and the OS/hardware are trusted without proof.
- **Current limitations.** Floating-point code (`Float`/`Float32`) falls back to stock Lean in `hybrid` mode; concurrent reference counting, infinite-loop equivalence, and physical GPU execution in CI are not yet covered.

## Where things are

| Path | Contents |
| :--- | :--- |
| [`LeanNative/`](LeanNative/) | Core IR, optimization passes, parallel dataflow, LLVM backend, CLI driver, linter, and optional GPU/TPU/MCU backends |
| [`LeanNative/Semantics/`](LeanNative/Semantics/), [`Proofs/`](LeanNative/Proofs/) | Formal semantics, pass and lowering proofs, negative mutation tests, and [`AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) |
| [`benchmarks/`](benchmarks/), [`verification/`](verification/) | Reproducible benchmark lab, verified library kernels, differential binary demos, and external ISA bridges |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | Detailed IR design, all 14 Lake build targets, backend receipt format, telemetry options, and extension points |
| [`docs/VERIFICATION.md`](docs/VERIFICATION.md) | Stage-by-stage theorem guide, formal assumptions, and reproduction commands |
| [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md) | Statistical benchmark protocol (`N >= 11` interleaved runs) and [`native-benchmarks`](https://github.com/Th0rgal/native-benchmarks) guide |
| [`observatory/REPORT.md`](observatory/REPORT.md), [`site/`](site/) | Auto-generated verification matrix (`10 targets × 8 distinctions`), open gaps, and static HTML dashboard |
| [`ROADMAP.md`](ROADMAP.md), [`registry/`](registry/) | Claimable tasks, active path reservations, benchmark-gap issues ([`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)), and JSON research registry |
| [`SPEC_CARDS/`](SPEC_CARDS/README.md) | Short human-readable summaries of what each specification proves and assumes |
| [`TRUSTED.md`](TRUSTED.md) | Complete line-locked list of everything trusted without a proof |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are automatically classified into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (requires a short Spec Brief and maintainer review). See [`CONTRIBUTING.md`](CONTRIBUTING.md) for the full guide:

```bash
turbo-lean cache pull
turbo-lean pr-verify --base origin/main
```

[Browse open tasks in `ROADMAP.md` and issues `#353`–`#363`, check claimed work, or ask for a maintainer decision.](CONTRIBUTING.md#start-here)

## License

MIT — see [`LICENSE`](LICENSE).

## The Verity Lean Stack

`lean-native` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)**, an open-source Lean 4 toolchain, runtime, compiler, and application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Incremental Lean 4 build engine, shared CAS cache (`turbo-lean cache pull` / `push`), background proof workers, and sandboxed PR/spec verification |
| [`lfglabs-dev/lean-native`](https://github.com/lfglabs-dev/lean-native) *(this repo)* | Verified optimizing compiler backend for Lean 4 (`lnir`, `hybrid`, and `lake-llvm` modes, offline `optimize` certificates, and optional GPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone verified systems and networking runtime for Lean 4 (crash-safe storage, shared-memory IPC, zero-copy JSON/HTTP, and Landlock sandboxing) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | GPU-accelerated native desktop UI framework in Lean 4 (Wayland, Vulkan 1.3, HarfBuzz/FreeType) with kernel-checked layout, damage, and widget specs |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform backed by a formal Lean 4 decision kernel, native desktop shell, and Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential testing |
| [`Th0rgal/lean-ffmpeg`](https://github.com/lfglabs-dev/lean-ffmpeg) | In-process Lean 4 multimedia engine with verified container demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Local-first photo library and Fujifilm camera tethering built on `lean-sys`, `lean-ui`, and Android |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with a `lean-ui` desktop shell and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Verified Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor (`LSC-1` and Tiny Tapeout `LSC-1µ`) |
