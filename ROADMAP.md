<!-- active-globs: LeanNative/IR/**, LeanNative/Backend/** -->
# `lean-native` Live Roadmap & Non-Overlapping Contribution Targets

_Formally Verified Optimizing Compiler, Automatic Parallelization Engine & Autonomous Optimization Research Platform_

> **North Star**: *In a world of infinite intelligence, the fastest programs will be written in pure mathematics. Compilers will discover parallelism, allocate it onto your hardware, and formally prove equivalence.*

> Program architecture & strategic workstreams (`G1`–`G10`, `M0`–`M5`): [`docs/ROADMAP_V4.md`](docs/ROADMAP_V4.md) · Historical v3 wave record: [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md) · Compiler architecture: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · Verification boundaries: [`docs/VERIFICATION.md`](docs/VERIFICATION.md) · Benchmark methodology: [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md) · Agent & contributor guide: [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md) · Governance: [`docs/GOVERNANCE.md`](docs/GOVERNANCE.md).

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically by [`.github/workflows/triage.yml`](.github/workflows/triage.yml). It separates **what is actively in flight** (so contributors and autonomous agents do not collide with ongoing core/target waves) from **disjoint, self-contained targets that are ready to claim right now** (see [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md)).

---

## 1. Active Core & Target Tracks (Coordinate Before Touching)

PRs touching the `active-globs` declared on line 1 (`LeanNative/IR/**`, `LeanNative/Backend/**`) are automatically labeled `warn:active-overlap` by `.github/workflows/triage.yml` and held from fast-track auto-merge. Additional active reservations are enforced across `registry/tasks/` by `python3 registry/validate_registry.py` (`ACTIVE_RESERVED_GLOBS`).

| Active Track | Workstream | Reserved / Coordinated Globs | Current Scope & Status |
| :--- | :---: | :--- | :--- |
| **`G10` Verified Semantic Dataflow, Parallel Lowering & Replacement Gates** | `G10` | `LeanNative/Dataflow/**`, `LeanNative/Proofs/{Dataflow,Par,Replace}/**`, `LeanNative/Driver/{BuildExe,Par*}.lean`, `LeanNative/Transform/{ParCheck,Replace}/**`, `TRUSTED.md`, `runtime/**` | `TASK-G10-001` (extraction), `TASK-G10-002` (`checkScheduleLegal`), `TASK-G10-006` (recurrences & 2D wavefronts), and `#365` (`build-exe --dataflow-workers=W` generated threads for 1 recognized loop/module) are **merged on `main`**. Active work extends multi-target lowering (`TASK-G10-004` SIMD/LNIR0, `TASK-G10-005` `@[gpu_kernel]` dispatch), bounded worker-pool & borrowed-slice execution (`TASK-G10-003`), and verified kernel-replacement gates for the 13 [`native-benchmarks`](https://github.com/Th0rgal/native-benchmarks) workloads ([`#353`–`#363`](https://github.com/lfglabs-dev/lean-native/issues)). |
| **Lean `v4.37.1` Toolchain Port ([#307](https://github.com/lfglabs-dev/lean-native/pull/307))** | `G1`, `G7` | `lean-toolchain`, `LeanNative/Driver/ArtifactCache.lean` | Lean 4.37's own bitwise operations and list lookup use `Classical.choice`, which `341/354` RV32 write theorems reach. The audit allows it for those only through Lean's own well-founded recursion and rejects every other use in their cone, inside Lean's library or outside it; the other 13 keep the strict rule. |

### Recently Closed Registry Tasks & Milestones (`main`)

- **Production Generated Threads & Stock Pass Parity (`#364`, `#365`, `#366`)**: `--dataflow-workers=W` (`parOk` + `threadsOk` + `nm` + `objdump` stack gate + 17 `ThreadRules` theorems in `AxiomAudit.lean`), exact stock `export` / pass parity, and `EqualArgsBenchmark` (`~6.1×`) Tier-1 `optimize` CI sweep.
- **Registry Tasks Closed (`status = done` in `registry/tasks/`)**:
  - `TASK-G1-004` (`#294`, `#352`): Fail-closed CLI `IngestValidate.validateDecl` enforcement and benchmark protocol receipt.
  - `TASK-G1-005` (`#300`): `Wave3Dogfood` `@[csimp]` theorems audited via `#verify_lean_native_axioms for ...`.
  - `TASK-G3-006`: `F2Simd` 128/256-bit byte-shuffle and carryless-multiply (`clmul`) kernel certificates (`0 bv_decide`).
  - `TASK-G4-007` (`#297`, `#347`): `AllocRcBench` Perceus allocation elision suite (`0` static `.alloc` sites, `1.62×` quiet `leanci:small` Zen 5 receipt).
  - `TASK-G6-009` (`#285`, `#290`): Static zero-database HTML/SVG dashboard (`site/build_site.py --check`) and observatory CI drift gates (`observatory/collect_observatory.py --check`).
  - `TASK-G8-001` (`#284`) & `TASK-G8-002` (`#286`): Certified `i64` `CongruenceDag`/`DagLand` rules and `@[csimp] ppModule_eq_fast` (`1.161×`, `-16.2%` peak RSS).
  - `TASK-G10-001`, `TASK-G10-002`, `TASK-G10-006` (`#288`, `#289`, and follow-ups): Semantic Dataflow IR extraction, law-gated `checkScheduleLegal`, and checked linear recurrences / 2D wavefront schedules.
- **Hardware & Continuity Waves (`#265`–`#283`)**: `0 bv_decide` across repository (`#265`), zero-`EmitC` `--backend=lnir` (`#267`), `LCNFEval -> EmitContinuity` (`#268`), `Lean.Expr -> x86-64` continuity (`#269`), `x86-64` & Official Sail `RV32IMAC` ELF TV (`#270`, `#272`), `Lachesis` PTX weak-memory bridge (`#275`), `AMDGPU` `.hsaco` ELF64 TV (`#278`), closures/`lean4lean`/multi-ISA CFG TV (`#279`), 8-byte `<lean/lean.h>` Perceus shims (`#280`), and Binary `SPIR-V 1.5` + `@[gpu_kernel]` (`#283`).

---

## 2. Disjoint Open Targets (`registry/tasks/` & Benchmark-Gap Issues)

Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` non-doc files), and note that `[audit_spec.path_rules."LeanNative/Proofs/**"]` in [`turbo-lean.toml`](turbo-lean.toml) forbids new `inductive` types inside `LeanNative/Proofs/**` (place executable checkers/rewrites in `LeanNative/Transform/**`, `LeanNative/Analysis/**`, `LeanNative/Dataflow/**`, or `LeanNative/Certs/**`, and their soundness theorems in `LeanNative/Proofs/**`).

### 2A. Open Registry Tasks (`registry/tasks/*.json`)

| Target ID | Status | Allowed Disjoint Footprint | Deliverable, Semantic Contract & Acceptance Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G2-03`** (`TASK-G2-003`) | `open` (Track A) | `LeanNative/Transform/WordPeephole.lean`, `LeanNative/Proofs/Passes/WordPeephole*.lean`, `LeanNative/Tests/WordPeepholeExtTests.lean` | Proven multi-width `WordFact` cancellation and reassociation peepholes (`(x + c1) - c1 -> x`, `(x + c1) + c2 -> x + (c1 + c2)`, `(x &&& m1) &&& m2 -> x &&& (m1 &&& m2)`) across all `ScalarTy` widths with `OmniEval` `RefinesOn` soundness (`0 bv_decide`) and wrong-mask mutant refutation. |
| **`LN-G5-08`** (`TASK-G5-008`) | `open` (Track A) | `verification/continuity/{hot_cone_coverage,test_hot_cone_coverage}.py` | Execution-weighted hot-cone verification coverage analyzer reporting the fraction of workload execution backed by an unbroken kernel-checked semantic chain (never summing independent stage percentages). |
| **`LN-G10-04`** (`TASK-G10-004`) | `open` (Track A) | `LeanNative/Dataflow/Lower*.lean`, `LeanNative/Proofs/Dataflow/LowerProofs.lean`, `LeanNative/Tests/DataflowLower*` | Heterogeneous lowering from one verified `Dataflow` schedule to sequential `LNIR0`, multicore chunk descriptors, and portable SIMD (`SimdChoose` / `F2Simd`), keeping `LNIR0.Code` fixed at 13 constructors. |
| **`LN-G10-05`** (`TASK-G10-005`) | `open` (Track A) | `LeanNative/Dataflow/Gpu*.lean`, `LeanNative/Proofs/Dataflow/GpuProofs.lean`, `LeanNative/Tests/DataflowGpu*` | Automatic `@[gpu_kernel]` target lowering gated by `checkScheduleLegal` (`L2` schedule legality + lowered kernel correspondence; host DMA/driver launch remains documented runtime TCB), emitting no GPU artifact on rejection or unprofitability. |
| **`LN-G10-03`** (`TASK-G10-003`) | `blocked` (Track B) | `runtime/lean_native_rt.c`, `TRUSTED.md`, `LeanNative/Driver/Parallel*.lean`, `LeanNative/Tests/ParallelPool*`, `docs/VERIFICATION.md` | Track B (`[verify] protected_paths`, requires `### Spec Brief` + 3-model governance review): bounded POSIX `pthread` worker pool with nested-oversubscription serialization and parent-retained read-only `ByteArray` slice lifetime contract. |

### 2B. Compiler Capabilities Needed to Close [`native-benchmarks`](https://github.com/Th0rgal/native-benchmarks) Gaps (`#353`–`#363`)

Derived from [`native-benchmarks/GAPS.md`](https://github.com/Th0rgal/native-benchmarks/blob/main/GAPS.md) ([live dashboard](https://veritylabs.dev/lean-native-benchmark)). Every optimization must generate native/SIMD/PTX code from Lean **with pure-kernel proof** (no unverified handwritten C/CUDA kernels):

| Issue | Capability | Programs Helped | Target Workloads |
| :--- | :--- | :---: | :--- |
| [#355](https://github.com/lfglabs-dev/lean-native/issues/355) | **Threads** for independent loops and associative folds over arrays | 9 | `walsh_hadamard`, `pipeline`, `life`, `histogram`, `compaction`, `lower_bound`, `crc32c`, `nqueens`, `expr_trees` |
| [#356](https://github.com/lfglabs-dev/lean-native/issues/356) | **Unboxed arrays** (`Array UInt32` as packed 4-byte words) | 6 | `walsh_hadamard`, `max_subarray`, `pipeline`, `matmul`, `compaction`, `lower_bound` |
| [#353](https://github.com/lfglabs-dev/lean-native/issues/353) | **SIMD** vectorization for independent loop iterations | 6 | `chacha20`, `pipeline`, `life`, `histogram`, `compaction`, `lower_bound` |
| [#354](https://github.com/lfglabs-dev/lean-native/issues/354) | **GPU** PTX generation from naive Lean loops | 5 | `chacha20`, `matmul`, `life`, `histogram`, `compaction` |
| [#357](https://github.com/lfglabs-dev/lean-native/issues/357) | **Pass fusion** across sequential array/tree traversals | 2 | `pipeline`, `expr_trees` |
| [#360](https://github.com/lfglabs-dev/lean-native/issues/360) | **Iteration pruning** (`√n` divisor pairs & proof-guided binary search) | 2 | `divisor_sum`, `lower_bound` |
| [#361](https://github.com/lfglabs-dev/lean-native/issues/361) | **Work sharing** across repeated scans (histograms & `n log n` butterflies) | 2 | `histogram`, `walsh_hadamard` |
| [#362](https://github.com/lfglabs-dev/lean-native/issues/362) | **Bit-level packing** (word-packed grids and bitmask sets) | 2 | `life`, `nqueens` |
| [#358](https://github.com/lfglabs-dev/lean-native/issues/358) | **Cache-aware loop tiling** | 1 | `matmul` |
| [#359](https://github.com/lfglabs-dev/lean-native/issues/359) | **Segment-summary reductions** ($O(n^2) \to O(n)$) | 1 | `max_subarray` |
| [#363](https://github.com/lfglabs-dev/lean-native/issues/363) | **Linear $\mathbb{F}_2$ bit folds** (`clmul` multi-byte CRC folding) | 1 | `crc32c` |

---

## 3. 7-Day Expiring Claims Protocol (No Permanent Locks)

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID or Issue from Section 2 and linking your branch.
2. **Automatic 7-day expiry**: Claims expire automatically **7 calendar days** (`UTC`) after the last pushed commit with green or progressing CI so targets never stay permanently locked.
3. **Keep Track A PRs outside `protected_paths`**: Do not edit any path listed under `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml) (plus any `*.c`, `*.h`, or `*.sh` file) inside a Track A PR; open a separate minimal Track B PR with a `### Spec Brief` if a protected boundary change is needed.

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| :--- | :--- | :--- | :--- | :--- |
| *(none active)* | n/a | n/a | n/a | Open a PR to claim a disjoint target in Section 2 |
