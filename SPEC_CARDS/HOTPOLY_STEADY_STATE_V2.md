# Spec Card: HotPoly steady-state benchmark v2

- **Repository**: `lfglabs-dev/lean-native`
- **Base Commit**: `8efc603649daa606f2a1efa1d4377aad4aadccb7` (`origin/main`)
- **Track**: `ir15/wave9-hotpoly-v2`
- **Covered files**:
  - `benchmarks/HotPolySteadyStateBenchmark.lean`
  - `benchmarks/hotpoly_v2_bench.py`
  - `registry/workloads/WL-NUM-HOTPOLY-STEADY.json`

### Spec Card: `HotPolySteadyState` (`lean-native@8efc6036`, files above)

- **Intent & violation harm:** the legacy HotPoly gate times the whole process, so Lean runtime startup (about half of a ~4.6 ms run) can hide or invent a cone speedup. A v2 receipt that folds startup into the steady-state number, or that edits the legacy gate, would launder a failed promotion into a pass. This card adds a second identity. It does not retire, retune, or replace the first.

- **Requirement mapping:**
  - `R1 (same 2,000,000-iteration cone)` -> `hotStep`, `hotCone`, `runLoop` in `benchmarks/HotPolySteadyStateBenchmark.lean` (`work_units = 2000000`, digest `10211761356198449153`, `error_count = 1` only when the digest is 0).
  - `R2 (startup is not the hot loop)` -> `main` times `runLoop` with `IO.monoNanosNow`. `hotStep`, `hotCone`, and `runLoop` match the legacy fixture. Before the call, `main` adds `bump`: `1` only when the start clock equals `10^20` (above `2^64`, unreachable for the `UInt64`-backed `IO.monoNanosNow`), else `0`. That test is not a closed constant, so `lean -c` cannot lift the loop out from between the two `lean_io_mono_nanos_now` calls. Stdout is `<work_units> <error_count> <digest> <steady_ns> <startup_ns>`; the fifth field is `0`. The harness sets `startup_ns = max(0, wall_ns - steady_ns)` (process start, runtime init, and teardown outside the timed loop). The legacy parser matches `w :: e :: d :: _`, so the two extra fields do not change `parseBenchStdout`.
  - `R3 (gate on steady state only, never weaker)` -> `benchmark_gate` in `benchmarks/hotpoly_v2_bench.py`: `runs >= 11`, `aa_pair_count >= 11`, `ab_sample_count >= 11`, `error_count = 0`, matching work units and digest, `ab_gain_permille > 0` and `ab_gain_permille >= 2 * aa_spread_permille`, all computed from steady-state nanoseconds. Each round runs one A/A pair and one A/B pair (A/B order alternates). Wall time and startup are stored beside the gate and are not inputs to it.
  - `R4 (matched flags)` -> both binaries are `build-exe` at `--opt=-O2 --lto=off`. Reference backend is `lake-llvm`; candidate backend is `hybrid`. The legacy asymmetric ThinLTO opt arm is not used.
  - `R5 (legacy failures stay)` -> `benchmarks/HotPolyBenchmark.lean`, `LeanNative/Driver/Optimize.lean`, `.github/**`, `scripts/**`, `registry/workloads/WL-NUM-HOTPOLY.json`, and `benchmarks/lab/**` are outside this change. Prior `rejected_retained` HotPoly receipts stay `rejected_retained`.

- **Reachable positive trace:** fixture stdout `2000000 0 10211761356198449153 2100000 0` parses as work units 2000000, error 0, digest 10211761356198449153, steady 2100000 ns, and raw fifth field 0 (replaced by `startup_ns = max(0, wall_ns - steady_ns)` in the harness). Eleven identical A/A samples of 1000 ns against eleven A/B opt samples of 500 ns yield `aa_spread_permille = 0` and `ab_gain_permille = 500`, and the gate accepts. The same gain with A/A medians 1000 and 1028 (`aa_spread_permille = 28`) still accepts because `500 >= 2 * 28`.

- **Epistemic boundary:**
  - **Proved (`executable-reproduced`, not kernel-checked):** `--self-test` rejects a high A/A spread (`gain 10 < 2 * spread 40`), the pinned boundary `gain 79 < 2 * spread 40`, a zero gain, `error_count > 0`, a digest mismatch, a work-unit mismatch, `N < 11`, and a short A/A or A/B list. `_aggregate` on synthetic trials keeps the gate on `steady_ns` when `wall_ns` and `startup_ns` disagree, rejects swapped ref/opt, sums `error_count`, and `write_result` round-trips every raw sample. The upper-middle median (`sorted[n / 2]`) differs from `statistics.median` on an even count.
  - **Counterexample / mutant-refuted:** a 3-field legacy line, a non-numeric line, five tokens whose third token is `abc`, and a negative field all fail closed (`error_count >= 1`) in the v2 parser. They are not accepted as a steady-state sample. `lean -c` of the fixture emits `l_runLoop` strictly between the two `lean_io_mono_nanos_now` calls in `_lean_main` (no `___redArg` specialization, no closed initializer).
  - **Unchecked (caller obligations & TCB):** `IO.monoNanosNow`, `taskset` affinity, `clang -O2`, and the Lean runtime before `main`. `startup_ns = max(0, wall_ns - steady_ns)` includes process exec, dynamic linking, runtime init, and teardown. It is not comparable to a clock read inside `main`. The clock comparison that forces `bump = 0` and `UInt64` subtraction are the Lean runtime.
  - **Outside scope:** the legacy `benchmarkGate` and its whole-process `runTimedBinary` path; certificate emission (`selectCertCandidates`); any claim that a passing v2 gate promotes a cone; `WL-NUM-HOTPOLY` pinned bytes; `benchmarks/lab/**` results.

- **Preserved legacy failures (verbatim, not re-measured and not cleared):**
  - `CAND-HIST-HOTPOLY-DEFAULT-001` remains `rejected_retained`: no passing A/B receipt for the unextended default pipeline on `WL-NUM-HOTPOLY`.
  - `CAND-G8-001` remains `rejected_retained`: the shared-VM `run_bench.py` `N = 11` sweep measured `ab_gain_permille = 0` (`aa_spread_permille = 29`, `speedup_x1000 = 963`, `gate.passed = false`) even though the standalone consumer check had certified `l_hotStep`.
  - `BENCH-NUM-HOTPOLY-LNG801-001` remains `gate passed: false`, `speedup_x1000: 963`.
  - Tier-1 HotPoly at `1968ac5b` remains a refusal of proof emission (below the `2 * aa_spread` noise threshold). This card does not re-run that job and does not edit `.github/workflows/ci.yml`.
