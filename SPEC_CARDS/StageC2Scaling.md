# Stage C2: WL-PAR-SUMSQ 64-cell scaling harness

**Scope:** `benchmarks/G10Pool.lean`, `benchmarks/g10_pool_scaling.py`.
Does not change the runtime, the driver, or any proof.

**Contract.** Wrapping sum of squares
`sum (i * i for i in 0 ..< n) mod 2^64`, equal to
`((n - 1) * n * (2 * n - 1) // 6) mod 2^64`.
At `n = 4194304` that digest is `6148905895144194048`.
A measured cell reports `work_units = n` and `error_count = 0`.
`work_units` is the `n` the fixture computed with, after rejecting
`n >= 2^64` and `workers >= 2^64` (exit 1, no digest line).

**Build.** One production
`lean-native build-exe --backend=hybrid --lto=off` of `benchmarks/G10Pool.lean`.
`--enable-dataflow` is not passed. That flag rewrites `sumSquares` to a
closed form, which is not a sequential fold. The harness reads
`--backend-receipt` and requires `enable_dataflow` false and
`dataflow_rewritten` 0 (or absent). The receipt summary is stored in the
report. `compile_time_ms` is that invocation only.
`sumSquares` is `implemented_by sumSquaresImpl` so the C backend does not
inline the fold into `oneShot`. `par` therefore calls only `ln_pool_sumsq`.
The sequential fold runs on mode `seq`, on mode `fallback`, and when the
pool returns 0.

**Measurement scope.** `clang -O3` reduces `ln_pool_worker`'s chunk loop in
`runtime/lean_native_rt.c` to O(1) closed-form arithmetic
(`movabs $0x5555555555555556`). `par` compares an O(n) Lean `List.range`
fold against O(W) closed-form C chunk formulas plus pthread create/join
overhead. The report emits
`measurement_scope = lean_list_fold_vs_clang_o3_pool_runtime_not_equal_work_loop_scaling`
and `equal_work_loop_scaling = false` at the top level and on every cell.
This harness is excluded from equal-work loop-scaling claims.
`gate_passed` is the noise-floor comparison of those two different arms;
the same bit is also stored as `dispatch_vs_list_fold_gate_passed` so a
consumer cannot read it as equal-work loop scaling.

**Cuts.** 15 interior cut arguments (`c1..c15`) plus the final `n` (16 edges).
Worker cap is 16. Cuts match `LeanNative.Dataflow.chunkBounds`:
`q = n / w`, `r = n % w`, the first `r` chunks have width `q + 1`.
`cuts 7 3 = [0, 3, 5, 7]`, i.e. `[(0,3),(3,5),(5,7)]`.

**64-cell protocol.** `n in {1024, 65536, 4194304, 100000000}` crossed with
`W in 1..16` (64 cells). `--sizes` and `--workers` narrow a smoke run and
are bounds-checked (`n` in `0 .. 2^64-1`, `W` in `0..64`, `--warmup >= 0`).
`aa_runs` and `ab_runs` must both be `>= 11` and equal: each round runs
one A/A pair `(seq, seq)` and one A/B pair. Even rounds launch seq then
par (`AB`); odd rounds launch par then seq (`BA`). Stored `ab_samples`
are normalized to `[seq, par]`. `ab_launch_orders` keeps `AB`/`BA`.
Warmup runs (`warmup_runs = 1` by default) are checked with the same
digest, units, error, fallback, `steady_ns`, and RSS rules as measured runs.
`W = 1` launches seq twice (the sequential path, not a pool call).
Each child has `timeout` 900 seconds. When `taskset` exists, the child is
pinned with `taskset -c` to the first `min(W, available)` CPUs of this
process affinity.

**Two clocks.** `steady_ns` is `IO.monoNanosNow` around the shots inside
the child (fork/join, no process launch), matching `benchmarks/g10_scaling.py`.
`wall_time_ns` is the whole child, including startup. `aa_spread_permille`,
`ab_gain_permille` (`(seq_median - par_median) * 1000 / seq_median`),
`noise_floor_cleared` (`abs(ab_gain_permille) > aa_spread_permille`), and
`gate_passed` (`ab_gain_permille > 0` and `ab_gain_permille >= 2 * aa_spread_permille`)
all use `steady_ns`. A cell inside its A/A band has `noise_floor_cleared`
false and is not a scaling result. `peak_rss_bytes` is that child's own peak from
GNU `/usr/bin/time -f %M -o <tmpfile>` under `LC_ALL=C` (kilobytes times 1024).
The file holds a bare integer and is not mixed with child stderr.
The child is its own session; a timeout sends `SIGKILL` to the group.
Cleanup then calls `communicate(timeout=5)` and ignores a second
`TimeoutExpired`, so a surviving pipe holder cannot hang the harness.
`wait4` and a harness-wide `ru_maxrss` delta are not used.

**CPU preflight.** `ln_pool_sumsq` returns 0 when `w` exceeds
`sysconf(_SC_NPROCESSORS_ONLN)`. `W = 9..16` therefore needs 16 online CPUs.
If `max(workers)` exceeds this process's available CPUs the harness exits
before measuring, unless `--allow-oversubscribe-fallback` is set.
`--allow-oversubscribe-fallback` bypasses CPU preflight (the runtime still
fails closed with `fallback=1`). It does not record those cells.

**Fallback.** `ln_pool_sumsq` (`runtime/lean_native_rt.c`, the pool entry)
returns 0, which this fixture maps to `fallback=1` after recomputing the
sequential digest, on all of: `w < 2` or `w > 16`; online CPUs `< w`;
a non-increasing cut; nested entry while `ln_pool_active` is set;
`pthread_create` stopping before `w` threads exist; a slot not published
after join. The fixture also refuses before the call when `w` is outside
`2..16` or `n < 1024` (mode `par`), and mode `fallback` always prints
`fallback=1` with the sequential digest. `W = 0` and `W = 65` take that
Lean guard, not the C path. A real zero sum is also 0 from the pool; for
`n >= 1024` the sum of squares is nonzero, so 0 means refusal.

**Self-test.** `python3 benchmarks/g10_pool_scaling.py --self-test` checks
the Python digest at `{0, 1, 1024, 65536, 4194304, 100000000}`, the A/B
launch trace (independent of JSON shape), CLI bounds, one end-to-end build
with dataflow off, `peak_rss_bytes > 0` on a large child and on later
smaller children, seq / par W=2 / fallback at `n = 1024` and `n = 4194304`,
`steady_ns` growing from `n = 1024` to `n = 4194304`, refusal of
`n >= 2^64` and `workers >= 2^64`, and refusal of a mutated digest, a
non-zero `error_count`, and a fallback row whose marker was forced from
1 to 0. Also `W = 0`, `W = 65`, and `n = 7`. A sleeper
(`sys.executable -c "import time; time.sleep(5)"`) with timeout `0.2` s
must raise and return in under `1.0` s. A generated report dict must carry
`measurement_scope` and `equal_work_loop_scaling is False`.

**Unchecked.** `gate_passed` / `dispatch_vs_list_fold_gate_passed` is a
noise-floor flag on unequal work, not an equal-work loop-scaling bound.
pthread join, `clang -O3` closed-form reduction of `ln_pool_worker`, and
the loader stay in the runtime TCB. The full 64-cell grid is a measurement
for a host with at least 16 online CPUs; this card does not claim a speedup.
