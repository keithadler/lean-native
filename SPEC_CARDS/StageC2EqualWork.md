# Stage C2: WL-PAR-MIXSUM 64-cell equal-work scaling harness

**Scope:** `benchmarks/G10EqWork.lean`, `benchmarks/g10_eqwork_scaling.py`,
`LeanNative/Driver/EqualWorkPool.lean`, `LeanNative/Tests/EqualWorkPoolTests.lean`,
and the additive equal-work block in `runtime/lean_native_rt.c`.
`benchmarks/G10Pool.lean`, `benchmarks/g10_pool_scaling.py` and
`SPEC_CARDS/StageC2Scaling.md` are not edited: that card keeps
`equal_work_loop_scaling = false` for `WL-PAR-SUMSQ`, which stays true.

**Contract.** Wrapping sum of a SplitMix64 finalizer
`sum (mix64(i) for i in 0 ..< n) mod 2^64`, with
`mix64(i) = z ^ (z >>> 31)` after three xor-shift/multiply rounds seeded by
`i + 0x9E3779B97F4A7C15`. At `n = 4194304` that digest is
`10260985926281138929`. A measured cell reports `work_units = n`,
`error_count = 0`, `fallback = 0` and `status = 0`. `work_units` is the `n` the
fixture computed with, after rejecting `n >= 2^64` and `workers >= 2^64`
(exit 1, no digest line). The CLI takes exactly
`<mode> <n> <workers> <shots>`: a missing, malformed, negative, zero or
oversized argument and an unknown mode are all refused with exit 1 and no digest
line, so nothing is defaulted and `shots = 0` can never print a
`digest = 0, error_count = 0` row.

**Specification proof, not an implementation proof.**
`LeanNative/Driver/EqualWorkPool.lean` proves that any chunking of the same
domain yields the same digest, with a non-vacuity witness that chunk offsets
matter. It does not prove that the C kernel implements that specification. That
obligation is discharged by the digest oracle and by Gate A below. Both are
required; neither substitutes for the other. The module audits as 18 tight
specs, 0 vacuous, 0 trivial, with no `sorryAx`, `native_decide` or
`Classical.choice`.

**C differential.** `LeanNative/Tests/EqualWorkPoolTests.lean` compiles the
runtime C with the real block, sweeps `W = 1..16` at `n = 4096` against the
digest `17624108680658186170`, injects every refusal status code (1 `W` range,
2 stubbed online CPUs, 3 raw non-increasing cut, 4 nested re-entry from worker 1,
5 `pthread_create` failure, 6 one slot held unpublished after join), kills a
mutated kernel (`acc += i`, digest `8386560`), and builds a hybrid executable
whose native LNIR keeps at least two `call i64 @ln_pool_eqwork` sites. The
nested case asserts both sides of the thread-local status word: the refused
inner caller on the worker thread reads 4, and the outer caller still reads 0
after its own success. The instrumented C stubs `sysconf`, so the sweep is
capacity independent; the hybrid job uses `W = 2` only when at least two CPUs
are online and falls back to `W = 1` otherwise.

**Build.** One production
`lean-native build-exe --backend=hybrid --lto=off --opt -O3` of
`benchmarks/G10EqWork.lean`. `--enable-dataflow` is not passed; the harness reads
`--backend-receipt` and requires `enable_dataflow` false and
`dataflow_rewritten` 0 (or absent). `--opt -O3` is passed explicitly because
Gate A reads disassembly. The harness resolves the runtime artifact the same way
`BuildExe` does, refuses to measure unless it is the reviewed
`runtime/lean_native_rt.c` (`c_source`), and records its path, `sha256`,
`opt_flag`, `lto_mode`, `backend` and full `compile_argv` in the report.
`compile_time_ms` is that invocation only.

**Measurement scope.** Both arms call `ln_pool_eqwork`: `seq` with `W = 1`,
which runs `ln_eqwork_chunk` inline with no team, and `par` with `W = 2..16`,
which runs the same `noinline` kernel once per chunk from `W` threads. Per-index
work is a SplitMix64 finalizer with `#pragma clang loop vectorize(disable)`, so
no closed form exists. That pragma disables SIMD vectorization only: clang
`-O3` may still unroll the loop by a scalar factor, so Gate A asserts the mix
chain, the multiply count and the loop back-edge, never a claim of one scalar
iteration per index. The report emits
`measurement_scope = shared_c_splitmix64_chunk_kernel_w1_vs_w2_16_equal_work_loop_scaling`
and `equal_work_loop_scaling = true` at the top level and on every cell.

**Cuts.** 15 interior cut arguments (`c1..c15`) plus the final `n` (16 edges).
Worker cap is 16. Cuts match `LeanNative.Dataflow.chunkBounds`: `q = n / w`,
`r = n % w`, the first `r` chunks have width `q + 1`. `cuts 7 3 = [0, 3, 5, 7]`,
i.e. `[(0,3),(3,5),(5,7)]`.

**64-cell protocol.** `n in {1024, 65536, 4194304, 100000000}` crossed with
`W in 1..16` (64 cells). `--sizes` and `--workers` narrow a smoke run and are
bounds-checked (`n` in `0 .. 2^64-1`, `W` in `0..64`, `--warmup >= 1`).
`--workers` must contain 1: the `W = 1` cell is the sequential baseline of every
size, and a missing baseline is a hard error, never a substitution by the
narrowest available width. On a host with fewer than two online CPUs the `W = 2`
probes are dropped rather than asserted against a digest the runtime refuses to
produce.
`aa_runs` and `ab_runs` must both be `>= 11` and equal: each round runs one A/A
pair `(seq, seq)` and one A/B pair. Even rounds launch seq then par (`AB`); odd
rounds launch par then seq (`BA`). Stored `ab_samples` are normalized to
`[seq, par]`; `ab_launch_orders` keeps `AB`/`BA`. Warmup runs
(`warmup_runs = 1` by default) are checked with the same digest, units, error,
fallback, status, `steady_ns` and RSS rules as measured runs. `W = 1` launches
mode `seq` for both arms, so it is a genuine A/A through the same C entry, not a
pool call with a team. Each child has `timeout` 900 seconds. When `taskset`
exists, the child is pinned with `taskset -c` to the first `min(W, available)`
CPUs of this process affinity.

**Two clocks.** `steady_ns` is `IO.monoNanosNow` around the shots inside the
child (fork/join, no process launch). `wall_time_ns` is the whole child,
including startup. `aa_spread_permille`, `ab_gain_permille`
(`(seq_median - par_median) * 1000 / seq_median`), `noise_floor_cleared`
(`abs(ab_gain_permille) > aa_spread_permille`), `gate_passed` and
`equal_work_gate_passed` (`ab_gain_permille > 0` and
`ab_gain_permille >= 2 * aa_spread_permille`) all use `steady_ns`.
`speedup_vs_w1 = w1_steady_median / w_steady_median` and
`parallel_efficiency_permille = speedup * 1000 / W` are annotated against the
`W = 1` cell of the same `n`. `peak_rss_bytes` is that child's own peak from GNU
`/usr/bin/time -f %M -o <tmpfile>` under `LC_ALL=C` (kilobytes times 1024); the
file holds a bare integer and is not mixed with child stderr.
`peak_rss_delta_bytes_vs_seq` must stay within 16 MiB, otherwise the harness
exits: the parallel path must not allocate. The child is its own session; a
timeout sends `SIGKILL` to the group, then `communicate(timeout=5)` ignores a
second `TimeoutExpired`.

**CPU preflight.** `ln_pool_eqwork` returns 0 with status 2 when `w` exceeds
`sysconf(_SC_NPROCESSORS_ONLN)`. `W = 9..16` therefore needs 16 online CPUs. If
`max(workers)` exceeds this process's available CPUs the harness exits before
measuring, unless `--allow-oversubscribe-fallback` is set. That flag bypasses CPU
preflight only; the runtime still fails closed with `status = 2` and
`fallback = 1`.

**Status codes and fallback.** `ln_pool_eqwork` returns the sentinel 0 on every
refusal, and the fixture prints the reason code from `ln_pool_eqwork_status`
instead of assuming a nonzero digest: 1 `W` outside `1..16`; 2 online CPUs below
`W`; 3 a non-increasing cut, which includes the empty domain `n = 0`; 4 the pool
already active (nested entry); 5 `pthread_create` stopping short of `W`; 6 a slot
not published after join. The status word is thread-local in C, written only by
the calling thread and set to 0 explicitly on every success path, so a nested
refusal raised on a worker thread never overwrites the outer caller's code.
Mode `par` also refuses before the call when `W` is
outside `2..16` and reports status 1 for that fixture-level guard. Mode
`fallback` always prints `fallback = 1` with the sequential digest. On any
refusal the fixture replays the sequential arm, so `fallback = 1` rows still
carry the oracle digest.

**Injected refusal coverage.** The instrumented C differential in
`LeanNative/Tests/EqualWorkPoolTests.lean` injects all six codes: `W` range by
argument, online CPUs by stubbing `sysconf`, the cut by passing raw edges,
nesting by re-entering from worker 1, spawn failure by wrapping
`pthread_create`, and the unpublished slot by holding one worker's store. The
harness injects 1 (`W = 0`, `17`, `65`, and the fixture guard), 2
(`W = online + 1`) and 3 (`n = 0`). Codes 4, 5 and 6 are covered only by that
instrumented differential, not by the shipped runtime binary.

**Fixture implementation notes.** `poolSum`, `seqSum` and `statusAfter` are
`@[noinline]`, so the extern calls stay in native LNIR declarations instead of
stock closures. `statusAfter` takes the digest as an argument: with a `Unit`
parameter the LNIR backend erased every call site of the closed term
`poolStatus ()` and folded the status to a compile-time constant, so every
refusal printed `status = 0`. The status extern therefore passes one `UInt64`
argument, and the C entry `ln_pool_eqwork_status(uint64_t ignored)` declares and
discards it, so the ABI matches the declaration instead of relying on an
ignored register. `mixSumRef` is a
counter loop rather than a `List.range` fold, so peak RSS stays flat at
`n = 100000000`; it is used once per size as a third oracle and never on a
measured path. The CLI validates its four arguments before any measurement,
so a malformed count can never be silently defaulted to one shot.

**Gate A (mechanism).** `nm --defined-only` must show exactly one
`ln_eqwork_chunk` definition. Its `objdump -d --no-show-raw-insn` body must
contain `movabs $0x9e3779b97f4a7c15`, `movabs $0xbf58476d1ce4e5b9`,
`movabs $0x94d049bb133111eb`, `shr $0x1e`, `shr $0x1b`, `shr $0x1f`, at least
two `imul`, at least one backward conditional jump and at least two
`call ... <ln_eqwork_chunk>` sites, and must contain neither
`movabs $0x5555555555555556` nor any `div`/`idiv`. The gate runs on the linked
binary. A `fail` verdict exits before measuring. An `unavailable` verdict (for
example a toolchain that internalizes the symbol) is recorded in the report and
printed on stderr, never silently skipped; Gate B then carries the obligation.

**Gate B (property).** `steady_ns` of the `W = 1` arm must be strictly
increasing across the sizes, and for every consecutive pair with
`n_small >= 1048576` the ratio `(steady_ns(n_big) / steady_ns(n_small)) /
(n_big / n_small)` must lie in `[0.8, 1.25]`. Pairs below 1048576 are excluded
because fixed per-child cost still dominates there: measured on this host, a
`262144` to `4194304` pair lands near 0.64 with one shot per child. Each
qualifying pair is measured by a dedicated pass rather than read off the grid
cells: one warmup child per size, then 7 rounds that measure both sizes back to
back, alternating which size goes first, with 3 shots per child. The verdict
uses the median of the 7 per-round ratios and the report keeps every round
ratio, so per-child throughput drift on a shared host cancels instead of
deciding the gate. A run whose sizes leave no qualifying pair records
`insufficient_evidence` rather than a pass. A failing row, an
`insufficient_evidence` row or a failing monotonic check is recorded in the
report and makes the harness exit 1.

**Gate C (property).** For every cell the digest must equal the memoized Python
oracle `sum (mix64(i) for i in 0 ..< n) mod 2^64`, must equal the `W = 1` digest
of the same `n`, and must equal the fixture's independent pure-Lean `ref` fold,
which runs once per size. Every row must also satisfy `work_units == n`,
`error_count == 0`, `fallback == 0`, `status == 0`, `steady_ns > 0`,
`peak_rss_bytes > 0` and the RSS delta bound.

**Self-test.** `python3 benchmarks/g10_eqwork_scaling.py --self-test` checks the
Python digest at `{0, 1, 1024, 65536, 4194304, 100000000}` against a fixed table,
the A/B launch trace and its `AB BA AB BA` order, CLI bounds, one end-to-end
build with dataflow off and the runtime artifact resolved to `c_source`, Gate A
on the fresh binary, `peak_rss_bytes > 0` on a large child and on later smaller
children, seq / par `W = 2` / fallback at `n = 1024` and `n = 4194304` with the
canonical digest, the `ref` oracle at both sizes, Gate B on the
`(1048576, 4194304)` pair from the interleaved 7-round median, forced refusals
with their exact status codes
(`W = 0`, `W = 17`, `W = 65` -> 1; `n = 0` in `par` and in `seq` -> 3;
`W = online + 1` on a host with fewer than 16 online CPUs -> 2), refusal of
`n >= 2^64` and `workers >= 2^64`, refusal of a mutated digest, a non-zero
`error_count`, a fallback row whose marker was forced from 1 to 0, and a row
whose status was forced to 0. It also refuses every malformed CLI shape with a
non-zero exit and no digest line: `shots = 0`, a non-numeric or negative
`shots`, `shots >= 2^64`, a missing or extra argument, and an unknown mode. The
`W = 2` rows, including the `n = 0` probe and the second emitted cell, are
dropped on a host with fewer than two online CPUs. A sleeper
(`sys.executable -c "import time; time.sleep(5)"`) with timeout `0.2` s must
raise and return in under `1.0` s. A generated report dict must carry
`measurement_scope` and `equal_work_loop_scaling is True`, and its cells must
carry the speedup fields.

**Unchecked.** `pthread_create`/`pthread_join`, the `clang -O3` lowering of the
kernel, the loader and the OS scheduler stay in the runtime TCB
(`TRUSTED.md`, equal-work pool paragraph). The C kernel is checked by digest
equality and disassembly, not by a kernel proof. The full 64-cell grid is a
measurement for a host with at least 16 online CPUs; this card does not claim a
speedup. The pre-registered Gate D thresholds at `n = 100000000`
(`speedup_vs_w1 >= 1.7` at `W = 2`, `>= 8.0` at `W = 16`, noise floor cleared on
every cell with `n >= 4194304`, identical digest across all 16 `W`,
`error_count = 0` on all 64 cells) were fixed before the run and are a campaign
decision recorded in advance; they are not evaluated by this card.
