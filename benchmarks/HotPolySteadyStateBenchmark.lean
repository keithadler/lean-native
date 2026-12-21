/-!
# Steady-state Hot-Cone Benchmark Fixture (v2 identity)

`hotStep`, `hotCone`, and `runLoop` are the same definitions as
`benchmarks/HotPolyBenchmark.lean` (`work_units = 2000000`, digest
`10211761356198449153`). This fixture is a new benchmark identity: it does
not replace the legacy whole-process gate.

Stdout is five fields:

    <work_units> <error_count> <digest> <steady_ns> <startup_ns>

`steady_ns` is `IO.monoNanosNow` around `runLoop`. A closed
`runLoop 2000000 1` is lifted by `lean -c` into `_init_l_main___closed__*`,
so both clocks run after the loop and `steady_ns` collapses to a few dozen
nanoseconds. `main` therefore adds `bump` once, before the call:
`bump` is `1` only when `t0` equals `10^20` (above `2^64`, unreachable for
the `UInt64`-backed `IO.monoNanosNow` clock), else `0`.
`lean -c` does not fold that test, so `l_runLoop` stays between the two
`lean_io_mono_nanos_now` calls and the loop body is unchanged. The printed
fifth field is `0`. The harness replaces startup with
`max(0, wall_ns - steady_ns)`.

`parseBenchStdout` (`LeanNative/Driver/Optimize.lean`) matches
`w :: e :: d :: _`, so the two trailing fields are ignored by the legacy
parser and must never be folded into one number here.
-/

def hotStep (x k : UInt64) : UInt64 :=
  let a := x * 8
  let b := a + 0
  let c := b ^^^ k
  c ^^^ k

@[noinline] def hotCone (x k : UInt64) : UInt64 :=
  let s := hotStep x k
  (s * 4) + (x - x)

def runLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let next := hotCone (acc + n.toUInt64) 0x9E3779B97F4A7C15
    runLoop n (acc ^^^ next)

def main : IO Unit := do
  let t0 ← IO.monoNanosNow
  -- `IO.monoNanosNow` is backed by a `UInt64` clock (`< 2^64 < 10^20`), so
  -- `bump` is `0`. The test is not a closed constant, which stops `lean -c`
  -- from hoisting `runLoop`.
  let bump : Nat := if t0 == 100000000000000000000 then 1 else 0
  let iters : Nat := 2000000 + bump
  let digest := runLoop iters 1
  if digest == digest then
    let t1 ← IO.monoNanosNow
    let errCount : Nat := if digest == 0 then 1 else 0
    let steady := t1 - t0
    IO.println s!"{iters} {errCount} {digest} {steady} {0}"
  else
    IO.println s!"0 1 0 0 0"
