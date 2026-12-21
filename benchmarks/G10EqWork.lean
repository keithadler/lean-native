/-!
WL-PAR-MIXSUM fixture (Stage C2 equal-work). Compile with production
`lean-native build-exe --backend=hybrid --lto=off --opt -O3` and do NOT pass
`--enable-dataflow`. That flag rewrites closed square/add jobs only; this
fixture declares none, and the harness still requires `enable_dataflow` false
and `dataflow_rewritten` 0 in the backend receipt.

Both measured arms call the same C entry `ln_pool_eqwork`. `seq` is that entry
with W = 1, which runs the kernel inline with no team; `par` is the same entry
with W = 2..16, which runs the same kernel once per chunk from W threads. The
only compiled reduction is the `noinline` kernel `ln_eqwork_chunk`, so
per-index work is identical and the A/B pair measures equal-work multi-core
scaling. `ref` is an independent pure-Lean fold of the same reduction, used
once per size as a second oracle and never on a measured path. `fallback`
forces the sequential replay path.

`ln_pool_eqwork` returns 0 on every refusal and also on a real zero digest, so
this fixture prints the exact reason code from `ln_pool_eqwork_status` instead
of assuming a nonzero digest. That status word is thread-local in C, so a
refusal raised by a nested call on another thread never overwrites the code
this process reads.

Refusal causes in `runtime/lean_native_rt.c` (`ln_pool_eqwork`): W outside
1..16 (1); online CPUs below W (2); a non-increasing cut (3), which includes
the empty domain n = 0; the pool already active, i.e. nested entry (4);
`pthread_create` stopping short of W (5); a slot not published after join (6).
This fixture also refuses before the call when W is outside 2..16 in mode
`par`, and reports status 1 for that fixture-level guard.

CLI: `<mode: seq|par|ref|fallback> <n> <workers> <shots>`
Exactly four arguments, all required. `n` and `workers` must be decimal
naturals `< 2^64`; `shots` must be a decimal natural in `1 .. 2^64-1`. A
missing, malformed, zero, negative or oversized argument is refused with exit 1
and no digest line: nothing is defaulted, and `shots = 0` can never print a
`digest=0 error_count=0` row. An unknown mode is refused the same way.
stdout:
`digest=<u64> work_units=<n> error_count=<0|1> fallback=<0|1> status=<u64> steady_ns=<u64>`
`steady_ns` is `IO.monoNanosNow` around the shots only.
-/

@[extern "ln_pool_eqwork"]
opaque pool (n w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt64) : UInt64

/-- Reason code of the last `ln_pool_eqwork` call made by this thread. The C
entry `ln_pool_eqwork_status` takes one `UInt64` argument and discards it; this
declaration passes the digest so the call site stays open. With a `Unit`
parameter the LNIR backend erased every call site of the closed term
`poolStatus ()` and folded the status to a compile-time constant, so every
refusal printed `status=0`. -/
@[extern "ln_pool_eqwork_status"]
opaque poolStatus (digest : UInt64) : UInt64

/-- SplitMix64 finalizer of the index. Mirrors `ln_eqwork_chunk` in
`runtime/lean_native_rt.c` and `mix64` in `LeanNative/Driver/EqualWorkPool.lean`. -/
def mix64 (i : UInt64) : UInt64 :=
  let z := i + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Independent pure-Lean reference. A counter loop, so peak RSS stays flat at
`n = 100000000`; never on a measured path. -/
def mixSumRef (n : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  let mut i : UInt64 := 0
  while i < n do
    acc := acc + mix64 i
    i := i + 1
  return acc

/-- Inclusive cuts of `0 ..< n` into `w` chunks. Same split as
`LeanNative.Dataflow.chunkBounds`: quotient `q = n / w`, remainder `r = n % w`
on the first `r` chunks (`width = q + (if i < r then 1 else 0)`).
`cuts 7 3` is `[0, 3, 5, 7]`, matching `[(0,3),(3,5),(5,7)]`. -/
def cuts (n w : Nat) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[0]
  let q := n / w
  let r := n % w
  let mut lo : Nat := 0
  for i in List.range w do
    let width := q + if i < r then 1 else 0
    lo := lo + width
    out := out.push (UInt64.ofNat lo)
  return out

@[noinline] def poolSum (n workers : UInt64) : UInt64 :=
  let cs := cuts n.toNat workers.toNat
  let cut (i : Nat) : UInt64 := cs[i]?.getD 0
  pool n workers
    (cut 1) (cut 2) (cut 3) (cut 4) (cut 5) (cut 6) (cut 7) (cut 8)
    (cut 9) (cut 10) (cut 11) (cut 12) (cut 13) (cut 14) (cut 15)

/-- W = 1 through the same entry: the equal-work sequential arm. -/
@[noinline] def seqSum (n : UInt64) : UInt64 :=
  pool n 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0

/-- `(digest, status)` with the status read forced to follow the pool call:
the argument carries the digest, so the status read depends on the result and
cannot be hoisted above the call that publishes it. -/
@[noinline] def statusAfter (digest : UInt64) : UInt64 × UInt64 :=
  (digest, poolStatus digest)

/-- One shot, returning `(digest, fallback, status)`. Nothing is bound before
the match, so no arm pays for another arm's work. -/
def oneShot (mode : String) (n workers : UInt64) : UInt64 × UInt64 × UInt64 :=
  match mode with
  | "ref" => (mixSumRef n, 0, 0)
  | "fallback" =>
    let p := statusAfter (seqSum n)
    (p.1, 1, p.2)
  | "seq" =>
    let p := statusAfter (seqSum n)
    (p.1, if p.2 == 0 then 0 else 1, p.2)
  | "par" =>
    if workers < 2 || workers > 16 then
      (seqSum n, 1, 1)
    else
      let p := statusAfter (poolSum n workers)
      if p.2 == 0 then (p.1, 0, 0) else (seqSum n, 1, p.2)
  | _ =>
    (seqSum n, 1, 1)

partial def repeatShots (mode : String) (n workers left : UInt64) (acc err st : UInt64) :
    UInt64 × UInt64 × UInt64 :=
  if left == 0 then (acc, err, st)
  else
    let (d, fb, s) := oneShot mode n workers
    repeatShots mode n workers (left - 1) d (err + fb) s

def main (args : List String) : IO UInt32 := do
  match args with
  | [mode, nArg, wArg, shotsArg] =>
    match nArg.toNat?, wArg.toNat?, shotsArg.toNat? with
    | some n, some w, some shots =>
      if n >= 2 ^ 64 || w >= 2 ^ 64 then
        IO.eprintln s!"refused: n={n} workers={w} not a UInt64"
        return 1
      if shots == 0 || shots >= 2 ^ 64 then
        IO.eprintln s!"refused: shots={shots} not in 1..2^64-1"
        return 1
      if mode != "seq" && mode != "par" && mode != "ref" && mode != "fallback" then
        IO.eprintln s!"refused: unknown mode {mode}"
        return 1
      let t0 ← IO.monoNanosNow
      let (digest, fallbacks, status) :=
        repeatShots mode (UInt64.ofNat n) (UInt64.ofNat w) (UInt64.ofNat shots) 0 0 0
      let t1 ← IO.monoNanosNow
      let err : UInt64 := if fallbacks == 0 || fallbacks == UInt64.ofNat shots then 0 else 1
      let marker : UInt64 := if fallbacks == 0 then 0 else 1
      let steady := t1 - t0
      IO.println s!"digest={digest} work_units={n} error_count={err} fallback={marker} status={status} steady_ns={steady}"
      return 0
    | _, _, _ =>
      IO.eprintln "refused: n, workers and shots must be decimal naturals"
      return 1
  | _ =>
    IO.eprintln "refused: expected exactly <mode> <n> <workers> <shots>"
    return 1
