/-!
WL-PAR-SUMSQ fixture. Compile with production
`lean-native build-exe --backend=hybrid` and do NOT pass `--enable-dataflow`.
That flag rewrites `sumSquares` into closed-form arithmetic, so the sequential
arm would no longer be a range fold.

`sumSquares` is the sequential reference: wrapping
`sum (i * i for i in 0 ..< n)`. The pool is the C entry `ln_pool_sumsq`
(15 interior cuts plus the final `n`, cap 16). `par` evaluates only that
call. `sumSquares` runs on `seq`, on mode `fallback`, and when the pool
returns 0. `implemented_by` keeps the fold body out of the `par` branch:
a strict `let` before the `match` would run it on every mode, and
`lean -c` / clang -O2 reduce an inlined fold to the closed form.

Measurement scope: `clang -O3` reduces `ln_pool_worker`'s chunk loop in
`runtime/lean_native_rt.c` to O(1) closed-form arithmetic
(`movabs $0x5555555555555556`). `par` compares an O(n) Lean `List.range`
fold against O(W) closed-form C chunk formulas plus pthread create/join
overhead. This fixture is excluded from equal-work loop-scaling claims.

`ln_pool_sumsq` returns 0 on every refusal and also on a real zero sum, so
this fixture prints an explicit `fallback` bit. Refusal causes in
`runtime/lean_native_rt.c` (`ln_pool_sumsq`): `w < 2` or `w > 16`; online
CPU count below `w`; a non-increasing cut (`edges[i] >= edges[i + 1]`);
the pool already active (nested entry); `pthread_create` stopping short of
`w`; a slot not published after join. This fixture also refuses before the
call when `w` is outside `2..16` or `n < 1024`.

CLI: `<mode: seq|par|fallback> <n> <workers> <iters>`
`n` and `workers` must be `< 2^64`. Anything larger is refused.
stdout:
`digest=<u64> work_units=<n> error_count=<0|1> fallback=<0|1> steady_ns=<u64>`
`steady_ns` is `IO.monoNanosNow` around the shots only.
-/

@[extern "ln_pool_sumsq"]
opaque pool (n w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt64) : UInt64

/-- Reference fold. `implemented_by` stops the C backend from inlining it
into `oneShot`, so `par` does not pay for it and clang cannot delete the loop. -/
def sumSquaresImpl (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

@[implemented_by sumSquaresImpl]
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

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

def poolSum (n workers : UInt64) : UInt64 :=
  let cs := cuts n.toNat workers.toNat
  let cut (i : Nat) : UInt64 := cs[i]?.getD 0
  pool n workers
    (cut 1) (cut 2) (cut 3) (cut 4) (cut 5) (cut 6) (cut 7) (cut 8)
    (cut 9) (cut 10) (cut 11) (cut 12) (cut 13) (cut 14) (cut 15)

/-- One shot. `sumSquares` is not bound before the match. -/
def oneShot (mode : String) (n workers : UInt64) : UInt64 × UInt64 :=
  match mode with
  | "seq" => (sumSquares n, 0)
  | "fallback" => (sumSquares n, 1)
  | "par" =>
    if workers < 2 || workers > 16 || n < 1024 then
      (sumSquares n, 1)
    else
      let par := poolSum n workers
      if par == 0 then (sumSquares n, 1) else (par, 0)
  | _ => (sumSquares n, 1)

partial def repeatShots (mode : String) (n workers left : UInt64) (acc err : UInt64) : UInt64 × UInt64 :=
  if left == 0 then (acc, err)
  else
    let (d, fb) := oneShot mode n workers
    repeatShots mode n workers (left - 1) d (err + fb)

def main (args : List String) : IO UInt32 := do
  let mode := args[0]?.getD "seq"
  let n? := args[1]?.bind String.toNat?
  let w? := args[2]?.bind String.toNat?
  let iters := args[3]?.bind String.toNat? |>.getD 1
  match n?, w? with
  | some n, some w =>
    if n >= 2 ^ 64 || w >= 2 ^ 64 then
      IO.eprintln s!"refused: n={n} workers={w} not a UInt64"
      return 1
    let t0 ← IO.monoNanosNow
    let (digest, fallbacks) :=
      repeatShots mode (UInt64.ofNat n) (UInt64.ofNat w) (UInt64.ofNat iters) 0 0
    let t1 ← IO.monoNanosNow
    let err : UInt64 := if fallbacks == 0 || fallbacks == UInt64.ofNat iters then 0 else 1
    let marker : UInt64 := if fallbacks == 0 then 0 else 1
    let steady := t1 - t0
    IO.println s!"digest={digest} work_units={n} error_count={err} fallback={marker} steady_ns={steady}"
    return 0
  | _, _ =>
    IO.eprintln "refused: n and workers must be natural numbers < 2^64"
    return 1
