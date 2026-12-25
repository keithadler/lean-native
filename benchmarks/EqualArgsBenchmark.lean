/-!
# Equal-argument benchmark for `lean-native optimize`

`ratioSelf` and `modSelf` call a long chain of divisions with the same value for both arguments, so
`d = x - x = 0` and the chain is a constant. `InlineCases` inlines the chain whatever its size and
`WordPeephole` then folds it. clang `-O2` does not: the chain is over its inlining limit, and it does
not see that the two arguments are equal, so the baseline runs the divisions in every iteration.

This fixture is synthetic. The chain length is chosen to be over clang's inlining limit and under the
64-step limit of the certificate renderer. It shows that the sweep can measure and certify a rewrite
clang misses; it does not show how often such code occurs in real programs.
`HotPolyBenchmark.lean` cannot show this, because clang already reduces its cones to a single shift.
-/

/-- Twelve chained divisions; constant when `x = y`. -/
@[noinline] def ratioChain (x y : UInt64) : UInt64 :=
  let d := x - y
  let h := d
  let c := 0x91b7584a2265b1f5
  let h := (h + c) / (d + c)
  let c := 0xcd613e30d8f16adf
  let h := (h + c) / (d + c)
  let c := 0x1027c4d1c386bbc5
  let h := (h + c) / (d + c)
  let c := 0x1e2feb89414c343d
  let h := (h + c) / (d + c)
  let c := 0xc2ce6f447ed4d57b
  let h := (h + c) / (d + c)
  let c := 0x78e510617311d8a3
  let h := (h + c) / (d + c)
  let c := 0x612e7696a6cecc1b
  let h := (h + c) / (d + c)
  let c := 0x35bf992dc9e9c617
  let h := (h + c) / (d + c)
  let c := 0x7ce42c8218072e8d
  let h := (h + c) / (d + c)
  let c := 0xe4b06ce60741c7a9
  let h := (h + c) / (d + c)
  let c := 0x63ca828dd5f4b3b3
  let h := (h + c) / (d + c)
  let c := 0x9b810e766ec9d287
  let h := (h + c) / (d + c)
  h

/-- Twelve chained remainders; constant when `x = y`. -/
@[noinline] def modChain (x y : UInt64) : UInt64 :=
  let d := x - y
  let h := d
  let c := 0xc4647159c324c985
  let h := (h + c) % (d + c)
  let c := 0xb2221a58008a05a7
  let h := (h + c) % (d + c)
  let c := 0x442e3d437204e52d
  let h := (h + c) % (d + c)
  let c := 0xcd447e35b8b6d8ff
  let h := (h + c) % (d + c)
  let c := 0x9755d4c13a902931
  let h := (h + c) % (d + c)
  let c := 0x1a2b8f1ff1fd42a3
  let h := (h + c) % (d + c)
  let c := 0x51431193e6c3f339
  let h := (h + c) % (d + c)
  let c := 0x5b6e6e307d4bedd
  let h := (h + c) % (d + c)
  let c := 0xa648a7dd06839eb9
  let h := (h + c) % (d + c)
  let c := 0x25b413f8a9a021f
  let h := (h + c) % (d + c)
  let c := 0xe1988ad9f06c144b
  let h := (h + c) % (d + c)
  let c := 0xafbd67f9619699cf
  let h := (h + c) % (d + c)
  h

@[noinline] def ratioSelf (x k : UInt64) : UInt64 :=
  ratioChain x x + (x ^^^ k)

@[noinline] def modSelf (x k : UInt64) : UInt64 :=
  modChain x x ^^^ (x + k)

def runLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let a := ratioSelf (acc + n.toUInt64) 0x9E3779B97F4A7C15
    runLoop n (acc * 5 + modSelf a acc)

def main : IO Unit := do
  let iters : Nat := 200000
  let digest := runLoop iters 1
  let errCount : Nat := if digest == 0 then 1 else 0
  IO.println s!"{iters} {errCount} {digest}"
