import LeanNative.Driver.Par
import LeanNative.Roadmap.Par.ParDivisor

/-! # `divisor_sum` through `buildParallel`, with no recogniser

The loop term `ThreadRules.divE` is named by hand; `divisorSum_eq` proves it equals the source text of
`divisorSum`. Nothing checks here that the program's `divisorSum` is that text.

Usage: lake env lean --run experiments/p1/divisor/Build.lean SRC OUT W -/
open LeanNative.Driver LeanNative.IR

def pickDivisor : Par.Pick := fun _ m => do
  let f := LCNFIngest.mangleDeclName "" `divisorSum
  let _ ← m.decls.find? (·.name == f)
  some (f, ThreadRules.divE, { LeanNative.Replace.lower f (ThreadRules.seqK ThreadRules.divE) with «recursive» := true })

def main (args : List String) : IO UInt32 := do
  let [src, out, w] := args | IO.eprintln "usage: SRC OUT W"; return 2
  let some W := w.toNat? | return 2
  match ← Par.buildParallel src .hybrid .x86_64 "off" "-O3" out W id pickDivisor with
  | .ok (_, _, json) => IO.println json; return 0
  | .error reason => IO.eprintln s!"refused: {reason}"; return 1
