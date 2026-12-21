# IR-01: checked module wiring

**Sync:** `lfglabs-dev/lean-native` at `8a8f5390179a1af5f76a25a456855c9f35a88000`.
`LeanNative/Proofs/Dataflow/WireSoundness.lean` reasons directly about
`LeanNative/Driver/BuildExe.lean:wireCheckedDataflowModule` and its local `go`,
using `LeanNative/Proofs/Dataflow/CheckedSoundness.lean`.

**Kernel-checked** (names below share the `wireCheckedDataflowModule_` prefix):

* `decls_length`: same length, module name, extern signatures and constant reads.
  Each position keeps its name, parameters, return type and recursion flag.
* `decl_sound`: each position is unchanged or uses the first matching expression.
  A change witnesses a successful checked candidate. For every UInt64 input,
  the normalized expression and output body return the same seeded sum of squares
  under the recognized evaluator and `OmniEval` with the original parameter binding.
* `stats_bound`: total attempts equal declarations with a name hit, at most the
  declaration count. Rewrites count precisely the zipped body differences under
  production `!=`. `code_bne_self` covers nested alternatives and defaults.
* `empty_cands` and `fallback_preserves`: no candidates means an identical module
  and zero counters. Refusal of each selected candidate means identity and zero rewrites.

**Mutant-refuted:** `unguarded_mutant_refuted` charges a refused nullary declaration
as a rewrite. One charge fits the bound but disagrees with zero body differences.

**Reachable test:** `LeanNative/Tests/IR01SumSquaresWire.lean` pairs an accepted
square/add fold with refused subtraction. The counters are `(1, 1)` and input 5
returns 30 for both tested high parameter IDs.

**Outside the proof:** candidate collection and source-to-symbol association,
equivalence to an arbitrary original body, backend classification, linking and IO.
The semantic guarantee concerns the selected source expression, including when
the supplied list contains duplicate names.
