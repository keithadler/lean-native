# IR-01: checked module wiring

**Sync:** `lfglabs-dev/lean-native` at `854867b9e9ff3d52f8540d691e843a9bfea72784`.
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
* `untargeted` and `preserve_position`: a missing key or unsupported first hit
  preserves the exact declaration even alongside successful rewrites. `unsupported`
  gives module identity, zero rewrites and one fallback per hit when all hits
  lack a square/add plan. `tryCheckedDataflow_unsupported` proves the local result.

**Collection:** `dataflowCandidates_mem_iff` and `dataflowCandidates_lookup_sound`
connect the driver's list and first hit to the impure extension, `env.find?`, the
definition value and `IR/LCNFIngest.lean`'s actual `mangleDeclName` for that prefix.
This covers refused hits too. No injectivity or uniqueness assumption is made.

**Separate admission API** (`LeanNative/Admission/Contract.lean`):
`admitCandidate_mutation_refused` gives an explicit error for changed plan,
dependencies, ranges, seed, body or linked fingerprints, mismatched artifact
measurements or inconsistent post-write bytes. `dispatchChecked_changed_bytes`
gives exact stock output and counts (1 stock, 0 optimized) for any changed bytes,
even on a digest collision. BuildExe does not consume these manifests. A different
valid constant seed can itself be optimized; only a stale pin must refuse it.

**Mutant-refuted:** `unguarded_mutant_refuted` charges a refused nullary declaration
as a rewrite. One charge fits the bound but disagrees with zero body differences.

**Reachable test:** `LeanNative/Tests/IR01SumSquaresWire.lean` pairs an accepted
square/add fold with refused subtraction. The counters are `(1, 1)` and input 5
returns 30 for both tested high parameter IDs.

**Executable controls:** `verification/demo_ir01_sum_squares.py` checks range,
body and dynamic seed fallback and runs a same-run artifact-pin edit check
(`mutate-bytes`) that refuses a 1-byte flip in `l_sumSquares` against the clean
run's bytes. This comparison belongs to the demo, invokes no production loader
gate, is not an independent golden pin, and does not execute the mutated copy.

**Outside the proof:** correctness of the environment, mangling collisions,
equivalence to an arbitrary original body, backend classification, linking and IO.
The semantic guarantee concerns the selected source expression, including when
the supplied list contains duplicate names.
