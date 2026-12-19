# Tagged natural countdown

## Contract

This isolated experiment leaves production compilation unchanged. A candidate adds a prefix to one function while retaining its original blocks. The entry guard examines the low bit of the first argument's pointer image. The second argument is a 64-bit accumulator. The prefix contains no calls.

For an accepted candidate, let `step` be the supplied word expression. In the evaluator the scalar result satisfies

```text
F(0, a)     = a
F(n + 1, a) = F(n, step(a, UInt64.ofNat n))
```

All arithmetic wraps at 64 bits. Shift counts are masked with 63. The scalar case requires a tagged input word `2*n+1` with `n < 2^63`. On an even word the guard transfers to the original entry block. Its incoming state retains both argument values, memory and globals. The predecessor label changes and the guard binds registers under the reserved `cd.` prefix.

## Proved in Lean

| Question | Declaration under `LeanNative` | File under `LeanNative/` |
|---|---|---|
| Does the witness extracted from the original pass independent checks on both modules? | `Countdown.Continuation.reconstruct_sound`, `Countdown.Continuation.certify_sound` | `Proofs/Countdown/Reconstruct.lean`, `Proofs/Countdown/Certificate.lean` |
| What happens to the input reference on a successful modeled call? | `Countdown.Continuation.run_owned`, `Countdown.Continuation.exec_owned` | `Proofs/Countdown/Continuation.lean` |
| Does the caller receive the source result given fold equality and the runtime model? | `Countdown.Continuation.certified_call` | `Proofs/Countdown/Certificate.lean` |
| Does an accepted splice return the source result on tagged scalar inputs given fold equality and initialized globals? | `Countdown.Composition.splice_exec_source` | `Proofs/Countdown/Composition.lean` |
| What does function acceptance fix? | `Countdown.check_true_facts`, `Countdown.check_true_params_distinct` | `Backend/CountdownTarget.lean` |
| What does module reconstruction preserve? | `CountdownSplice.splice_accept_shape`, `CountdownSplice.splice_refusal_bytes` | `Backend/CountdownSplice.lean` |
| Do generated instructions implement the word expression? | `Countdown.countdown_body_correct` | `Proofs/Countdown/Word.lean` |
| Does the loop terminate with the required result? | `Countdown.Fold.loop_fold` | `Proofs/Countdown/Fold.lean` |
| Does the sample source loop equal the candidate fold for every count and seed? | `Countdown.SourceProof.Tests.verified` | `Tests/CountdownSourceProof.lean` |
| Does the sample loop satisfy the fold for the step pinned in the binding test? | `Countdown.Binding.Tests.verified` | `Tests/CountdownBinding.lean` |
| Which branch executes? | `Countdown.Checked.checked_dispatch` | `Proofs/Countdown/Checked.lean` |
| Does argument binding give the same scalar result? | `Countdown.Function.checked_execFn_odd` | `Proofs/Countdown/Function.lean` |
| Does the tagged reference machine agree? | `Countdown.Bridge.bridge_dispatch` | `Proofs/Countdown/Bridge.lean` |

The function theorem requires successful global initialization. Its fuel is `2*n+4+k` for any natural `k`. The bridge compares the block evaluator with the reference machine given at least `n+2` reference steps. The heap and memory conclusions concern their respective models.

## Concrete tests and counterexamples

In [Witness.lean](../LeanNative/Proofs/Countdown/Witness.lean), `Witness.RefinesOn` requires the scalar result at every sufficiently large fuel. It quantifies over seeds, scalar counts and call oracles. This relation is scoped to the LLVM evaluator.

- `witness_refines` and `witness_run_n2` cover an accepted addition step. Counter 2 and seed 0 produce 1.
- `guardMutant_not_refines` refutes a reversed entry predicate. Counter 1 and seed 0 reach the slow sentinel instead of returning 0.
- `bodyMutant_not_refines` refutes a backedge that keeps the old accumulator. Counter 2 and seed 0 return 0 instead of 1.

In `Tests/CountdownExecution.lean`, pointer 5 encodes two iterations. Starting at 8 with XOR of the accumulator and predecessor gives 9 after using predecessors 1 and 0. Reusing the initial counter twice gives 8. The even sentinel on pointer 4096 and seed 71 returns 4025 by subtraction, exposing argument order.

`Tests/CountdownMatch.lean` covers the LNIR0 skeleton and budgets. `Tests/CountdownSplice.lean` exercises reconstruction and the retained function on a parsed fixture. These guards are finite tests. The slow validator admits at most 64 instructions and 64 expanded nodes, a stricter limit than the matcher.

## From source equality to the selected function

`Countdown.Composition.splice_exec_source` connects an accepted module splice to the function selected by symbol in the output module. It requires successful initialization of that module's globals and a proof that the supplied source function equals the fold for the supplied word expression on every count and seed. For tagged scalar inputs, every external oracle and fuel `2*n + 4 + k` with natural `k`, the evaluator returns the source result.

`Tests/CountdownComposition.lean` applies this result to a sample proof and a module whose retained body is a sentinel. It also checks a counterexample. Replacing the step with addition still passes the structural splice check. At count 1 and seed 1 the selected function returns 1 while the source returns 33, refuting the required fold equality. The example covers scalar execution only. It does not derive the word expression from a production compilation.

## Source proof example

The untrusted builder in `Proofs/Countdown/SourceProof.lean` attempts induction on the count with a fixed set of simplification rules. The builder calls the kernel directly before registering the resulting theorem for a specific function and word expression. The sample proof covers all natural counts and UInt64 seeds. The tests exercise a changed base case, a wrong predecessor, an incomplete unfolding list and a changed shift. The builder alone gives no evidence that the compiler emitted the selected expression or that the caller supplied a bounded input.

`Driver/CountdownAttributes.lean` requires two successful matching observations. It rejects `implemented_by` and `extern` on local declarations and any `csimp` replacement for an observed name, including imported operations. The example uses its list of local definitions for unfolding. That list can include generated recursion helpers. It does not certify that every definition belongs to the supported step language.

## Unchecked obligations

- `Driver/CountdownSource.lean` compares fresh observations within a pinned imported environment. It does not authenticate that environment, capture all compiler attributes, or prove that erasure, inlining and rewriting preserved the source.
- `Backend/CountdownMatch.lean` and `Backend/CountdownSlow.lean` perform structural checks. The caller must bind the supplied expression to the original typed declaration, runtime calls, target ABI, annotated module and serialized bytes.
- The model assumes a valid Lean Nat argument and an integral 64-bit pointer image preserving the tag bit. An odd pointer image alone cannot establish Nat provenance.
- The even dispatch theorem ends at transfer. The separate continuation proof assumes the runtime model below. Its fuel bound gives no native stack bound.

## Outside scope

There is no machine-code theorem, compiler activation, performance guarantee or claim of improved timings. The C runtime, LLVM optimizer, linker and hardware remain external to the evaluator proof.

## Retained declaration replay

`Proofs/Countdown/Binding.lean` checks a live source snapshot, local impure identity,
owned parameters, recursive callee and self signature. It validates raw ingest before
reconstructing the default DAG proposal and four passes. The retained declaration
must match exactly. The test rejects a second recognizable declaration with different step syntax.
The elaboration test checks the binding. The kernel checks the resulting source fold theorem.
The test supplies a same-environment snapshot and a proposed module. The theorem covers
the source fold only. Authentication of imported definitions, package identity,
actual hybrid classification, emitted bytes and heap execution remain open.

`Binding.replayFrom` runs extraction in a fresh compiler state using the original
environment. The proof environment must independently pass the source snapshot
and dependency checks. The test adds a local compiler rewrite only on the proof
side and requires refusal. On success, the proof builder registers the theorem
in the private proof environment, checks its axioms and audits its dependency cone.
Discard the private environment on any failure. The caller must pin both environments.

## Supported source steps

`Driver/CountdownStepSyntax.lean` checks the pinned elaborator's two-equation
`Nat.brecOn` and `Nat.casesOn` structure. It locates the auxiliary definitions
by their positions in the term. The base returns the seed. The successor permits
word lets before one tail application, with the predecessor used through
`Nat.toUInt64`. A bounded, acyclic source snapshot supplies all local helpers.
Each must take one or more explicit UInt64 arguments and return UInt64. Every
call must be saturated. The syntax check accepts standard UInt64 literals,
addition, subtraction, multiplication, XOR and left shift. The separate source
proof still has to establish the exact argument order, constants and step equality.
Unsupported elaborator shapes are refused. This check is inert.

`Tests/CountdownStepSyntax.lean` covers shared helpers, a changed base, a changed
predecessor, dead division, an imported operation, a non-tail call and a custom
addition instance.

## Observation before lowering

`Driver/CountdownBeforeLowering.lean` accepts a caller-initialized, pinned header
environment. It elaborates a private copy of each parsed definition with the
noncomputable modifier, preserving the original syntax of types and bodies.
It requires empty base, mono and impure LCNF tables. This is a separate observer
for trusted definition-only input with Init imports, limited to 255 commands
including module documentation, and at most 64 distinct requested roots.
The normal compiler still sees the original input. The caller must provide
the matching module name, header and toolchain. The table alone does not
authenticate its origin.

`Binding.replayCaptured` requires exactly one row for module, declaration and
binder zero, then checks the observation against ordinary elaboration and
replays the source theorem. Unsupported input or missing evidence must keep
the original output. No production path calls this diagnostic.

`Tests/CountdownBeforeLowering.lean` checks matching elaborations, stale and
unrelated edits, unsupported input and missing, duplicate or wrong keys.
`Tests/CountdownBinding.lean` checks rejection at the replay boundary.

## Internal scalar reentry

`Function.checked_runCall_odd` covers an internal C-convention call resolving to
the checked function with a tagged scalar predecessor and a word seed. It uses
the caller's current memory and globals, returns the fold in the requested
register and preserves the remaining caller state. The fuel bound is for the
LLVM evaluator. The theorem begins after the runtime calls and the arithmetic
that supply both arguments. It leaves heap representation, generic execution,
ownership and native stack bounds open. The composition test checks destination
replacement, insufficient fuel and a mismatched calling convention.

## External dispatch

`Runtime.wrapper_call` derives the positive-fuel lookup rule from
`Runtime.check` on the module being executed. None of the five required
symbols resolves to an internal function, trap or intrinsic. The result still
depends on the supplied oracle, including its memory update and possible
failure. ABI checking alone gives no equation for a C implementation.

## Heap ownership model

`Ownership.Own` accounts for one canonical Nat reference in addition to
a frame of existing references. Heap payloads are arbitrary natural numbers.
`Fresh` requires an immediate or a new nonzero even address free in the
whole input store. `release_after_sub` proves that after such a predecessor
is returned, releasing the original heap counter leaves just the frame and
one predecessor owner. It preserves any other references to the original.
The boundary tests cover the largest immediate, a shared counter whose
predecessor exceeds 64 bits, and rejection of an occupied address.

This model assumes the subtraction transition and availability of space.
It gives no runtime memory representation, oracle, execution or stack theorem.

## Primitive assumptions and consistency witness

`Primitives.Model` fixes one frame and external oracle. It requires a unique
represented store for each represented memory, a client predicate and five
primitive laws. The subtraction law assumes capacity for every represented
heap input with one owner above that frame. `lowWord` is an explicit external
assumption about conversion only. `predecessor` composes subtraction, release
and conversion and proves the ownership postcondition. It leaves equality,
boxing, caller instructions and the recursive transition to later proofs.

`Tests.shared_witness` provides a joint model with a shared first heap value.
It uses one private byte for a count and preserves the client's byte at 32.
This small model demonstrates consistency for that boundary. It models no
general allocator or C heap. A missing subtraction response yields the
evaluator's unmodeled-call error. Additional tests cover a fresh heap
predecessor at the boundary, a wrong release and a double release.

## Evaluator calls for a heap step

`Primitives.compare_zero` and `Primitives.step_calls` apply the primitive
laws through `runCallWith` at positive fuel on a module with checked runtime
bindings. They supply argument values explicitly. Each group starts at its
own caller state. The continuation proof shows how the instructions supply
these values with fresh register names, take the right branches, compute
the word expression and reenter the checked function.

`first_heap_calls` instantiates the second group on the shared witness.
`allocation_refusal` models a missing subtraction response and distinguishes
it from exhausted evaluator fuel. It makes no claim about C allocation failure.

## Heap instruction sequences

`zeroCalls_exec` and `subCalls_exec` prove execution of the two runtime
instruction lists at positive call fuel. The evaluator reads registers and
constants from the instructions. The subtraction list leaves the predecessor
pointer and converted word in their destination registers, preserves globals
and unrelated register lookups, and restores the frame plus the new owner.
The names must satisfy the stated noncollision conditions. The structural
validator still requires all names to be fresh.

The shared-input tests check the full states and reject reversed subtraction
operands and releasing the predecessor under the witness oracle. The lists
are evaluated separately. The continuation proof combines them with comparisons, branches,
arithmetic and self-call in a checked body.

## Heap comparisons and subtraction

`Primitives.slow_branch` takes the reconstructed slow entry, the equality
byte from the runtime model and two block lookups. The heap case takes
entry to b1 to b2. `slow_prefix` also executes the subtraction prefix of
b2. The remaining instructions see the owned predecessor, its low word and
all registers outside the written names. `finishSub` retains the initial
block memory for the evaluator's early return case. Ordinary fallthrough
uses the post-instruction state.

The shared-counter probe stops at a synthetic return after conversion.
It checks three versus two blocks of fuel and both reversed branch targets.
The validator still needs to supply the block shapes and lookup evidence.
This probe alone covers neither recursive calls nor native execution.

## Slow arithmetic witness

`Arithmetic.recover_ok` starts with known word values for the seed and
converted predecessor. Symbolic replay yields the same word expression
as execution of the expanded instruction list. It supports flagless add,
sub, mul, xor and shifts masked by 63. The mask temporary becomes unreadable
as a word expression. Both temporary and result writes must avoid the
predecessor pointer. Memory, globals and pointer lookup are preserved.

This is an inert proof interface. It accepts a supplied witness, with no
independent budget or full SSA discipline. Require bounded slow validation
first, exact equality with the actual arithmetic list, and equality of the
recovered expression to the checked source step. No production path calls
replay. The tests exercise the captured expression, mask and pointer
clobbers, forward references, a changed shift, operand order and wrapping.

## Checked calls on immediate and heap inputs

`Continuation.reconstruct` reads the original function and extracts the
register names, word operations and recursive call arguments. It first runs
the bounded slow validator. The extractor may omit details such as flags
because `certify` independently checks the exact instruction lists, selected
function, entire module replacement, target eligibility and runtime symbols.
It compares the recovered word expression with the supplied step. Failure
returns `none`. The caller must retain the original output on failure.

`Continuation.run_owned` uses strong induction on the natural counter. At
each heap level the model supplies one owned predecessor, including the case
where the new value is immediate. The recursive call starts at the guard
with one less unit of call fuel. The caller regains the frame and receives
the fold value in the requested register. Block and call fuel have separate
slack. The bound `2*n+4+k` suffices for every natural padding `k`.
`exec_owned` proves the top-level result given successful global
initialization. Only the internal call theorem exposes returned memory.

`certified_call` requires a proof that the source function equals this fold.
It assumes a valid input owner, sufficient allocation and the primitive laws
of `Model`. Passing the runtime symbol check does not establish those laws.
The checker does not derive ABI eligibility, authenticate the source or
prove that the original module came from lowering the supplied LNIR0.

The shared fixture crosses from a heap value of `2^63` to an immediate and
retains a second reference. The separate two-slot fixture uses an empty
frame and reuses addresses for arbitrarily large counters. It exercises
`2^63+1` and `2^64+2` with the sample source proof. The payload encoding
uses natural-number fields of the evaluator memory. Both fixtures are
consistency examples. Neither models the C allocator or its failure modes.

## Isolated selection and fallback

`Selection.selectCaptured` takes the original environment, root, side
table, retained LNIR0, stock LLVM module and explicit ABI eligibility.
It independently lowers and annotates the retained module and demands
stock equality. It derives the symbol from the root, checks the observed
source and extracts the step from the same retained declaration. It then
tries the splice. The pure `choose` function requires reconstruction and
a printer round trip. `Selection.changed` shows that any change has a
successful certificate. `Selection.refusal` proves that reconstruction
failure preserves the printed stock module.

A normal refusal during source replay or candidate selection restores the
saved proof state. Interrupts propagate. The diagnostic assumes trusted
stock and pinned environments. It checks one declaration and does not
authenticate the imported environment, the complete hybrid classification,
native runtime behavior or the bytes consumed by a linker. Production
compilation never calls it.
