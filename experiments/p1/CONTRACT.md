# P0 contract: one checked parallel interface (draft 23, 23 December 2026)

Base `dba20249`, Lean 4.36.0, x86-64 Linux, glibc. Author: Opus 5.6 (Anthropic), so no Anthropic vote counts.
Status: DRAFT for design approval. Nothing is on main and nothing goes through `build-exe` yet. The Lean files named below compile and use only `propext`, `Classical.choice`, `Quot.sound`.
Replaces draft 22, which Grok (`325e4075`) and MiniMax (`363a40fa`) sent back with one blocking finding each. The last sections list each objection to drafts 20 to 22 and what was done. The acceptance test exists (`e2e/`, by Sonnet, a different author from the checkers'); this draft fixes the interface it needs.
**Merge condition:** the user approves the trust text, the quoted lines in `TRUST-ASSESSMENT-9.md` (word for word those of draft 8). They have been asked and have not answered. The trusted-file limit, lint, cache policy and proof gates stay as they are.

## Goal
An unchanged Lean fold goes through `lean-native build-exe`, and its loop runs on W threads. Generated code starts and joins them through libc. No C is written or changed.
P1 through `build-exe` covers the sum of squares, the only loop the existing recogniser accepts. The interface takes any term `e(n, i)` on words. A second program, the unchanged benchmark `divisor_sum`, runs through the same Lean functions outside `build-exe`; it enters the product with a recogniser or the replacement gate, under its own approval.

## Emitted code
For a declaration `f : i64 -> i64`, a term `e`, a static W and `minN`, three declarations replace `f` (`parallelParts`):

| Declaration | Meaning |
|---|---|
| `f__seq` | `lower (seqK e)`: `acc := acc + e(n, i)` for `i < n`, from 0 |
| `f__par_worker(args)` | the same loop from `k*(n/w)`, `n/w` turns; the last chunk runs to `n`. `args` = (n, w, k), three `i64`, no pointer fields |
| `f` | `n < minN`: call `f__seq`. Else start W chunks, join in order, add the results |

A refused start runs that worker on the caller. A failed join calls `abort`.
LLVM code gets three small fixed functions per `f`: `f__par_start` (what a thread runs), `f__par_spawn`, `f__par_join`. Only they use `pthread_create`, `pthread_join`, `abort`. The worker contains no call at all: its three argument reads become aligned loads at bytes 8, 16, 24 (`loadArg`). `LLVMLower` does not change.

## Compiler rules
1. **Options.** `--dataflow-workers=W`. Absent or 1: off, output unchanged, no thread. 2 to 16: on. Errors that name the flag: any other value, the form without `=`, giving it twice, no `--enable-dataflow`, a backend other than `hybrid`, `--lto=thin`, a host other than x86-64 Linux with glibc (`build-exe` has no option for another target), `--opt` given twice or not one of `-O0` to `-O3`. The value is one of the texts `1` to `16`: no sign, space or leading zero. All these errors hold whenever the flag is given, W = 1 included. They end the build with a status above 0 and no output file.
2. **Recognition, before the optimizer.** Where the existing recogniser accepts the source definition with the plan `fusedMapReduce _ 0 square u64Add` (start value 0 only), the body becomes that of `lower f (seqK sqE)` instead of the fixed loop used today. Same place, same evidence: the source definition, not the LNIR body, is what the recogniser reads. Proved: `markPar_sound` in `Recognise.lean` (the source definition evaluates to what the written loop returns, in any program and heap).
3. **Order.** Ingest validation; rule 2, with `recursive := true` on `f` so that `inline-cases` does not copy it into callers; `optimizeModuleCore`; **clear the mark** (`recursive := false` on `f`, nothing else), since rule 4 compares with `lower f (seqK e)`, which has none; `closeNativeCone`; `installPar`; LLVM code; the LLVM check. Neither the optimizer nor `closeNativeCone` runs after `installPar`. `evidence/order/` runs this order on the unchanged source (without `closeNativeCone`): with the mark cleared all steps accept, with the mark left on `installPar` refuses, and without any mark the caller loses its call of `f`.
4. **Install.** `installPar m f e W minN` refuses unless the declaration it replaces is, **as exact code, `lower f (seqK e)` for the same `f` and `e`**. So the optimizer must have left the loop alone, and nobody has to trust that it did. It does for sum of squares and `divisor_sum` (`OptFix.lean`); for a term with a constant factor 0 it does not, and the build stays sequential. Also refused: a name that occurs twice, a taken helper name, a reserved operation name, an `externSigs` entry of `f` with another type (one with its exact type is dropped).
5. **Final LNIR0 check, `parOk`:** the three declarations are there as exact code; names are unique and not reserved; **no other declaration names `f__seq`, the worker or a thread operation, in a call or as an address (`fnAddr`); nothing outside the declarations names those or `f`** (`sitesOk`). An `LNIR0.Module` holds symbol names in exactly these places: declaration names, called names, `fnAddr`, names in `externSigs`, wrapper names in `constReads`, and the C type and C expression of a `constReads` entry, read here as a list of C identifiers (`outsideNames`). All are covered; `Param.name` and `moduleName` are not symbols. `lowerPar` compares the names of the fixed functions and of the three libc functions with the same list. `installPar` gives its result only if this holds. When it gives none, the driver evaluates `parOk` on the candidate module once more, only to name the reason: `parOk` if that is false, else `install`.
6. **LLVM check, `threadsOk`,** on the module that is printed, after `verifyModuleRoundtrip`:
   - `f`, `f__seq` and the worker are the lowering of exactly those declarations, with only the changes above;
   - the three fixed functions and the three libc declarations are exact; names are unique over functions, externals and globals;
   - no other function or global names the libc functions or the helpers, called or not; each fixed function names only what it needs;
   - every symbol a function names is defined or declared in the module, and none is a thread operation of LNIR0;
   - the worker has one pointer parameter, used only for the three loads, and otherwise only `i64` arithmetic without flags, comparisons, choices, branches and a word result: no call, store or allocation;
   - `f` calls only `f__seq`, the worker, spawn, join and four runtime functions (allocate, set word, get word, release), without attributes;
   - every division in `f`, `f__seq` and the worker has the zero test and the right value for zero. Divisions elsewhere come from the existing code generator, as in a sequential build;
   - every call of `f` in the module passes one `i64`, takes an `i64`, and has the C convention and no attribute; triple and data layout are those of x86-64 Linux.
7. **Link check.** The object and the executable, taken from the cache or not, are checked with `nm`: the helpers are defined once, in our object; the three libc functions are undefined there and are bound to `GLIBC_*` versions in the executable; no other input defines them. The check is `parLinkOk : ... -> IO Bool` in `LeanNative/Driver/`. Written with the product.
8. **Any failure in 4 to 7** discards the candidate and all files made from it, and builds again from the module as it was before rule 2: the same output as without the flag. The receipt names the reason. Nothing is published or written to the cache before 7 has passed. Outputs are published by rename; both `escJson` escape everything below U+0020.
9. **One candidate per module**, the first accepted in declaration order.
10. **Start-up actions.** A module with `[init]`, `[builtin_init]` or an argument-less `initialize` is refused for this path.
11. **Where checks live.** `parOk`, `installPar`, `lowerPar`, `threadsOk` go to core modules; proofs import them. The lint rule stays. `installPar`, `parOk`, `threadsOk` and `parLinkOk` have exactly one definition each, and no theorem about them is in a module that the compiler binary needs, so test 8 can build a compiler with one of them changed.
12. **Cache keys** contain W, `minN`, the interface version and the helper bodies. Cache policy does not change.
13. **`minN`** depends on W, as the trust assessment says ("must depend on W"): 65,536 for W = 2 to 4, 262,144 for W = 5 to 16. W = 1 has none. It is a cost rule taken from the table below, not a condition of correctness.

## What is proved, what is not
| Statement | State |
|---|---|
| for every pattern of refused starts the parent returns the sum of the chunk totals; no thread is left; the caller's cells are a permutation of what they were (`chunks_ok`, `parallel_ok`) | proved |
| the chunk totals add up to the sequential total (`cuts_ok`) | proved |
| `f__seq` and the replaced loop return `(seqK e).value [n]` with the heap unchanged, and run at all only on one `i64` word (`seq_computes`) | proved |
| **whole module** (`installPar_observes`, `Refine.lean`): if `installPar m f e W minN = some m'`, then for all code, from a well-formed heap, everything observable of a run with `m` (result and the objects at given roots, not addresses) also holds of the run with `m'` | proved |
| `sitesOk`, `namesOk` say what they should (`sitesOk_iff`, `namesOk_iff`) | proved |
| copies of the two sources equal their loops (`sumSquares_eq`, `divisorSum_eq`) | proved, about copies, not about the ingested programs |
| rule 2: the recognised source definition evaluates to what the written loop returns (`markPar_sound`) | proved |
| the ingested declaration of `f` means what its source definition means. Rule 2 replaces its body, so nothing rests on this for `f`; for the callers it does. That the source definition the recogniser read is the one the program was compiled from is trusted, as today with `--enable-dataflow` | as today, no theorem |
| the optimizer keeps the meaning of the other declarations | as today, for sequential builds too: `optimizeModuleCore_refines_of_passes`, conditional on its eight pass premises. P1 adds nothing |
| `closeNativeCone` | removes declarations only (`cone_sublist`); as today |
| `lowerPar` and `threadsOk` imply clause (5) of the trust text | **no theorem**; LLVM code with calls has no semantics here. `threadsOk` is a tested check: 29 changed modules are refused |
| the program's ordinary external functions satisfy `Ordinary`, `ExternDet`, `ExternSerial` and `ExtRename` (next paragraph) | **ASSUMED**, proved for no concrete runtime. `Ordinary` follows from the names once `installPar` accepts, if `E` answers only for `externSigs`; the other three are assumed today for the optimizer's theorems too |
| link check (rule 7), discard and rebuild (rule 8) | not written yet; tested by acceptance test 8, no theorem planned |
| stack needed by a worker (check 9 of the assessment) | not measured yet; assumed by clause (6) |
| LNIR0 to LLVM, clang, libc, the operating system | trusted, as in `TRUSTED.md` plus the new text |

**Conditions of `installPar_observes`.** The ordinary external functions `E` are deterministic, respect renaming of addresses that are new in the run (`ExternDet`, and `ExtRename` at the first free address of the initial heap; the pass theorems assume `ExtRename` at every address, for example `EmitContinuity.lean:1162` on main) and are serial (`ExternSerial`); `E` gives no meaning to the thread operations or the two helper names (`Ordinary`). The thread operations are added to `E`, they do not replace it. The theorem needs no premise about calls: callers may call `f` from any reachable state, and `Calm` follows from the well-formed heap.
It is one direction: what the sequential module guarantees, the parallel one guarantees. `OmniEval` covers all outcomes and termination, so the parallel module also ends and does not get stuck.

## Evidence and receipts
- **Build receipt**, in the file of `--backend-receipt`: `dataflow_parallel: [{decl, worker, schedule: "static", workers, min_n}]`, written from the final module after rule 7, and `executable_sha256` in lower-case hex. `decl` and `worker` are the symbols as `nm` prints them. It says "compiled", never "ran".
  If W >= 2 was asked for and the program has no parallel loop, the list is empty and `dataflow_parallel_refused` is one of `recognition`, `startup` (rule 10), `install`, `parOk`, `lowerPar`, `threadsOk`, `link`, `stack` (the machine code of the thread function may need more than 1024 bytes, or the check cannot tell): the first check that refused.
- **Run receipt** comes from outside: `verification/demo_par_sum_squares.py` runs the program under an `LD_PRELOAD` observer. Fields: executable digest, symbol of the start routine, schedule, configured W, n, threads started, starts refused, chunks run by the caller, joins, return code. The schedule cannot be observed; it is copied from the build receipt and marked so. Chunks run by the caller can be seen at `-O0` only: at higher levels clang puts the worker's code into the caller, and the field is `null`. Runs under the observer are labelled `instrumented`; correctness runs without it are required as well.
- The observer counts only threads whose start routine is in our executable. Lean's runtime starts and joins two threads of its own before user code; draft 20 counted those by mistake.
- `artifacts/roadmap-dec19/ROADMAP.md:60` asks for symbol, schedule and worker count: the two receipts together give them.

## Performance
`divisor_sum`, unchanged source, code from `ParLower.lean`, `-O3`, i7-7700 (4 cores, 8 threads), median of 9, speedup over our own sequential code (`evidence/div/timing.txt`):

| n | sequential, us | W=2 | W=3 | W=4 | W=8 | W=16 |
|---|---|---|---|---|---|---|
| 16,384 | 43.4 | 0.78 | 0.63 | 0.57 | 0.23 | 0.12 |
| 65,536 | 167.9 | 1.34 | 1.67 | 1.47 | 0.81 | 0.43 |
| 262,144 | 670.1 | 1.68 | 2.32 | 2.77 | 1.94 | 1.53 |
| 4,194,304 | 10,714 | 1.99 | 2.94 | 3.89 | 3.52 | 3.37 |

- **Sum of squares gets no speedup.** At `-O1` to `-O3` the clang shipped with Lean 4.36.0 turns loop and worker into a formula (`evidence/clang/`: no loop is left in the worker). P1 claims that its threads ran and the value is right, nothing about its speed.
- The table is about our own sequential code. The expert C program loops only to the square root of n, so threads alone cannot reach it.
- The sequential path stays the default. The crossover per W is published with machine and commit.

## Acceptance test (written first, by someone else, fails on the base)
Programs: the unchanged sum of squares, and refused variants: start value 1, `acc - x`, another range, a spoiled helper body, another declaration that calls a helper, one that takes the address of a helper or of a thread operation.
1. `build-exe` with W = 1, 2, 3, 4, 8, 16, run without the observer: 4,194,304 gives 6,148,905,895,144,194,048. Size is a run-time argument. Also n = 0, 1 and `minN` - 1, `minN`, `minN` + 1.
2. With the observer, W >= 2, at n = `minN`, `minN` + 1 and 4,194,304: exactly W starts of `f__par_start` and W joins, all threads different. A meeting point holds the workers until all have started; it gives up after 10 seconds and the test fails.
3. For every chunk the observer records `(n, W, k)` and the unmodified word returned. An independent oracle in Python computes each chunk total.
4. One result word at a time is changed by a known amount; the total must change by exactly that.
5. Starts are refused at every position (all 16 patterns for W = 4, six for W = 16). For each run: the refusal really happened, only accepted starts were joined, right value; at `-O0`, where the worker is a call, also that the refused chunk ran on the caller exactly once. The same under a real process limit. A machine that cannot set one fails the test, it does not skip it.
6. A failed join: `abort` is called from our executable, no result is printed.
7. **Zero starts** for: flag absent, W = 1, n = `minN` - 1, a refused variant.
8. **Disable tests:** a build without the install step, one whose `parOk` refuses, one whose `threadsOk` refuses and one whose link check refuses must each still give the right value, and fail test 2 for that named reason; no parallel entry in the receipt, no file of the rejected attempt left.
9. A second build from the cache passes the same checks. Refused option forms name the flag.
10. No new entry in the trusted-file list; `lean-native lint` and the axiom audit pass.
11. What a program outside the compiler cannot provoke is tested on the Lean functions and the driver, by someone other than their author: the other refusals of rule 4, publication by rename and `escJson` (8), two candidates in one module (9), start-up actions (10), interface version and helper bodies in the cache keys (12).

The variants with a spoiled helper or a helper's name elsewhere cannot be written in Lean source, since users cannot name the helpers. The test spoils the module that `parOk` receives, in a private copy of the compiler.
These tests cannot show the absence of a data race; clause (5) of the trust text carries that.

Already run on the campaign programs (`evidence/faults/`): 51 checked runs for test 5 (without the process limit), 6 and the threshold, for both programs; no miss. Earlier "failed join" evidence (draft 20) was about Lean's own threads and is withdrawn.

## P2 and P3
P2: `args` gets the borrowed buffer; its count is raised before the first start and lowered after the last join; the worker rule gains borrowed reads; two result words. P3: four result words and a separate write rule. Both change the start rule and clause (5), so each needs its own review and trust text. Options, receipts, install order and observer stay.

## Files and governance
No change to `runtime/**`, `turbo-lean.toml`, the lint or the limit. `TRUSTED.md` changes by the approved text only. Protected: `TRUSTED.md`, `LeanNative/Proofs/AxiomAudit.lean`, `LeanNative/Semantics/**` if the rules go there.
Three non-author families and a Spec Brief are required. Reviewers today: Grok and MiniMax. The provider's policy filter blocked Astra on draft 21; it was not asked again. Carbon's launcher is broken. The merge also needs one of Astra, Fable or Carbon, so P1 can be designed, written and tested, but not merged, until one of them can review.

## Answers to the review of draft 20
| Objection | Answer |
|---|---|
| Astra 1: rule 2 must be observational replacement with the same `(f, e)` throughout | rule 4 (exact code) and `installPar_observes`; recognition happens where production does it and is proved (`markPar_sound`) |
| Astra 2: ordinary externals, reachable states, whole program | `installPar_observes`; `closeNativeCone` now runs before the install |
| Astra 3: the worker called the runtime | no call left; `threadsOk` refuses any |
| Astra 4, Grok: exact operation sites, printed functions, link inputs, discard before publication | `sitesOk`, `threadsOk`, rules 7 and 8 |
| Astra 5, Grok: tests | tests 2 to 9 |
| Grok: table text, receipt text, `minN` | corrected above |

## Answers to the review of draft 21
| Objection | Answer |
|---|---|
| Grok: `g` returns `fnAddr "thread_join"`; `parOk`, `lowerPar` and `threadsOk` accepted it | correct, reproduced. `sitesOk` read only the called names, and `lowerPar` removed the declaration of `thread_join` before `threadsOk` looked. Both checks now refuse it: `parOk` in `evidence/FnAddr.lean` (before and after; its last column is empty because `lowerPar` asks `parOk` first), `threadsOk` alone in `ParLLVMCheck.lean:165-170`. Such a module would not have linked; rule 5 was violated all the same |
| Grok: duplicate names, shifts and casts accepted | withdrawn by the reviewer after evaluation |
| MiniMax F3: divisions in other functions are not checked | right; rule 6 and check 8 now say which functions are meant. Those of other functions are not changed by P1 |
| MiniMax F4: calls of `f` with another convention, attribute or type were accepted | correct; `threadsOk` now looks at every call of `f` (5 new negative cases, one control) |
| MiniMax F1: the conditions on `E` are proved for no concrete runtime | new row, ASSUMED |
| MiniMax F2: `ExtRename` was needed for one address only | theorem weakened, text corrected |
| MiniMax F5, F6, F9: triple; sizes in test 2; missing rows | added |
| MiniMax F7, F8: outdated statements in the assessment, logs not in the pack | `TRUST-ASSESSMENT-9.md`; the logs are in `evidence/raw`, `evidence/ctl`, `evidence/clang` |
| Grok: receipts do not have all fields of the trust assessment yet ("Exit test") | right; they are written with the product, not a condition for the design |

## Answers to the review of draft 22
| Objection | Answer |
|---|---|
| Grok 1: `parOk` and `threadsOk` accept a `constReads` entry named like a helper | correct, reproduced. `installPar` refused it, the check of the finished module did not. The same held for `externSigs`, and for the C text of a constant, which nothing looked at. This was the third gap of one kind (names, addresses, constants), so rule 5 now lists every place of an LNIR0 module that can hold a symbol name, and `sitesOk` covers the list (`evidence/names/`, before and after) |
| MiniMax B1: rule 3 said "restore the mark", rule 4 needs it cleared; every build would have been refused | correct, reproduced. A mistake in the text; no Lean change. `OptFix.lean` ignores the flag and could not show it, so `evidence/order/` now runs the steps in order |
| MiniMax N1, N2, question 4: `FnAddr.lean` cited for more than it shows; rule 8 ambiguous; a missing row | corrected |
| Grok 2: `workerFnOk` does not read parameter attributes | no change: the worker is compared with the lowered one as a whole, and an added `noundef` is refused, as the reviewer found |

## Answers to the author of the acceptance test (`e2e/verification/INTERFACE.md`)
| Gap in draft 22 | Answer |
|---|---|
| refused chunk "ran on the caller once" cannot be seen at `-O3` | counted at `-O0`; `null` otherwise |
| no wording or place for the refusal reason; receipt file, digest field, mangled names; name of rule 7's check | fixed in rules 5, 7, 8 and "Evidence and receipts" |
| "without install" and "`parOk` refuses" need separate reasons | rule 5 |
| "another target", W = 1, spellings, `minN` for W = 1 | rules 1 and 13 |
| the schedule is copied, not observed | said so |
| rules tested by nobody | test 11 |

State of the test: on the base 1 of 9 passes (test 1, where the flag is ignored and the build is sequential), the others fail as they should. On stand-ins written by its author the harness finds each planted fault, 38 of 38, repeated by the coordinator. That says nothing about the product.

## Questions for reviewers
1. Does `installPar_observes` say what the table claims? Are its conditions on `E` acceptable? Build it (`build.sh <lean>`) and try to break it.
2. Find a printed module that `threadsOk` accepts and that violates clause (5), or parallel code that rules 3 to 8 link without `installPar_observes` covering it.
3. Can any acceptance test pass while the parallel path is off?
4. Is an open or trusted step missing from the table?
5. Does the test in `e2e/` test what this contract says? Name a wrong product that passes it.
6. START PRODUCT CODE on this contract: YES or NO? (Merging stays blocked by the user's answer and the third family.)
