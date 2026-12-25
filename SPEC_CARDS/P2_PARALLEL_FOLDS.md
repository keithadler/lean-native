# P2: a fold over a byte array on several threads

**Covers:** `LeanNative/Transform/ParFold.lean`, `LeanNative/Proofs/Par/Fold/**`,
`LeanNative/Proofs/Par/{Adler,MarkFold}.lean`, and the `fold` case of the files of [P1](P1_PARALLEL_LOOPS.md).

An unchanged Lean Adler-32 over a borrowed `ByteArray` goes through the `build-exe` options of P1. Schedule, start,
join, checks and receipt are those of P1: a `Plan` is `sum` or `fold`. The parent gives each worker the address of the
first byte as one more word. Threads are used from 65,536 bytes for W up to 4, 131,072 for W up to 8, else 262,144.

**Family.** One to three components of the state, each step a linear form of the state plus a function of the byte,
modulo m. With step matrix A and N = A - 1, N*N must be 0 modulo m. A chunk of L bytes with result r from the zero state
is joined by `s'_i = (s_i + r_i + L * sum N_ij s_j) % m`. The state is packed into one 64-bit word, so m is at most 2^32
for one or two components and 2^21 for three. Each start value is a literal below m.

## Proved (kernel-checked, in `AxiomAudit`)

| Statement | Theorem |
|---|---|
| Joining chunk results in order gives the sequential fold | `ThreadRules.Fold.join_law`, `Fold.chunks_law` |
| The definition written back from the plan means the fold of the model | `ThreadRules.Fold.source_den` |
| In an LLVM module that `threadsOk` accepts, a call of `f` returns the value of the fold and keeps the caller's memory, for every pattern of refused starts, **under the premises below** | `ThreadRules.LL.threads_ok_fold` |
| That value is the meaning of the written-back source | `ThreadRules.fold_module_source` |
| For Adler-32 it is `adler32 d` | `ThreadRules.adler_module` |

`threads_ok_fold` assumes, and `threadsOk` does not check:

* `Arr`: the argument is an initialized `ByteArray` object in one live block, aligned to 8, with fewer than 2^63 bytes;
* `Heap`: the caller's memory is well formed;
* `Runtime` and its `Room`: Lean's allocator behaves as specified and has enough free memory for the threads' data;
* `Threads`: thread start and join behave as specified;
* `gl.lookup (startName f) = some a`: the symbol table gives the start function the address `a` that `Threads` is about.

## Refused (tested)

`ParCheckTests`: swapped, missing and doubled chunks, folds without a joining law, changed LLVM modules. A fold without
the law is refused as `join`, any other loop as `recognition`; it is then built sequentially.
A fold is also refused as `recognition` if the code stock compiled for it calls anything but word operations and the
byte loop's own (`ThreadRules.quiet`), so one that prints with `dbgTrace` or waits stays sequential and still does so.
`verification/par-bytes/check.py` and `StockCodegenWorkerTests` build such folds.
A definition that needs a chain of more than about 250 definitions is refused as `recognition` too.
`verification/demo_par_adler32.py`: eight tests against zlib and stock Lean, with refused starts and failed joins.

## Unchecked

* The premises of P1. `Runtime` here also assumes that allocation of 32 bytes behaves like that of 16 and 24.
* The reader that turns a source into a plan is not proved. In each build Lean's kernel compares the definition written
  back from the plan with the source. That says nothing about effects; for them the called functions are compared with
  the list `quiet`, no theorem.
* For folds, equality of all observations of the whole module before LLVM (P1: `installPar_observes`) is proved call by
  call only.

## Outside scope

Folds whose N*N is not 0 (such as Horner hashes), moduli above the bounds given, more than three components, more than one loop
per module. Below the threshold the built loop was about 12% slower than the one built without the option.
