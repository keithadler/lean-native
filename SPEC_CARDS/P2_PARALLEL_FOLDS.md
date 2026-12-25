# P2: a fold over a byte array on several threads

**Covers:** `LeanNative/Transform/ParFold.lean`, `LeanNative/Proofs/Par/Fold/**`,
`LeanNative/Proofs/Par/{Adler,MarkFold}.lean`, and the `fold` case of the files of [P1](P1_PARALLEL_LOOPS.md).

An unchanged Lean Adler-32 over a borrowed `ByteArray` goes through the `build-exe` options of P1. Schedule, start,
join, checks and receipt are those of P1: a `Plan` is `sum` or `fold`. The parent gives each worker the address of the
first byte as one more word. Threads are used from 65,536 bytes for W up to 4, 131,072 for W up to 8, else 262,144.

**Family.** One to three components of the state, each step a linear form of the state plus a function of the byte,
modulo m. With step matrix A and N = A - 1, N*N must be 0 modulo m. A chunk of L bytes with result r from the zero state
is joined by `s'_i = (s_i + r_i + L * sum N_ij s_j) % m`.

## Proved (kernel-checked, in `AxiomAudit`)

| Statement | Theorem |
|---|---|
| Joining chunk results in order gives the sequential fold | `ThreadRules.Fold.join_law`, `Fold.chunks_law` |
| The definition written back from the plan means the fold of the model | `ThreadRules.Fold.source_den` |
| In an LLVM module that `threadsOk` accepts, a call of `f` returns the value of the fold, for every array and pattern of refused starts, and keeps the caller's memory | `ThreadRules.LL.threads_ok_fold` |
| That value is the meaning of the written-back source | `ThreadRules.fold_module_source` |
| For Adler-32 it is `adler32 d` | `ThreadRules.adler_module` |

## Refused (tested)

`ParCheckTests`: swapped, missing and doubled chunks, folds without a joining law, changed LLVM modules. A fold without
the law is refused as `join`, any other loop as `recognition`; it is then built sequentially.
`verification/demo_par_adler32.py`: eight tests against zlib and stock Lean, with refused starts and failed joins.

## Unchecked

* The premises of P1. `Runtime` here also assumes that allocation of 32 bytes behaves like that of 16 and 24.
* The reader that turns a source into a plan is not proved. In each build Lean's kernel compares the definition written
  back from the plan with the source.
* For folds, equality of all observations of the whole module before LLVM (P1: `installPar_observes`) is proved call by
  call only.

## Outside scope

Folds whose N*N is not 0 (such as Horner hashes), moduli above 2^32, more than three components, more than one loop
per module. Below the threshold the built loop was about 12% slower than the one built without the option.
