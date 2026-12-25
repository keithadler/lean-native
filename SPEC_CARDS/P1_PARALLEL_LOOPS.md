# P1: a loop on several threads (`build-exe --dataflow-workers=W`)

**Covers:** `LeanNative/Transform/{ParCheck,Replace/Kernel,Replace/Lower}.lean`,
`LeanNative/Backend/{ParLower,ParLLVMCheck}.lean`, `LeanNative/Driver/{Par,ParRecognise,ParStack}.lean`,
`LeanNative/Proofs/Par/**`, `LeanNative/Proofs/Replace/**`.

An unchanged Lean sum of squares goes through `build-exe --backend=hybrid --enable-dataflow --lto=off
--dataflow-workers=W` (W = 2 to 16). Its loop is cut into W chunks. Generated code starts and joins the
threads itself; no C is written. Below `minN` (65,536 for W up to 4, else 1,048,576) the sequential loop
runs. Without the option the output does not change.

**Shape.** `f` becomes `f__seq` (the loop), `f__par_worker` (one chunk) and a parent `f`. Three fixed functions
`f__par_start`, `f__par_spawn`, `f__par_join` are the only users of `pthread_create`, `pthread_join` and `abort`.
A chunk whose start is refused runs on the caller. A failed join calls `abort`.

## Proved (kernel-checked, in `AxiomAudit`)

| Statement | Theorem |
|---|---|
| The recognized source definition evaluates to what the written loop returns | `ThreadRules.markPar_sound` |
| The chunk totals add up to the sequential total, for every W | `ThreadRules.cuts_ok` |
| For every pattern of refused starts the parent returns that sum and leaves the heap as it was | `ThreadRules.chunks_ok`, `parallel_ok` |
| What can be observed of a run before the install, from a well-formed heap, also holds after it, for all calling code | `ThreadRules.installPar_observes` |
| In a printed LLVM module that `threadsOk` accepts, a call of `f` returns the value of the loop, for every n and pattern of refused starts, and leaves the caller's memory unchanged | `ThreadRules.LL.threads_ok_checked` |
| The premises of the last theorem can be met, with other orders of execution | `ThreadRules.LL.threads_ok_orc` |

## Refused (tested)

`ParCheckTests`: damaged modules against `parOk` and `threadsOk`. `StockCodegenTests`, `StockCodegenWorkerTests`: programs whose compiler
pass, constant folder or `@[csimp]` changes the code, or whose attributes change what `EmitC` prints for it. `verification/par-threads/`: exported helper names, a wrong
runtime declaration, a worker with a big frame, a module from the cache that differs from fresh assembly. The receipt names the first check that refused, one of
`recognition`, `startup`, `install`, `parOk`, `lowerPar`, `threadsOk`, `link`, `stack`; the program is then built
sequentially. That `installPar`, `parOk`, `threadsOk` or `parLinkOk` is switched off in a copy of the compiler is
noticed by test 8 of `verification/demo_par_sum_squares.py`; for the stack bound and the comparison of cached and
fresh assembly, by `stack.py` and `cache.py` in `verification/par-threads/`.

## Unchecked

* Premises of `threads_ok_checked`: `Runtime` (allocate, set, get, release) and `Threads` (what
  `pthread_create` and `pthread_join` do and what may change in between). That glibc satisfies them is trusted, see
  "Threads started by generated code" in `TRUSTED.md`.
* Premises of `installPar_observes` on external functions: `Ordinary`, `ExternDet`, `ExternSerial`, `ExtRename`.
  No concrete runtime is proved to satisfy them.
* That the compiled program follows the source definition: compared by a second compile, no theorem.
* The link check (`nm`), the stack bound (`objdump`, 1024 bytes) and the equality of cached and fresh assembly:
  checked in every parallel build, no theorem.
* Clang, the linker, the processor, the weak memory model.

## Outside scope

Other loops than the sum of squares and the folds of [P2](P2_PARALLEL_FOLDS.md), more than one loop per module,
workers that allocate, count references, or write shared memory, targets other than x86-64 Linux with glibc, any claim of speed: clang turns this
sum into a formula at `-O1` and above.

**Run:** `python3 verification/demo_par_sum_squares.py --driver .lake/build/bin/lean-native` (eleven tests, needs
user namespaces, `nm`, `objdump`). Input 4,194,304 gives 6,148,905,895,144,194,048 for every W.
