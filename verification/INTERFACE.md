# What `demo_par_sum_squares.py` needs, on top of contract draft 24

Names and numbers are in the block at the top of the test.

## Interface
1. Symbols in the executable (`nm`): `l_<decl>` + `__seq`, `__par_worker`, `__par_start`, `__par_spawn`,
   `__par_join`, each defined once, for the one parallel function and no other. `args`: n, w, k at bytes 8, 16, 24.
2. At `--opt=-O0` the worker is really called (not inlined) and its first instruction can be copied elsewhere
   (no jump, call or `%rip` operand). The observer records every entry there.
3. The `--backend-receipt` JSON has:
   - `executable_sha256`: lower-case hex;
   - built parallel: `dataflow_parallel` = exactly one `{decl, worker, schedule: "static", workers, min_n}`,
     `decl`/`worker` as `nm` prints them; no `dataflow_parallel_refused`;
   - W >= 2 asked, nothing parallel: `dataflow_parallel: []` and `dataflow_parallel_refused`, one of
     `recognition`, `startup`, `install`, `parOk`, `lowerPar`, `threadsOk`, `link` (`lowerPar` is not tested here but in
     `par-threads/cache.py`).
4. Patch points, exactly one `def` of each, written `def name ... := body`:
   - `installPar` (returns `Option`), `parOk`, `threadsOk` (return `Bool`) under `LeanNative/`;
   - `parLinkOk ... : IO Bool` under `LeanNative/Driver/`;
   - the first two explicit parameters of `parOk` are the `LNIR0.Module` and `f : String`;
   - `installPar` or `lowerPar` calls `parOk`;
   - no theorem about them is in a module the compiler binary needs.
   With `installPar` patched to `none`, the string must be `install`: so the candidate that the driver gives
   `parOk` again is built without calling `installPar`, or that second look finds nothing to check.
5. A second identical build reports `decl_cache_hits` > 0 in `--receipt-out`; `LEAN_NATIVE_CACHE_DIR` and
   `TMPDIR` are honoured, and no `lean-native-build-*` directory stays.
6. A refused option form: exit status > 0, `--dataflow-workers` on stderr. The test reads "no output file" as
   nothing new beside the source, `.lnir.ll` included.
7. The run receipt's `schedule` is the build receipt's, with `schedule_source` saying it was not observed.

## What CI needs
x86-64 glibc, Linux >= 5.14, `cc`, `nm`, `objdump`, `unshare`, `prlimit` (`setpriv` if run as root), `lake`,
unprivileged user namespaces (Ubuntu 24.04: `sysctl kernel.apparmor_restrict_unprivileged_userns=0`), and
about 2 GB of temporary space for the compiler copy. No ptrace or perf. Without the real process limit test 5
fails. `ci.yml` is not changed here.

## Open points
1. Rule 9, "first in declaration order": the module's declaration list is NOT in source order on the base.
   `dataflowCandidates` (`LeanNative/Driver/BuildExe.lean`) reads it from `impureExt.getState env`; there,
   `zetaSquares` declared before `alphaSquares` comes out after it. The driver has to get the order from
   elsewhere (declaration ranges, for one). `one-candidate` takes source order, and tries both name orders.
2. Test 7's variants "spoiled helper body", "calls a helper", "takes an address" concern generated names; I found
   no way to write them in Lean source. The test spoils the module that `parOk` is given.
3. Rule 1's "another target": `build-exe` has no target option. Not tested.
4. `startup` is tried with `initialize` without a result and with `@[init]`, not with `[builtin_init]`.
5. Not tested here (tested elsewhere or outside tests 1-9): rule 4's other refusals, rename publication,
   `escJson`, helper bodies and interface version in cache keys, test 10. W and minN in keys are tested.
6. No test can show that there is no data race, or that runs without the observer started threads.
