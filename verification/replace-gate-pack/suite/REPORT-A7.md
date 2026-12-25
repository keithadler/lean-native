# Suite for amendment A7 (with A7.4 to A7.7)

640 rows (438 before): 202 added, none changed or removed. No gate was seen or run against it.

**No run here used the real `Kernel.lean`** (sha256 c7906585…e25d): it is not in the archive. All runs used a
stand-in written from the fixtures, with its digest put into a copy of `suite.py`. The delivered `suite.py` keeps the
real digest. Run `evidence.sh` and `selfcheck.sh` once with the real file before relying on the results.

## New rows (derivations at the end of `replace-gate/EVIDENCE.md`; refused rows have `~ok` twins)
| Item | Rows | Codes |
|---|---|---|
| A7.1 | metadata_syntax_* (46 and twins): syntax differs in one position or raw-text field | KERNEL |
| A7.2 | shadow_twice_in_one_module, shadow_theorem_twice_in_one_module (no row had this) | SHADOW |
| A7.4 | unsafe_*_of_safe_type_* (8), safe_*_of_unsafe_type_* (6), unsafe_block_mentioned_by_safe | KERNEL |
| A7.5 | part_name_at_limit_* (2), part_path_too_long* (2), part_beside_path_* (4), part_below_root* (2) | PARTS |
| A7.6 | base_unreadable_* (16 pairs) | BASE, DIGEST, MODNAME, PARTS, IMPORT, USAGE |
| A7.7 | modname_carriage_return; ok_module_* (12, six other blanks, no twins) | MODNAME; ACCEPTED |
| A7.7 | path_two_spellings_{dot,double_slash,dotdot}_{renamed,in_place} (6) | DIGEST |

`part_below_root*` runs the gate in its own user and mount namespace with a chroot (`rootns.py`), as an ordinary user.
`base_unreadable_*` takes read rights from a private copy; the real toolchain is untouched. Where either cannot be
built (no namespaces, run as root) the case is `ERROR`, never a pass.

## A7.3: how the swap is triggered now; rows converted
`swap.py` traces the gate and all its descendants (ptrace and a seccomp filter). Only their opens count; the file is
changed while the firing call is stopped. No root. If it cannot tell whose open it was, the case is `ERROR`, counts
as failed and is not repeated.
Converted: swap_{base,user}_{after_first_open,after_second_open,before_first_open,in_place,in_place_second_close}
and `~ok` (20); path_twice_{same_module,second_digest}_{renamed,in_place} and `~ok` (8), among them
`path_twice_same_module_in_place~ok`, whose one unexplained `DIGEST` the old trigger would explain (not shown). New path_two_spellings_* use it too.

## Limits
- Linux x86_64 or aarch64 (run on x86_64); needs ptrace of a child, seccomp, `kcmp`. The gate can see a tracer, a
  seccomp filter and `NoNewPrivs`; it cannot trace; `io_uring_setup` gives `ENOSYS`.
- A set-id program, a tracing gate or foreign system calls end a swap case as `ERROR`. A reader that is no descendant
  of the gate is not counted; a helper's open counts as the gate's; two opens made at once by two threads can pass.

## What ran (Lean 4.36.0, stand-in kernel, 8 CPUs)
On the final 640 rows:
- `evidence.sh` for the 106 rows of A7.4 to A7.7 (with 8 older ones): 114 shown, 0 not shown.
- Judge 38/38; accept-all, refuse-all, no gate 0/640; refuse-fixed 102/640 (of 106 `KERNEL` rows, 4 are swaps that
  never fire for a gate that opens nothing); no `ERROR`; `--only` without a match exits 2.
- Swap, `path_twice_*`, two-spelling rows, copying gate, a stranger reading, deliberately 10 runs each: 37/44, the 7
  failures need rules it lacks. A variant that does not merge spellings passes the two-spelling rows.
- On the new rows the fake gates fail where they lack a rule. The rule-checking mode cannot parse the six
  `ok_module_*_bare` names (exit 3); the plain copying mode accepts them.
Not complete or not rerun (shortage of time):
- The full 640-row copying-gate run was stopped after 199 results, all equal to the earlier 534-row run's. The
  10-run repetition with `child-copy` was stopped unfinished.
- Only on the 534-row state: `evidence.sh` for older rows (534, 0 not shown), `swapcheck.sh`, `envcheck.sh`,
  `rulecheck.sh`, old-against-new `path_twice`. Since then `naive_gate.py` changed (table lines end at LF; the `\`
  `sha256sum` puts before a digest); `swap.py` did not.

## Open points (questions, not settled here)
1. A7.4 against step 3: a flipped constructor or recursor that `f` or `thm` depends on: `UNSAFE` or `KERNEL`? No row.
2. A7.6: the two `*_not_listable` rows (mode 111: files open, no listing) read "cannot be read" as "cannot be listed".
3. A7.1 names original info's leading and trailing text: rows differ in the letters only, not the same letters cut
   from another string or place. Node kind, atom value and preresolved names have no new row.
4. A safe constant that mentions the opaque constant of a `partial def`: is it "partial" (A6.4)? (from A6)
5. A module name component of blanks only; a lone part other than `.olean`. (from A6)
