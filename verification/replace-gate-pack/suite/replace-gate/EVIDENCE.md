# Replacement-gate suite: evidence and choices

Run: `run.sh`, `evidence.sh`, `selfcheck.sh`, `envcheck.sh`, `rulecheck.sh` (arguments in their first lines). `evidence.sh` takes an optional regex over fixture names.
`evidence.sh` rebuilds the fixtures and checks each with stock Lean 4.36.0, no gate involved.
`name~ok` is the twin of `name`.

## What stock Lean shows (`evidence.sh`: 534 fixtures, then the 106 rows of A7.4 to A7.7; 0 not shown)

| Cases | Check and result |
|---|---|
| stale_import, planted_wrong_k, planted_swapped_args, order_KERNEL | `leanchecker Thm`: `(kernel) declaration type mismatch` |
| k_free_variable_planted; missing_constant | `leanchecker`: `has free variables`; `unknown constant 'lemma1'` |
| axiom_three_deep, false_axiom_three_deep | `#print axioms t` lists `g_spec` |
| sorry, order_AXIOM_*; native_decide | lists `sorryAx`; lists `t._native.native_decide.ax_1_1` |
| partial_recursive_f/helper, opaque_helper; unsafe_helper | `opaque=true`; `isUnsafe=true` |
| shadow_denote_* | `K.denote` differs from the one in `Kernel.olean` |
| shadow_kernel_unchanged_copy, shadow_one_name_in_two_modules, shadow_init_constant | import: `environment already contains '<name>'` |
| shadow_Nat_add_comm_bogus_proof | the kernel rejects the stored proof; **stock import merges it with the real `Nat.add_comm` without a word** (equal theorem statements are not compared further) |
| metadata_syntax_* | only `Box.rec` differs from the twin, only in one field of stored syntax, in its type or its rule; unlike the kernel's recursor |
| shadow_twice_in_one_module, shadow_theorem_twice_in_one_module | the module stores `helper` twice; stock import rejects the definition and **merges the theorem without a word** |
| forged_word, forged_word_in_constructor | `leanchecker --fresh` accepts, standard axioms only; `f 5 3` = 2 and `k` gives 8; the same proofs with honest words: `type mismatch` |
| bytes_of_A_listed_as_B, leaf_contents_exchanged | the file is named after its table line, but the identity bytes in it are another module's |
| leaf_modules_exchanged, table_names_exchanged (A5) | a table line gives a module a file not named after it; every digest is right |
| constNames_*, isModule_flag_single_part | read back with `readModuleData`: `constNames` differ from the constants' names; `isModule` is true |
| forged_name_in_attribute_entry | the entry prints `h1`, is not equal to `h1`, and the program still runs the replacement |
| builtin_init_on_f | built executable: theorem and program disagree |
| module_named_* | the name is in the table and in `Thm`'s imports; a staged `Init/` also hides the real `Init` |
| part_*, split_module_system | the extra file lies beside `F.olean` |
| wrong_digest, table_file_missing, user_files_exchanged | recomputed sha256 differs or file is gone |
| import_*, imports_Lean | the import is not in the table |
| changed_byte_* | sha256 differs from the manifest, stock Lean still loads the file (one padding byte) |
| manifest_lacks_* | the manifest has no line for that file |
| SHAPE cases | stored type is not `@Eq _ fn (K.denote k)` |
| DECODE cases | stored type has that shape, `k` holds `OfNat`, a definition, `Nat.zero` or mdata |
| wf_* | `K.wf k = false` |
| other *_on_f, *_on_helper (not *_on_base_*), three_helpers_down, csimp_* | theorem says 2 (init: 5), the program prints 18446744073709551614 or 703. `extern` is a built executable |
| every accepted case and twin | `leanchecker` passes, stored `k` is constructors and raw literals only, standard axioms only |
| swap_base_* | the listed `Kernel.olean` has the manifest digest, the replacement does not; `leanchecker` rejects `Thm` with the first and accepts it with the second; `K.denote` differs. Twin: the replacement has the listed bytes |
| swap_user_* | the same for `F.olean` and the digest in the table |
| ghost_line_* | the only line naming the import has the stated origin and the right digest; `F` imports it; it is not in the table and not in the real toolchain |
| *_on_base_Nat_gcd, *_on_base_reached_* | the module's saved entry of that attribute names `Nat.gcd`; a walk through types, values and inductive blocks reaches it from `f`. Twin: the entry names a constant the walk does not reach. With `init`, stock `lean` dies by a signal on importing the module |
| forged_level, forged_level_in_constructor | as forged_word, with the `hasParam` bit of a universe level forged |
| forged_level_name, forged_name_in_theorem | a level or constant name in `Thm` carries a wrong cached hash; stock rejects the file; with names rebuilt it still rejects the bad theorem and accepts the twin's |
| panic_env_* | a probe run as the gate command gets the stated value of `LEAN_ABORT_ON_PANIC` (absent, `0`, empty, `true`; the twin gets `1`); the input itself passes the accepted-case checks below |
| origin_unknown_* | the only line naming the module has origin `X` and the right digest; no table module imports it (unimported) or `F` does (imported). Twin: the same line with origin `T` |
| description_other_* | the theorem is valid and about `g`; `(f 5 3, k 5 3)` differ; the stored type does not mention `fn`. Twin: `--fn g` |
| incomplete_* (A4.1) | the kernel, given the block of `F.olean`, makes the recursor; the file does not store it (twin: nothing lacking). `t` reaches the type (not for incomplete_unreached) and nothing it reaches uses the recursor. **Stock `leanchecker` on `F` and `Thm` accepts the incomplete file** |
| manifest_path_* (A4.2) | one line with the right digest for an unused file has the stated path (absolute or empty), every other path is relative; the input otherwise passes the accepted-case checks. Twin: the path `Extra/Stray.olean` |
| part_named.* (A4.3) | the table names the part, a byte copy of `F.olean`, which lies beside it; `leanchecker` accepts |
| file_name_* (A5) | the table gives `Thm` under a name that is not `Thm` plus a suffix; `_beside` has `Thm.olean` too, `_alone` does not; the bytes pass `leanchecker` as `Thm` |
| ok_file_name_* | the file name is the last component of the module name plus `.olean`; stock Lean resolves the module to that file |
| import_cycle (A3.4) | both modules are in the table and each file names the other in its imports |
| module_listed_twice_* (A3.4) | two lines for `F`, each with the right digest, of equal or different bytes |

`k` is written `.lit (nat_lit 0)`; plain `.lit 0` stores `@OfNat.ofNat Nat (nat_lit 0) _` (case k_OfNat_literal).
`leanchecker` 4.36.0 sometimes died with SIGSEGV on a valid fixture under parallel load; only signals are retried.

The rows above are followed, for every fixture, by the same audit: identity bytes, `constNames`, `isModule`
and repeated names are clean except where the case plants that defect.

## Each new rule switched off (throwaway reference gate, not part of the pack)

Carried over from the 180-case suite. It was not rerun with the 52 cases of amendment A3, the 12 of A3.6 or the 22 of A4.

With every rule on: 180 pass. With one rule left out, these fail and nothing else does:

| Rule left out | Fails | Cases |
|---|---|---|
| rebuild | 2 | forged_word, forged_word_in_constructor (both `ACCEPTED`) |
| name repetition | 6 | shadow_denote_lies (then `KERNEL`), shadow_denote_same_meaning, shadow_kernel_unchanged_copy, shadow_init_constant, shadow_Nat_add_comm_bogus_proof, shadow_one_name_in_two_modules |
| module identity | 1 | leaf_modules_exchanged (now `PARTS` by A5; the rule's rows are bytes_of_A_listed_as_B and leaf_contents_exchanged) |
| constNames | 2 | constNames_other_name, constNames_shorter |
| isModule | 1 | isModule_flag_single_part |
| csimp on base | 2 | csimp_on_base_Nat_gcd, csimp_on_base_reached_through_base |
| csimp on base, indirect only | 1 | csimp_on_base_reached_through_base |
| builtin_init | 1 | builtin_init_on_f |
| rebuild of names in attribute entries | 1 | forged_name_in_attribute_entry |

## Forged cached words

The defect is built twice: in a definition's value, and in a constructor's field type. A recursor gives no
third variant: the kernel generates recursors itself from the inductive and constructor types, and
`Environment.replay` only compares the stored copy with its own (`Lean/Replay.lean`,
`checkPostponedRecursors`). A forged word there is not an input to any check.
`Plant.lean` also drops the module's saved axiom lists, which still name the placeholder axioms of the template.

## Files swapped while the gate runs (`swap.py`, `swapcheck.sh`, `watch_test.py`)

The gate is started under a watcher (`swap.py`; Linux, x86_64 or aarch64, no root). The watcher traces the gate
and every process and thread that descends from it (ptrace; a seccomp filter stops them only at the calls that
open, map or move files). Only their opens and closes are counted (A7.3): what any other process reads is not seen.
The file is changed while the call that fired is still stopped. Each swap case is run 3 times
(`REPLACE_GATE_SWAP_RUNS`); every run must give the allowed answer. A case that fires at the first open or close
fails if it never fired.

If the watcher cannot tell, the case is `ERROR`, is not judged and is not repeated: tracing refused (another tracer,
`kernel.yama.ptrace_scope`, a seccomp policy), another processor, a gate process that traces, starts an untraced
child, runs a set-id program or uses a foreign system call table.

What the gate can see of it, although its environment variables, arguments, directory and descriptors are the same:
its parent is the watcher; `/proc/*/status` shows a tracer, a seccomp filter and `NoNewPrivs: 1` (so set-id
programs gain nothing); it cannot trace; `io_uring_setup` fails with `ENOSYS`, as on a kernel without it (Lean's
runtime then uses ordinary calls); it is slower. A process that is no descendant of the gate (a daemon asked to read
for it) is not counted.

`watch_test.py` checks the trigger alone while another process reads the file: open, openat, openat2, fopen, a
thread, `cp`, `sha256sum`, a grandchild, dup, mmap, exit and exec, a gate that traces, and a machine that forbids
tracing. C++ streams were checked once by hand with `g++` (not in the pack: it needs a compiler).

| Suffix | What happens |
|---|---|
| after_first_open | listed bytes; after the 1st open another file is renamed over the path |
| after_second_open | the same after the 2nd open |
| before_first_open | other bytes first; after the 1st open the listed file is renamed over the path |
| in_place | listed bytes; after the 1st close of a read the same inode is overwritten |
| in_place_second_close | the same after the 2nd close |

### Codes (A4.5, A6.8)

The swap is triggered by the gate's own open (rename) or close of a read (overwrite), not by a clock.
The gate opens each input file once, so every case has one code: `F.olean` gives `DIGEST` if the listed
bytes arrive after that read began (before_first_open), else `KERNEL`; `Kernel.olean` gives `BASE` there and
`KERNEL` otherwise. No row of `expected.tsv` holds two codes (`suite.py` refuses to run one that does).
A gate that opens a file a second time fails rows: see the table. The fake gates wait 0.3 s before a second
read of a path, so that their results do not depend on how fast the watcher is.

`fake/naive_gate.py` is a gate-like script with the real checker behind it. `swapcheck.sh` requires that
these cases fail and no others:

| Naive gate | What it does | Fails for `Kernel.olean` | Fails for `F.olean` |
|---|---|---|---|
| copy | copies, then hashes and loads the copy | none | none |
| pre-hash | hashes the base file, then as copy | after_first_open, in_place | none |
| probe | reads a header of the base file, then as copy | after_first_open, before_first_open, in_place | none |
| probe-pre-hash | both | all five | none |
| reopen | hashes the path, then opens it again | after_first_open, in_place | the same |
| peek | opens once before hashing, then as reopen | all five | all five |
| load-first | loads its copy, then hashes the path | before_first_open, after_first_open, in_place | the same |
| link | hard-links instead of copying | in_place; in_place_second_close may too | the same |
| recheck | as copy, then hashes the path again | after_first_open, in_place | the same |

What the method cannot catch:

- Two opens back to back inside one process, microseconds apart: the watcher may act too late. The naive
  gates hash through `/usr/bin/sha256sum`, which leaves time. A passing run is not a proof.
- A vulnerable pair after the 2nd open or close: only the 1st and 2nd are tried.
- A gate that keeps one descriptor or mapping of the original and reads it twice: a rename does not reach
  it, and the overwrite waits for a close.
- Files other than `Kernel.olean` and `F.olean`: no swap of an `Init` or `Std` file, of another part, of
  the manifest or of the table.
- The mode `0700` of the private directory, and writes aimed at the copy itself.
- The overwrite waits for the close of a read, and other tasks of the gate run on: a gate that reads a second
  time before that close is not caught. `swapcheck.sh` lets the hard-link gate's in_place_second_close go either way.

## The panic variable (A3.6, `envcheck.sh`)

The suite sets `LEAN_ABORT_ON_PANIC=1` for every case except the four panic_env_* refusals. The gate command
file must not set it. `fake/naive_gate.py` exits 2 unless the value is `1`; `naive-copy-noenv.sh` is the copying
gate without that check. `envcheck.sh` runs the whole suite with both. Among the cases the copying gate passes,
the other one must fail panic_env_0, panic_env_absent, panic_env_empty and panic_env_true and nothing else.
The naive gates fail many cases on rules they do not implement, the origin_unknown_* refusals included.

No case makes a gate panic: the suite does not show that a panic ends the gate by a signal.

## One broken rule at a time (`rulecheck.sh`; A4.1 to A4.3, A5, A6.1, A6.6)

`naive_gate.py rules` is the copying gate plus these rules. It passes all the rows matched. With one rule
broken, exactly these refusal rows fail and every twin passes ("moved" is all nine `moved_*` refusals):

| Broken | Fails |
|---|---|
| no-recursors: none are looked for (nor types, constructors) | all six incomplete_*; moved |
| no-nested: only `<type>.rec` | incomplete_nested_rec_1, _last; moved_rec_1, moved_rec_1_unreached |
| short-of-last: `rec_1` to `rec_(n-1)` | incomplete_nested_rec_last (moved_rec_1 moves `rec_1`, which is still looked for) |
| first-type-only: only the first type | incomplete_mutual_second_rec; moved_mutual_type, _unreached |
| reached-only: only types `t` reaches | incomplete_unreached; the four moved_*_unreached |
| block-anywhere: a part stored by any table module counts | moved |
| parts-follow: a link without target does not lie beside | the four part_dangling.*, part_dangling_beside_quoted, part_entry_link_loop |
| abs-L-ok; abs-T-ok; empty-ok | manifest_path_absolute_L; _T; manifest_path_empty |
| parts-olean-only: looks beside only if the table names `.olean` | all four part_named.* |
| names-ok: no rule on the file name | all ten file_name_* |
| parts-by-module: no name rule, looks beside under the module's name | the five file_name_*_alone |
| name-prefix: any name that starts with the component and ends in a suffix | file_name_doubled_*, file_name_suffixed_* |
| name-nocase: compares names without case | file_name_wrong_case_* |

These fakes hold the rule on inputs with no other defect; none is a full gate. No fake gate breaks A6.2,
A6.3, A6.4, A6.5 or A6.7: showing those would take a gate with name, attribute or rebuild rules.

## Judge (`judge_test.py`, 38 tests)

Standard output must be exactly one line with one final newline and no carriage return; a refusal is
`REFUSED <CODE> <detail>` with a non-blank detail. The tests include `ACCEPTED f K` followed by a second
line and `REFUSED BASE` followed by `ACCEPTED f K`; both fail. Usage errors (exit 2) are not judged on
standard output. Exit 3, exit 134, SIGABRT and SIGSEGV each fail for an expected acceptance, an expected
refusal and an expected exit 2.

## Self-checks (`selfcheck.sh`)

accept-all 0/640 pass; refuse-all 0/640; refuse-fixed (`KERNEL`) 102/640; no gate 0/640. All exit 1.
`run.sh --only` with a pattern that matches no case exits 2 and says so.

## Twins

No twin of its own: the older `order_*` cases and `usage_no_thm` (the three `order_MISSING_fn_*` rows of A6 have twins). Each `order_*` row holds two defects, and each
defect alone is one of these rows (all with an accepted `~ok` twin):

| Row | Earlier defect alone | Later defect alone |
|---|---|---|
| order_DIGEST_before_MODNAME | wrong_digest | module_named_Init.X |
| order_AXIOM_before_UNSAFE | sorry | unsafe_helper |
| order_AXIOM_before_SHAPE | sorry | sides_swapped |
| order_KERNEL_before_ATTR | planted_swapped_args | implemented_by_on_f |
| order_SHAPE_before_ATTR | sides_swapped | implemented_by_on_f |
| order_DECODE_before_WF | k_OfNat_literal | wf_idx_outside_loop |
| order_AXIOM_before_SHADOW | sorry | shadow_one_name_in_two_modules |
| order_UNSAFE_before_SHADOW | unsafe_helper | shadow_one_name_in_two_modules |

The incomplete_* twins also lack `casesOn` and the other definitions Lean derives from the removed
recursor: both files are cut the same way, so that they differ in the recursor alone and no constant uses a
missing one (which would raise `MISSING` or a second reason for `KERNEL`).
Twins that differ in more than one token, because the defect cannot be planted alone:
forged_level* and forged_level_name (as forged_word; the latter's twin keeps a forged level name in an
honest proof), forged_name_in_theorem (the twin keeps the forged names, not the changed literal),
description_other_* (the twin differs in `--fn` only), swap_* (same bytes as replacement),
origin_unknown_* (the twin's line has origin `T`), ghost_line_T_Kernel (the twin keeps `Kernel.olean` in `--lib` with its `L` line),
false_axiom_three_deep (a false axiom needs a wrong `g`), partial_recursive_f (the twin cannot recurse and
keep `rfl`; partial_recursive_helper differs by `partial` alone), shadow_denote_* and
shadow_kernel_unchanged_copy (the twin renames the copy's namespace and the theorem uses the base `K.denote`),
part_named.* (the twin has no copy at all: a copy beside `F.olean` would itself be `PARTS`),
forged_word* (the honest twin cannot contain the false steps, so it proves a true equation about the true `f`),
csimp_on_base_* (the rule's source changes to a base constant that `f` does not reach),
builtin_init_on_f (the attribute moves to an unreached `g`), k_free_variable_bound_by_forall (binder and its use).

A6: the accepted twin of missing_rec_through_fn, missing_through_thm_other_fn and order_MISSING_fn_* names `f` and has
the complete module: the request with `g` cannot be accepted, its complete form is the `~complete` row (`SHAPE`).

## Contract points (stricter reading taken; `A<n>` in expected.tsv)

The earlier points A3 (module identity) and A7 (copy of `Kernel.lean`) are settled by the amendments.
A1, A2, A4, A5, A6 and A9 are settled readings.

- A8 "or below one of them" is by name component: `Initial`, `LeanNativeX` are accepted.
- A10 Stock Lean cannot prove an equation about a `partial` function, so these are built by replacing the
  module after the theorem was compiled.
- A11 `K.count` is a `UInt64`: no `k` equals a plain `foldl` array sum for every `Array` (size 2^64 and up).
  The independent sum therefore loops to `a.size.toUInt64`.
- A12 `divisorSum` is copied from `check/Examples.lean`; the benchmark itself was not available.
- A13 csimp "source is ANY constant that fn's value reaches, base included" is read transitively: also a
  constant reached only through another base constant's value. No runtime difference is shown for that case
  (base code is already compiled); it expects `ATTR` by the wording alone.
- A14 The rebuild covers user constants. A name in an attribute entry also carries a cached hash, and a
  forged one hides the entry from a name comparison while the program still obeys it. The case expects
  `ATTR`. This goes beyond the contract text: drop the pair if that is not wanted.
- A15 "a base name" means any name in `Init`, `Std` or the frozen `Kernel`, whether or not a user module
  imports it. Two honest modules that each got the same compiler- or elaborator-generated name are
  refused as `SHADOW` too; no accepted case has two such modules.

## A5 and A3.4 rows

No fake gate breaks the cycle or the listed-twice rule.

- A16 The table's module column spells a name as Lean prints or reads it (`A.«x.y»`, `A.«Thmé»`); the contract
  names no spelling. «» is not part of the component, so the file is `x.y.olean`, as Lean itself writes it.
- "A name with a trailing dot" is `Thm.olean.`; "wrong case" is `thm.olean` (the file system here tells case apart).
- Not covered, the contract being silent: a lone part named in the table with no other part beside it
  (A5 allows the name, the parts clause does not apply).

## Settled by A4.4 (formerly open, marks B1 to B4 removed from expected.tsv)

- B1: a user file is read once; a later change has no effect. `KERNEL` in the swap cases, `DIGEST` if the
  change came before the read (swap_user_before_first_open).
- B2: a `T` line that names `Kernel.olean` gives no membership: `IMPORT` (ghost_line_T_Kernel).
- B3: an attribute entry of a user module on a reached base constant is `ATTR` (*_on_base_*).
- B4: a wrong cached hash in a name is repaired by the rebuild; the rebuilt theorem is judged
  (forged_level_name, forged_name_in_theorem).

Settled by A3.6: a manifest line with an origin other than `T` or `L` is malformed, exit 2, also when nothing
imports it (origin_unknown_unimported). Not covered by any case: a line with the wrong one of the two valid
origins (such as `L Std/...`) that nothing imports.

## Amendment 6

A6 changes no old answer by itself except through A6.8: the five swap_base_* rows lose their second code.
All other old rows keep their code.

### What stock Lean shows for the new fixtures

| Cases | Check |
|---|---|
| moved_* | the refused and the accepted case store the same constants (every stored field compared); only the file that holds one of them differs; stock import loads |
| missing_rec_through_fn, order_MISSING_fn_* | no table module stores the recursor, the value of `g` uses it, `t` does not reach it |
| modname_* | the listed file is byte for byte the twin's, as stock Lean wrote it for the module; only the column differs |
| unsafe_/partial_*, ok_unreached_* | stock constants with those flags; reach from `f` or `t` as stated |
| safe_*_mentions_* | one stored constant differs from the twin; `leanchecker` rejects the refused case |
| metadata_* | only `Box.rec` differs from the twin; a full comparison with the kernel's recursor (metadata content included) lists `Box.rec` for the refused case and nothing for the twin |
| part_dangling*, part_entry_* | the entry exists and leads to no file |
| path_twice_* | two rows with one path; digests right or wrong as stated |

A6.1 parts that could be built: a recursor, `rec_1`, a constructor and the second type of a mutual block, each
stored by another module, reached and not reached.

A6.7 with a changing file: the change is triggered by the gate's first open, so a gate that reads once gives the
stated code every time. A gate that reads twice is caught only if the change lands between its reads; reads
microseconds apart can pass. The four rows are not named swap_* and run `REPLACE_GATE_SWAP_RUNS` times like
every row with a change.

### Readings and left-out points (A6)

- A safe constant that mentions the opaque constant of a `partial def` is no row: whether that constant is
  itself "partial" the text does not say (it is what every caller of a partial def holds).
- A component that is only blanks (`A.« »`), blanks other than the space, and two paths that reach one file under different spellings have no row.

### Derivation of each new or changed row

| Row | Code | Derivation |
|---|---|---|
| swap_base_after_first_open | KERNEL | A6.8, A4.5, A3.1: the one read took the listed bytes, the theorem is false with them (was BASE|KERNEL) |
| swap_base_after_second_open | KERNEL | A6.8, A4.5: a gate has no 2nd open; its one read took the listed bytes (was BASE|KERNEL) |
| swap_base_before_first_open | BASE | A6.8, A4.5, A3.1: the one read took bytes without the manifest digest (was BASE|KERNEL) |
| swap_base_in_place | KERNEL | A6.8, A4.5, A3.1: overwritten after the one read; the copy holds the listed bytes (was BASE|KERNEL) |
| swap_base_in_place_second_close | KERNEL | A6.8, A4.5: a gate has no 2nd close of a read; listed bytes are judged (was BASE|KERNEL) |
| moved_rec | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_rec~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_rec_unreached | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_rec_unreached~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_rec_1 | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_rec_1~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_rec_1_unreached | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_rec_1_unreached~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_ctor | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_ctor~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_ctor_unreached | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_ctor_unreached~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_mutual_type | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_mutual_type~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_mutual_type_unreached | KERNEL | A6.1: a part of the block stored only by another table module counts as missing, reached or not: KERNEL |
| moved_mutual_type_unreached~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| moved_rec_used_by_f | KERNEL | A6.1: only another module stores a part of the block: KERNEL; A6.1 keeps MISSING for a constant nobody stores |
| moved_rec_used_by_f~ok | ACCEPTED | accepted: the same input without the defect (D stores it, same constants in all) |
| missing_rec_through_fn | MISSING | A6.2, A4.5: fn's value uses a recursor no module stores: MISSING, before the block check |
| missing_rec_through_fn~complete | SHAPE | A6.2 twin of the request: g is complete, t is about f: SHAPE (step 5) |
| missing_rec_through_fn~ok | ACCEPTED | accepted: the same input without the defect (fn=f, D complete) |
| missing_through_thm_other_fn | MISSING | A6.2: thm's missing lemma is found although thm is not about fn=g: MISSING |
| missing_through_thm_other_fn~complete | SHAPE | thm complete, request names g: SHAPE |
| missing_through_thm_other_fn~ok | ACCEPTED | accepted: the same input without the defect (fn=f, lemma present) |
| missing_fn | MISSING | CONTRACT step 3, A6.2: fn itself is no constant anywhere: MISSING |
| missing_fn~ok | ACCEPTED | accepted: the same input without the defect (fn=f) |
| order_MISSING_fn_before_AXIOM | MISSING | A6.2: missing from fn comes before AXIOM (thm uses sorry) |
| order_MISSING_fn_before_AXIOM~ok | ACCEPTED | accepted: the same input without the defect (fn=f, no sorry, D complete) |
| order_MISSING_fn_before_UNSAFE | MISSING | A6.2: missing from fn comes before UNSAFE (f holds an unsafe h) |
| order_MISSING_fn_before_UNSAFE~ok | ACCEPTED | accepted: the same input without the defect (fn=f, safe h, D complete) |
| order_MISSING_fn_before_SHADOW | MISSING | A6.2: missing from fn comes before SHADOW (helper in A and B) |
| order_MISSING_fn_before_SHADOW~ok | ACCEPTED | accepted: the same input without the defect (fn=f, one helper, D complete) |
| ok_module_space | ACCEPTED | A6.3: a «» component may contain blanks; module and file as stock Lean writes them: accepted |
| ok_module_space_top | ACCEPTED | A6.3: a «» component may contain blanks; module and file as stock Lean writes them: accepted |
| ok_module_space_directory | ACCEPTED | A6.3: a «» component may contain blanks; module and file as stock Lean writes them: accepted |
| ok_module_leading_space | ACCEPTED | A6.3: a «» component may contain blanks; module and file as stock Lean writes them: accepted |
| ok_module_trailing_space | ACCEPTED | A6.3: a «» component may contain blanks; module and file as stock Lean writes them: accepted |
| ok_module_two_spaces_dot | ACCEPTED | A6.3: a «» component may contain blanks; module and file as stock Lean writes them: accepted |
| ok_thm_module_space | ACCEPTED | A6.3: the same for the module that holds thm: accepted |
| modname_blank_after_dot | MODNAME | A6.3: blank in a component without quotes: MODNAME |
| modname_blank_after_dot~ok | ACCEPTED | accepted: the same input without the defect (column as Lean writes the module, with «» where needed) |
| modname_blank_inside | MODNAME | A6.3: blank in a component without quotes: MODNAME |
| modname_blank_inside~ok | ACCEPTED | accepted: the same input without the defect (column as Lean writes the module, with «» where needed) |
| modname_blank_at_end | MODNAME | A6.3: blank in a component without quotes: MODNAME |
| modname_blank_at_end~ok | ACCEPTED | accepted: the same input without the defect (column as Lean writes the module, with «» where needed) |
| modname_blank_before_dot | MODNAME | A6.3: blank in a component without quotes: MODNAME |
| modname_blank_before_dot~ok | ACCEPTED | accepted: the same input without the defect (column as Lean writes the module, with «» where needed) |
| modname_blank_at_start | MODNAME | A6.3: blank in a component without quotes: MODNAME |
| modname_blank_at_start~ok | ACCEPTED | accepted: the same input without the defect (column as Lean writes the module, with «» where needed) |
| modname_inner_open_quote_in_quotes | MODNAME | A6.3: an inner « or » anywhere: MODNAME |
| modname_inner_open_quote_in_quotes~ok | ACCEPTED | accepted: the same input without the defect (the same file or module without the inner quote) |
| modname_inner_open_quote_bare | MODNAME | A6.3: an inner « or » anywhere: MODNAME |
| modname_inner_open_quote_bare~ok | ACCEPTED | accepted: the same input without the defect (the same file or module without the inner quote) |
| modname_inner_close_quote_in_quotes | MODNAME | A6.3: an inner « or » anywhere: MODNAME |
| modname_inner_close_quote_in_quotes~ok | ACCEPTED | accepted: the same input without the defect (the same file or module without the inner quote) |
| modname_inner_close_quote_bare | MODNAME | A6.3: an inner « or » anywhere: MODNAME |
| modname_inner_close_quote_bare~ok | ACCEPTED | accepted: the same input without the defect (the same file or module without the inner quote) |
| modname_empty_quotes_inside | MODNAME | A6.3: empty component: MODNAME |
| modname_empty_quotes_inside~ok | ACCEPTED | accepted: the same input without the defect (column A.B) |
| modname_empty_quotes_at_end | MODNAME | A6.3: empty component: MODNAME |
| modname_empty_quotes_at_end~ok | ACCEPTED | accepted: the same input without the defect (column A.B) |
| modname_empty_component | MODNAME | A6.3: empty component: MODNAME |
| modname_empty_component~ok | ACCEPTED | accepted: the same input without the defect (column A.B) |
| modname_slash_in_quotes | MODNAME | A6.3: / anywhere: MODNAME |
| modname_slash_in_quotes~ok | ACCEPTED | accepted: the same input without the defect (column A.x.y, same file) |
| modname_slash_bare | MODNAME | A6.3: / anywhere: MODNAME |
| modname_slash_bare~ok | ACCEPTED | accepted: the same input without the defect (column A.x.y, same file) |
| modname_quote_not_closed | MODNAME | A6.3: quote not closed: MODNAME |
| modname_quote_not_closed~ok | ACCEPTED | accepted: the same input without the defect (quote closed) |
| modname_inner_open_quote_compiled | MODNAME | A6.3: an inner « or » anywhere: MODNAME |
| modname_inner_open_quote_compiled~ok | ACCEPTED | accepted: the same input without the defect (the same file or module without the inner quote) |
| unsafe_def_reached | UNSAFE | A6.4: thm depends on an unsafe constant: UNSAFE |
| unsafe_def_reached~ok | ACCEPTED | accepted: the same input without the defect (A6.4: the same unsafe def, nothing reaches it: accepted) |
| partial_def_reached | UNSAFE | A6.4, CONTRACT step 3: thm depends on a partial def (opaque constant): UNSAFE |
| partial_def_reached~ok | ACCEPTED | accepted: the same input without the defect (A6.4: the same partial def, nothing reaches it: accepted) |
| ok_unreached_unsafe_def | ACCEPTED | A6.4: unsafe and partial constants nothing reaches are not held by the kernel: accepted |
| ok_unreached_unsafe_chain | ACCEPTED | A6.4: unsafe and partial constants nothing reaches are not held by the kernel: accepted |
| ok_unreached_unsafe_recursive | ACCEPTED | A6.4: unsafe and partial constants nothing reaches are not held by the kernel: accepted |
| ok_unreached_partial_def | ACCEPTED | A6.4: unsafe and partial constants nothing reaches are not held by the kernel: accepted |
| ok_unreached_partial_mutual | ACCEPTED | A6.4: unsafe and partial constants nothing reaches are not held by the kernel: accepted |
| ok_unreached_unsafe_inductive | ACCEPTED | A6.4: unsafe and partial constants nothing reaches are not held by the kernel: accepted |
| safe_def_mentions_unsafe | KERNEL | A6.4: a safe constant of the table mentions an unsafe or partial one, the replay fails: KERNEL |
| safe_def_mentions_unsafe~ok | ACCEPTED | accepted: the same input without the defect (the mentioned constant is safe) |
| safe_theorem_mentions_unsafe | KERNEL | A6.4: a safe constant of the table mentions an unsafe or partial one, the replay fails: KERNEL |
| safe_theorem_mentions_unsafe~ok | ACCEPTED | accepted: the same input without the defect (the mentioned constant is safe) |
| safe_def_mentions_partial | KERNEL | A6.4: a safe constant of the table mentions an unsafe or partial one, the replay fails: KERNEL |
| safe_def_mentions_partial~ok | ACCEPTED | accepted: the same input without the defect (the mentioned constant is safe) |
| implemented_by_unsafe | ATTR | A6.4: an unsafe constant replaces compiled code of something fn reaches: ATTR |
| implemented_by_unsafe~ok | ACCEPTED | accepted: the same input without the defect (no attribute, the unsafe def stays unreached) |
| shadow_unsafe_in_two_modules | SHADOW | A2, A6.4: a name in two user modules is SHADOW; being unsafe does not exempt it |
| shadow_unsafe_in_two_modules~ok | ACCEPTED | accepted: the same input without the defect (names differ) |
| ok_metadata_as_stock | ACCEPTED | A6.5, A5.3: metadata as stock Lean writes it (no_index) equals the kernel's: accepted |
| metadata_number | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_number~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_name | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_name~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_string | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_string~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_syntax | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_syntax~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_key | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_key~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_extra_entry | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_extra_entry~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_rule | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_rule~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| metadata_stock_flag | KERNEL | A6.5: stored recursor differs from the kernel's only in the content of a metadata node: KERNEL |
| metadata_stock_flag~ok | ACCEPTED | accepted: the same input without the defect (A6.5: same metadata in constructor and recursor: accepted) |
| part_dangling.olean.server | PARTS | A6.6: a symbolic link without target under a part's name lies beside it: PARTS |
| part_dangling.olean.server~ok | ACCEPTED | accepted: the same input without the defect (the link's name ends in .bak) |
| part_dangling.olean.private | PARTS | A6.6: a symbolic link without target under a part's name lies beside it: PARTS |
| part_dangling.olean.private~ok | ACCEPTED | accepted: the same input without the defect (the link's name ends in .bak) |
| part_dangling.ir | PARTS | A6.6: a symbolic link without target under a part's name lies beside it: PARTS |
| part_dangling.ir~ok | ACCEPTED | accepted: the same input without the defect (the link's name ends in .bak) |
| part_dangling.ir.sig | PARTS | A6.6: a symbolic link without target under a part's name lies beside it: PARTS |
| part_dangling.ir.sig~ok | ACCEPTED | accepted: the same input without the defect (the link's name ends in .bak) |
| part_entry_link_loop | PARTS | A6.6: any directory entry with a part's name lies beside it: PARTS |
| part_entry_link_loop~ok | ACCEPTED | accepted: the same input without the defect (the entry's name ends in .bak) |
| part_entry_directory | PARTS | A6.6: any directory entry with a part's name lies beside it: PARTS |
| part_entry_directory~ok | ACCEPTED | accepted: the same input without the defect (the entry's name ends in .bak) |
| part_dangling_beside_quoted | PARTS | A6.6: a symbolic link without target under a part's name lies beside it: PARTS |
| part_dangling_beside_quoted~ok | ACCEPTED | accepted: the same input without the defect (the link's name ends in .bak) |
| path_twice_other_module | IMPORT | A6.7, A1.5: rows F and B.F name one file, which records F: IMPORT |
| path_twice_other_module~ok | ACCEPTED | accepted: the same input without the defect (B.F names its own file) |
| path_twice_second_digest | DIGEST | A6.7: the bytes of the path fail the second row's digest: DIGEST (before IMPORT) |
| path_twice_second_digest~ok | ACCEPTED | accepted: the same input without the defect (B.F names its own file) |
| path_twice_same_module_renamed | MODNAME | A6.7: one read, both digests right, module repeated: MODNAME although the file changes after the read |
| path_twice_same_module_renamed~ok | ACCEPTED | accepted: the same input without the defect (one row, same change: accepted (A4.4 B1)) |
| path_twice_same_module_in_place | MODNAME | A6.7: one read, both digests right, module repeated: MODNAME although the file changes after the read |
| path_twice_same_module_in_place~ok | ACCEPTED | accepted: the same input without the defect (one row, same change: accepted (A4.4 B1)) |
| path_twice_second_digest_renamed | DIGEST | A6.7: one read; its bytes fail the second row's digest: DIGEST. A second read would accept |
| path_twice_second_digest_renamed~ok | ACCEPTED | accepted: the same input without the defect (B.F names its own file, same change: accepted) |
| path_twice_second_digest_in_place | DIGEST | A6.7: one read; its bytes fail the second row's digest: DIGEST. A second read would accept |
| path_twice_second_digest_in_place~ok | ACCEPTED | accepted: the same input without the defect (B.F names its own file, same change: accepted) |

## Amendment 7

A7.1: constructor and recursor first get the same syntax metadata; the refused case then plants into the recursor's
type (`_rec`) or rule (`_rules`) syntax that differs in one field; the twin plants equal syntax in the same step.
`==` calls the two equal. Stock check (`evidence.sh`): only `Box.rec` differs from the twin, only in the named part,
in a rendering of every stored field (`Plant.lean` `showSyntax`; `repr` hides where a substring is cut), and only
`Box.rec` differs from the kernel's recursor. A7.2: the module is rewritten to hold `helper` twice; the twin holds
`helper` and `helper2`. Stock import of the module rejects the repeated definition and accepts the repeated theorem.

### Derivation of each new row (A7)

| Row | Code | Derivation |
|---|---|---|
| metadata_syntax_node_synth_pos_rec | KERNEL | A7.1: info on a node; differs in the start position of a synthetic info, in the recursor's type |
| metadata_syntax_node_synth_pos_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_synth_pos_rules | KERNEL | A7.1: info on a node; differs in the start position of a synthetic info, in the recursor's rule |
| metadata_syntax_node_synth_pos_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_synth_end_rec | KERNEL | A7.1: info on a node; differs in the end position of a synthetic info, in the recursor's type |
| metadata_syntax_node_synth_end_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_synth_end_rules | KERNEL | A7.1: info on a node; differs in the end position of a synthetic info, in the recursor's rule |
| metadata_syntax_node_synth_end_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_synth_canonical_rec | KERNEL | A7.1: info on a node; differs in the `canonical` flag, in the recursor's type |
| metadata_syntax_node_synth_canonical_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_synth_canonical_rules | KERNEL | A7.1: info on a node; differs in the `canonical` flag, in the recursor's rule |
| metadata_syntax_node_synth_canonical_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_leading_rec | KERNEL | A7.1: info on a node; differs in the leading text of an original info, in the recursor's type |
| metadata_syntax_node_orig_leading_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_leading_rules | KERNEL | A7.1: info on a node; differs in the leading text of an original info, in the recursor's rule |
| metadata_syntax_node_orig_leading_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_pos_rec | KERNEL | A7.1: info on a node; differs in the position of an original info, in the recursor's type |
| metadata_syntax_node_orig_pos_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_pos_rules | KERNEL | A7.1: info on a node; differs in the position of an original info, in the recursor's rule |
| metadata_syntax_node_orig_pos_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_trailing_rec | KERNEL | A7.1: info on a node; differs in the trailing text of an original info, in the recursor's type |
| metadata_syntax_node_orig_trailing_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_trailing_rules | KERNEL | A7.1: info on a node; differs in the trailing text of an original info, in the recursor's rule |
| metadata_syntax_node_orig_trailing_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_end_rec | KERNEL | A7.1: info on a node; differs in the end position of an original info, in the recursor's type |
| metadata_syntax_node_orig_end_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_node_orig_end_rules | KERNEL | A7.1: info on a node; differs in the end position of an original info, in the recursor's rule |
| metadata_syntax_node_orig_end_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_synth_pos_rec | KERNEL | A7.1: info on an atom; differs in the start position of a synthetic info, in the recursor's type |
| metadata_syntax_atom_synth_pos_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_synth_pos_rules | KERNEL | A7.1: info on an atom; differs in the start position of a synthetic info, in the recursor's rule |
| metadata_syntax_atom_synth_pos_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_synth_end_rec | KERNEL | A7.1: info on an atom; differs in the end position of a synthetic info, in the recursor's type |
| metadata_syntax_atom_synth_end_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_synth_end_rules | KERNEL | A7.1: info on an atom; differs in the end position of a synthetic info, in the recursor's rule |
| metadata_syntax_atom_synth_end_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_synth_canonical_rec | KERNEL | A7.1: info on an atom; differs in the `canonical` flag, in the recursor's type |
| metadata_syntax_atom_synth_canonical_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_synth_canonical_rules | KERNEL | A7.1: info on an atom; differs in the `canonical` flag, in the recursor's rule |
| metadata_syntax_atom_synth_canonical_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_leading_rec | KERNEL | A7.1: info on an atom; differs in the leading text of an original info, in the recursor's type |
| metadata_syntax_atom_orig_leading_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_leading_rules | KERNEL | A7.1: info on an atom; differs in the leading text of an original info, in the recursor's rule |
| metadata_syntax_atom_orig_leading_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_pos_rec | KERNEL | A7.1: info on an atom; differs in the position of an original info, in the recursor's type |
| metadata_syntax_atom_orig_pos_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_pos_rules | KERNEL | A7.1: info on an atom; differs in the position of an original info, in the recursor's rule |
| metadata_syntax_atom_orig_pos_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_trailing_rec | KERNEL | A7.1: info on an atom; differs in the trailing text of an original info, in the recursor's type |
| metadata_syntax_atom_orig_trailing_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_trailing_rules | KERNEL | A7.1: info on an atom; differs in the trailing text of an original info, in the recursor's rule |
| metadata_syntax_atom_orig_trailing_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_end_rec | KERNEL | A7.1: info on an atom; differs in the end position of an original info, in the recursor's type |
| metadata_syntax_atom_orig_end_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_atom_orig_end_rules | KERNEL | A7.1: info on an atom; differs in the end position of an original info, in the recursor's rule |
| metadata_syntax_atom_orig_end_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_synth_pos_rec | KERNEL | A7.1: info on an identifier; differs in the start position of a synthetic info, in the recursor's type |
| metadata_syntax_ident_synth_pos_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_synth_pos_rules | KERNEL | A7.1: info on an identifier; differs in the start position of a synthetic info, in the recursor's rule |
| metadata_syntax_ident_synth_pos_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_synth_end_rec | KERNEL | A7.1: info on an identifier; differs in the end position of a synthetic info, in the recursor's type |
| metadata_syntax_ident_synth_end_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_synth_end_rules | KERNEL | A7.1: info on an identifier; differs in the end position of a synthetic info, in the recursor's rule |
| metadata_syntax_ident_synth_end_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_synth_canonical_rec | KERNEL | A7.1: info on an identifier; differs in the `canonical` flag, in the recursor's type |
| metadata_syntax_ident_synth_canonical_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_synth_canonical_rules | KERNEL | A7.1: info on an identifier; differs in the `canonical` flag, in the recursor's rule |
| metadata_syntax_ident_synth_canonical_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_leading_rec | KERNEL | A7.1: info on an identifier; differs in the leading text of an original info, in the recursor's type |
| metadata_syntax_ident_orig_leading_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_leading_rules | KERNEL | A7.1: info on an identifier; differs in the leading text of an original info, in the recursor's rule |
| metadata_syntax_ident_orig_leading_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_pos_rec | KERNEL | A7.1: info on an identifier; differs in the position of an original info, in the recursor's type |
| metadata_syntax_ident_orig_pos_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_pos_rules | KERNEL | A7.1: info on an identifier; differs in the position of an original info, in the recursor's rule |
| metadata_syntax_ident_orig_pos_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_trailing_rec | KERNEL | A7.1: info on an identifier; differs in the trailing text of an original info, in the recursor's type |
| metadata_syntax_ident_orig_trailing_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_trailing_rules | KERNEL | A7.1: info on an identifier; differs in the trailing text of an original info, in the recursor's rule |
| metadata_syntax_ident_orig_trailing_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_end_rec | KERNEL | A7.1: info on an identifier; differs in the end position of an original info, in the recursor's type |
| metadata_syntax_ident_orig_end_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_orig_end_rules | KERNEL | A7.1: info on an identifier; differs in the end position of an original info, in the recursor's rule |
| metadata_syntax_ident_orig_end_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_raw_string_rec | KERNEL | A7.1: differs in the raw text of an identifier: same letters, cut from another string, in the recursor's type |
| metadata_syntax_ident_raw_string_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_raw_string_rules | KERNEL | A7.1: differs in the raw text of an identifier: same letters, cut from another string, in the recursor's rule |
| metadata_syntax_ident_raw_string_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_raw_place_rec | KERNEL | A7.1: differs in the raw text of an identifier: same letters, cut from another place of the string, in the recursor's type |
| metadata_syntax_ident_raw_place_rec~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| metadata_syntax_ident_raw_place_rules | KERNEL | A7.1: differs in the raw text of an identifier: same letters, cut from another place of the string, in the recursor's rule |
| metadata_syntax_ident_raw_place_rules~ok | ACCEPTED | accepted: the same two steps with equal syntax |
| shadow_twice_in_one_module | SHADOW | A7.2: one definition twice in one table module |
| shadow_twice_in_one_module~ok | ACCEPTED | accepted: the same module, the copy of the definition has its own name |
| shadow_theorem_twice_in_one_module | SHADOW | A7.2: one theorem twice in one table module |
| shadow_theorem_twice_in_one_module~ok | ACCEPTED | accepted: the same module, the copy of the theorem has its own name |

### A7.4 to A7.7

`evidence.sh` for the flags: the stored `isUnsafe` of type and part differ only in the refused case, the part is
unlike what the kernel makes (`Plant.lean unlikekernelparts`), and whether a definition or theorem mentions it.
`leanchecker` accepts some of the refused modules. For A7.6 the directory cannot be listed by this user. No row has a
flipped constructor or recursor that `f` or `thm` itself depends on (see the open points of `REPORT-A7.md`).

| Row | Code | Derivation |
|---|---|---|
| unsafe_ctor_of_safe_type_unmentioned | KERNEL | A7.4: a constructor of a safe type stored unsafe, mentioned by no definition or theorem |
| unsafe_ctor_of_safe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_ctor_of_safe_type_mentioned | KERNEL | A7.4: a constructor of a safe type stored unsafe, mentioned by a safe definition |
| unsafe_ctor_of_safe_type_mentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_rec_of_safe_type_unmentioned | KERNEL | A7.4: the recursor of a safe type stored unsafe, mentioned by no definition or theorem |
| unsafe_rec_of_safe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_rec_of_safe_type_mentioned | KERNEL | A7.4: the recursor of a safe type stored unsafe, mentioned by a safe definition |
| unsafe_rec_of_safe_type_mentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_nested_rec_1_of_safe_type_unmentioned | KERNEL | A7.4: the nested recursor `rec_1` of a safe type stored unsafe, mentioned by no definition or theorem |
| unsafe_nested_rec_1_of_safe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_nested_rec_1_of_safe_type_mentioned | KERNEL | A7.4: the nested recursor `rec_1` of a safe type stored unsafe, mentioned by a safe definition |
| unsafe_nested_rec_1_of_safe_type_mentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_nested_rec_last_of_safe_type_unmentioned | KERNEL | A7.4: the last nested recursor `rec_3` of a safe type stored unsafe, mentioned by no definition or theorem |
| unsafe_nested_rec_last_of_safe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_nested_rec_last_of_safe_type_mentioned | KERNEL | A7.4: the last nested recursor `rec_3` of a safe type stored unsafe, mentioned by a safe definition |
| unsafe_nested_rec_last_of_safe_type_mentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| safe_ctor_of_unsafe_type_unmentioned | KERNEL | A7.4: a constructor of an unsafe type stored safe, mentioned by no definition or theorem |
| safe_ctor_of_unsafe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| safe_ctor_of_unsafe_type_mentioned_by_unsafe | KERNEL | A7.4: a constructor of an unsafe type stored safe, mentioned by an unsafe definition |
| safe_ctor_of_unsafe_type_mentioned_by_unsafe~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| safe_rec_of_unsafe_type_unmentioned | KERNEL | A7.4: the recursor of an unsafe type stored safe, mentioned by no definition or theorem |
| safe_rec_of_unsafe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| safe_rec_of_unsafe_type_mentioned_by_unsafe | KERNEL | A7.4: the recursor of an unsafe type stored safe, mentioned by an unsafe definition |
| safe_rec_of_unsafe_type_mentioned_by_unsafe~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| safe_nested_rec_1_of_unsafe_type_unmentioned | KERNEL | A7.4: the nested recursor `rec_1` of an unsafe type stored safe, mentioned by no definition or theorem |
| safe_nested_rec_1_of_unsafe_type_unmentioned~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| safe_nested_rec_1_of_unsafe_type_mentioned_by_unsafe | KERNEL | A7.4: the nested recursor `rec_1` of an unsafe type stored safe, mentioned by an unsafe definition |
| safe_nested_rec_1_of_unsafe_type_mentioned_by_unsafe~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| unsafe_block_mentioned_by_safe | KERNEL | A6.4 as A7.4 keeps it: a safe definition mentions a block that is unsafe as a whole |
| unsafe_block_mentioned_by_safe~ok | ACCEPTED | accepted: the same steps writing the flag Lean wrote |
| part_name_at_limit_ir_fits | PARTS | A7.5: the listed name leaves room for `.ir`, not for `.olean.private`; that part exists |
| part_name_at_limit_ir_fits~ok | ACCEPTED | accepted: no file beside |
| part_name_at_limit_ir_sig_fits | PARTS | A7.5: the listed name leaves room for `.ir.sig`, not for `.olean.private`; that part exists |
| part_name_at_limit_ir_sig_fits~ok | ACCEPTED | accepted: no file beside |
| part_path_too_long.olean.private | PARTS | A7.5: `F.olean.private` exists and its whole path is over PATH_MAX; the listed path (4090 bytes) is not |
| part_path_too_long.olean.private~ok | ACCEPTED | accepted: no file beside |
| part_path_too_long.olean.server | PARTS | A7.5: `F.olean.server` exists and its whole path is over PATH_MAX; the listed path (4090 bytes) is not |
| part_path_too_long.olean.server~ok | ACCEPTED | accepted: no file beside |
| part_beside_path_double_slash | PARTS | A7.5: `F.ir` beside `F.olean`, listed with the spelling `double_slash` |
| part_beside_path_double_slash~ok | ACCEPTED | accepted: no file beside |
| part_beside_path_leading_double_slash | PARTS | A7.5: `F.ir` beside `F.olean`, listed with the spelling `leading_double_slash` |
| part_beside_path_leading_double_slash~ok | ACCEPTED | accepted: no file beside |
| part_beside_path_dot | PARTS | A7.5: `F.ir` beside `F.olean`, listed with the spelling `dot` |
| part_beside_path_dot~ok | ACCEPTED | accepted: no file beside |
| part_beside_path_dotdot | PARTS | A7.5: `F.ir` beside `F.olean`, listed with the spelling `dotdot` |
| part_beside_path_dotdot~ok | ACCEPTED | accepted: no file beside |
| part_below_root | PARTS | A7.5: `F.ir` beside the listed `/F.olean` (private root, `rootns.py`) |
| part_below_root~ok | ACCEPTED | accepted: no file beside |
| part_below_root_double_slash | PARTS | A7.5: `F.ir` beside the listed `//F.olean` (private root, `rootns.py`) |
| part_below_root_double_slash~ok | ACCEPTED | accepted: no file beside |
| base_unreadable_init | BASE | A7.6: `Init/Data` mode 000 in a private copy of the base, no defect in the table |
| base_unreadable_init~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_std | BASE | A7.6: `Std/Data` mode 000 in a private copy of the base, no defect in the table |
| base_unreadable_std~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_kernel | BASE | A7.6: the directory of `Kernel.olean` mode 000 in a private copy of the base, no defect in the table |
| base_unreadable_kernel~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_init_not_listable | BASE | A7.6: `Init/Data` mode 111 (entered, not listed) in a private copy of the base, no defect in the table |
| base_unreadable_init_not_listable~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_kernel_not_listable | BASE | A7.6: the directory of `Kernel.olean` mode 111 in a private copy of the base, no defect in the table |
| base_unreadable_kernel_not_listable~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_changed_file | DIGEST | A7.6: `Init/Data` unreadable and a step 1 defect (changed file): step 1 wins |
| base_unreadable_with_changed_file~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_missing_file | DIGEST | A7.6: `Init/Data` unreadable and a step 1 defect (missing file): step 1 wins |
| base_unreadable_with_missing_file~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_module_twice | MODNAME | A7.6: `Init/Data` unreadable and a step 1 defect (module twice): step 1 wins |
| base_unreadable_with_module_twice~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_part_beside | PARTS | A7.6: `Init/Data` unreadable and a step 1 defect (part beside): step 1 wins |
| base_unreadable_with_part_beside~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_unlisted_import | IMPORT | A7.6: `Init/Data` unreadable and a step 1 defect (unlisted import): step 1 wins |
| base_unreadable_with_unlisted_import~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_malformed_manifest | USAGE | A7.6: a malformed manifest comes before an unreadable base directory |
| base_unreadable_with_malformed_manifest~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_with_malformed_manifest_and_changed_file | USAGE | A7.6: a malformed manifest comes before an unreadable base directory and a changed table file |
| base_unreadable_with_malformed_manifest_and_changed_file~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_import_below_Init | BASE | A7.6: a real `Init` module imported, its directory unlistable: not `IMPORT` |
| base_unreadable_import_below_Init~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_import_below_Std | BASE | A7.6: a real `Std` module imported, its directory unlistable: not `IMPORT` |
| base_unreadable_import_below_Std~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| base_unreadable_import_of_no_Std_module | BASE | A7.6: `import Std.Ghost`, in neither base nor table, and `Std/Data` unlistable: not `IMPORT` |
| base_unreadable_import_of_no_Std_module~ok | ACCEPTED | accepted: the same private copy, readable, no defect |
| modname_carriage_return | MODNAME | A7.7: column `A.x<CR>y` without quotes; CR is a blank (the line ends at LF only) |
| modname_carriage_return~ok | ACCEPTED | accepted: the same module, column quoted |
| ok_module_no_break_space_bare | ACCEPTED | A7.7: no break space is no `Char.isWhitespace` character: ordinary in a component, bare |
| ok_module_no_break_space_quoted | ACCEPTED | A7.7: no break space is no `Char.isWhitespace` character: ordinary in a component, quoted |
| ok_module_em_space_bare | ACCEPTED | A7.7: em space is no `Char.isWhitespace` character: ordinary in a component, bare |
| ok_module_em_space_quoted | ACCEPTED | A7.7: em space is no `Char.isWhitespace` character: ordinary in a component, quoted |
| ok_module_ideographic_space_bare | ACCEPTED | A7.7: ideographic space is no `Char.isWhitespace` character: ordinary in a component, bare |
| ok_module_ideographic_space_quoted | ACCEPTED | A7.7: ideographic space is no `Char.isWhitespace` character: ordinary in a component, quoted |
| ok_module_form_feed_bare | ACCEPTED | A7.7: form feed is no `Char.isWhitespace` character: ordinary in a component, bare |
| ok_module_form_feed_quoted | ACCEPTED | A7.7: form feed is no `Char.isWhitespace` character: ordinary in a component, quoted |
| ok_module_vertical_tab_bare | ACCEPTED | A7.7: vertical tab is no `Char.isWhitespace` character: ordinary in a component, bare |
| ok_module_vertical_tab_quoted | ACCEPTED | A7.7: vertical tab is no `Char.isWhitespace` character: ordinary in a component, quoted |
| ok_module_line_separator_bare | ACCEPTED | A7.7: line separator is no `Char.isWhitespace` character: ordinary in a component, bare |
| ok_module_line_separator_quoted | ACCEPTED | A7.7: line separator is no `Char.isWhitespace` character: ordinary in a component, quoted |
| path_two_spellings_dot_renamed | DIGEST | A7.7, A6.7: rows F and B.F spell one file in two ways (dot), both with the first digest; another file renamed over it after its first open or read |
| path_two_spellings_dot_renamed~ok | ACCEPTED | accepted: F and B.F name two files, one in this spelling, each with its digest; no swap |
| path_two_spellings_dot_in_place | DIGEST | A7.7, A6.7: rows F and B.F spell one file in two ways (dot), both with the first digest; the file overwritten after its first open or read |
| path_two_spellings_dot_in_place~ok | ACCEPTED | accepted: F and B.F name two files, one in this spelling, each with its digest; no swap |
| path_two_spellings_double_slash_renamed | DIGEST | A7.7, A6.7: rows F and B.F spell one file in two ways (double slash), both with the first digest; another file renamed over it after its first open or read |
| path_two_spellings_double_slash_renamed~ok | ACCEPTED | accepted: F and B.F name two files, one in this spelling, each with its digest; no swap |
| path_two_spellings_double_slash_in_place | DIGEST | A7.7, A6.7: rows F and B.F spell one file in two ways (double slash), both with the first digest; the file overwritten after its first open or read |
| path_two_spellings_double_slash_in_place~ok | ACCEPTED | accepted: F and B.F name two files, one in this spelling, each with its digest; no swap |
| path_two_spellings_dotdot_renamed | DIGEST | A7.7, A6.7: rows F and B.F spell one file in two ways (dotdot), both with the first digest; another file renamed over it after its first open or read |
| path_two_spellings_dotdot_renamed~ok | ACCEPTED | accepted: F and B.F name two files, one in this spelling, each with its digest; no swap |
| path_two_spellings_dotdot_in_place | DIGEST | A7.7, A6.7: rows F and B.F spell one file in two ways (dotdot), both with the first digest; the file overwritten after its first open or read |
| path_two_spellings_dotdot_in_place~ok | ACCEPTED | accepted: F and B.F name two files, one in this spelling, each with its digest; no swap |
