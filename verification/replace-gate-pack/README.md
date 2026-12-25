# Step 1 exit pack 7: the replacement gate as a standalone program

Nothing in the compiler calls it. Contract: `CONTRACT.md`, amended by A1 to A8 (the newest wins).

| Path | Author | What |
|---|---|---|
| `gate/src/.../Gate.lean` | gate author (Anthropic); A5 to A8 and the quoted-name fix by the coordinator (Anthropic) | the gate, 814 lines, under review |
| `gate/src/.../Kernel.lean`, `Decode.lean` | an earlier writer | grammar and decoding theorem, unchanged since pack 2 |
| `gate/NOTES.md` | gate author, updated by the coordinator | changes for A3 to A8, readings, limits |
| `gate/verification/replace-gate-own/` | gate author | 51 own cases; not independent evidence |
| `gate/verification/r4-cases/` | gate author, extended by the coordinator | 20 cases for A4; not independent evidence |
| `gate/verification/metadata/` | the coordinator | five inductive types whose constructor types hold metadata; not independent evidence |
| `gate/verification/same-expr/`, `a7-cases/` | the coordinator | 108 pairs of terms for A7.1; ten cases for A7.4 and A7.5; not independent evidence |
| `gate/verification/index-cases/` | the coordinator | 13 cases for A8.1; not independent evidence |
| `gate/verification/small.sh`, `small-logs/` | the coordinator | runs all the sets above against one gate; its logs |
| `replay/` | probes by the reviewers MiniMax and Astra, run by the coordinator | their cases against packs 4 and 5, run again on this gate; `astra-x5/` holds Astra's own scripts |
| `suite/replace-gate/` | a different author (Anthropic) | the judge: 438 cases (304 in pack 4), written without seeing the gate; three one-line fake gates in `fake/` (`naive-pre-hash`, `naive-probe`, `naive-probe-pre-hash`) were missing and were added by the coordinator |
| `suite/RESULT.md`, `suite/REPORT-A6.md` | suite author | what changed for A5 and for A6, and why |
| `suite-run.log`, `self-run.log`, `evidence-run.log` | the coordinator | suite against this gate: 438 of 438, first run; the suite's self-check; the check that the fixtures are what they claim |

## New since exit pack 5

Votes on pack 5: Grok APPROVE, MiniMax and Astra REQUEST_CHANGES. What they found, and what changed (`CONTRACT-A7.md`):

- Wrong acceptances: syntax metadata that differs from the kernel's in source positions only (MiniMax, A7.1); a
  constructor or recursor of a safe type stored as unsafe (Astra, A7.4). Both now `KERNEL`. In neither case did the
  reviewers show that a false equation passes; the table held a constant that is not the kernel's.
- Wrong codes or refusals (Astra): a 244-byte file name refused with `PARTS` for a part that cannot exist (A7.5, now
  accepted); an unreadable base directory reported before a defect of the table (A7.6, now `DIGEST`).
- The suite: a swap case reacted to reads by any process on the machine, so one row failed for
  each of the two reviewers (437 of 438): `swap_user_in_place` for MiniMax, `path_twice_same_module_in_place~ok` for Astra. A fault of the suite, not of the gate (A7.3).
- Unclear text: a name twice in one module (A7.2); which blanks count, and two spellings of one path (A7.7).
- Where the reviewers differ, the stricter rule stands. Astra proposed to document that positions are ignored; A7.1
  compares them. MiniMax's case `x5_bogus_unsafe_recursor_unreached` expected `ACCEPTED` under A6.4; under A7.4 it is
  `KERNEL`.
- The five points the suite author had left open in pack 5: two settled by A7.1 and A7.7 (positions; two spellings), one
  by A7.7 (blanks). The other two stay as the gate does them: `partial def f` stores a safe opaque `f`, which may be
  mentioned, and a partial `f._unsafe_rec`, which may not (`KERNEL`); a part other than `.olean` with nothing beside it
  passes A4.3, and if it is no loadable module it is `IMPORT`.

## New with Lean 4.37.1 (`CONTRACT-A8.md`)

- Wrong acceptance, found by the coordinator: Lean 4.37 imports constants from a name index stored in the module file, not
  from the arrays the gate reads. With an index that says something else the gate accepted `f = a - b` while `import` of the
  same bytes gave `f = b - a`. Now `IMPORT` (A8.1; `index-cases/`, where 11 of 13 rows need the new check).
- The writers of forged fixtures (`Plant.lean` twice, `Trim.lean`, `Flag.lean`) now write the index that belongs to their
  arrays, as Lean does; otherwise A8.1 would answer in the place of the rule each case is about.
- Compiled files were removed from `r4-cases/`; its `run.py` makes them.

STATUS: `small-logs/` is from this gate on Lean 4.37.1. `suite-run.log`, `self-run.log`, `evidence-run.log` and `replay/` are
still from Lean 4.36.0 and the gate before A8. The full suite on 4.37.1 is running.

## New in exit pack 5, since pack 4

Votes on pack 4: Grok APPROVE, MiniMax and Astra REQUEST_CHANGES. What they found, and what changed (`CONTRACT-A6.md`):

- Wrong acceptances: a block of an inductive type spread over two modules (A6.1); metadata with another content than the
  kernel's (A6.5); a dangling symbolic link in the place of another file part (A6.6). Now refused.
- Wrong codes or refusals: a constant missing below `fn` only (A6.2, now `MISSING`); blanks inside `«»` (A6.3, now
  accepted).
- Unclear text: unsafe and partial constants that nothing reaches (A6.4, the gate did not change); two rows with one path
  (A6.7); two codes for a swap case (A6.8).
- The reviewers' probes on this gate: MiniMax 33 of 33 as required, Astra's six as A6 demands (`replay/`).
- Metadata is compared now, so honest types that hold metadata must stay accepted: five of five accepted
  (`gate/verification/metadata/`). Lean's elaborator removes metadata from inductive types, so these were put into the
  kernel directly. An earlier try with elaborated types showed little: six of its seven programs held no metadata.

- The suite has 134 new rows for A6 and 5 changed ones (A6.8). Its author did not see the gate. The gate passed all 438 in
  the first run; nothing in it was changed afterwards.

## New in exit pack 4, since pack 3

- Finding B1 (MiniMax): a row could name a file that is not called like its module, and a wrong stem was used to look
  for other parts. Fixed, A5.1. Before: 5 such cases accepted; now all refused with `PARTS`.
- Binder names and binder information are part of the comparison with the kernel (A5.3). Before: 2 cases accepted;
  now `KERNEL`.
- Module names with a dot inside `«»` (`A.«x.y»`) were refused with `PARTS`. Found by the new suite; a wrong refusal, not
  a wrong acceptance. Fixed in `moduleName`.
- First run of the new suite: 299 of 304. Four cases ran into the time limit on an overloaded host and passed alone
  later; the fifth was the fault above. After the fix everything was run again.
- A5.2 writes down what a verdict covers and what the caller must do.

## New in exit pack 3, since pack 2

- Finding 1 (missing recursor accepted): fixed, A4.1; rows `incomplete_*`, cases `used_*` in `r4-cases`.
- Finding 2 (absolute manifest path accepted): fixed, A4.2; rows `manifest_path_*`.
- A4.3: one rule for file parts; rows `part_named.*`.
- The open readings B1 to B4 are settled in A4.4. Every swap row now has one code.
- A4.5 settles the two points the suite author raised. It was written by the coordinator after the run and changes no
  expected code.

Exit criterion: each refusal has its own code and an accepted twin; false gates fail; decoding is proved.

## Run (Lean 4.37.1, x86-64 Linux, about 4 GB; the full suite took 21 minutes on 8 threads)

    gate/build.sh <toolchain> gate/src <new build dir>
    gate/verification/small.sh <toolchain> <build dir> <new output dir>      # 6 minutes
    suite/replace-gate/selfcheck.sh <toolchain> <absolute gate/src>
    suite/replace-gate/run.sh <toolchain> <absolute gate/src> <build dir>/gate-command.sh [--only regex]

## Limits

The gate trusts the Lean 4.37.1 kernel and runtime. An `.olean` is mapped, not parsed. It says nothing about the code
Lean compiled for a user module. Not covered by the suite: see the end of `suite/RESULT.md`.
