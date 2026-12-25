# Replacement gate, step 1, round 8 (contract up to A8)

- `src/LeanNative/Roadmap/Replace/Gate.lean`: the gate. `Kernel.lean` and `Decode.lean` are unchanged.
- `verification/replace-gate-own/`: the gate author's own cases from the earlier round, unchanged.
- `build.sh`: a helper.

## Run

    ./build.sh <toolchain 4.37.1> src build            # compiles Kernel and Decode, writes build/gate-command.sh
    <suite>/replace-gate/run.sh <toolchain> src build/gate-command.sh              # the suite sets the variable itself

    sed 's/^LEAN_PATH=/LEAN_ABORT_ON_PANIC=1 LEAN_PATH=/' build/gate-command.sh > build/gate-abort.sh
    verification/replace-gate-own/run.sh <toolchain> src build/gate-abort.sh        # own cases of the first round
    python3 -I verification/r4-cases/run.py <toolchain> <r4-cases> <r4-cases> <build>   # own cases for A4

The gate needs `LEAN_ABORT_ON_PANIC=1` (A3.6). The command file holds absolute paths; build again after moving the
folder.

## A4

- A4.1: for each safe user inductive the recursor and, for nested types, `rec_1`, `rec_2`, ... must be stored in the
  table (`checkBlocks`, line 597). Without this the kernel's replay makes them silently.
- A4.2: an empty or absolute manifest path is exit 2 (`baseLines`, line 466).
- A4.3: a table file with another part of its module beside it is `PARTS` (lines 374-380). A part other than
  `.olean` may be named as long as no other part lies beside it; if it is no loadable module, a later step refuses it.
- `refuse`, `usage`, `internal` have explicit type parameters; no other change since exit pack 2.

## A8 (by the coordinator, with the move to Lean 4.37.1)

- A8.1: `loadTable` (line 431) builds both name indexes again from the rebuilt names and the stored constants and compares
  them with the stored ones: `sameTree` (line 353), `sameName` (line 346). Values are compared by address, so an equal copy of
  a constant is refused too. `verification/index-cases/` has 13 cases.
- Line numbers in the older sections are those of the version they describe.

## A7 (by the coordinator, after the review of exit pack 5)

- A7.1: `sameExpr` (line 644) adds to `Expr.equal` a walk over both terms that compares every metadata node with
  `sameData`, syntax with `sameSyntax` and `sameInfo` (lines 620-642): positions, the text around a token and both ends
  of a cut included. Found by MiniMax. `verification/same-expr/unit.lean` checks 108 pairs of terms.
- A7.2, A7.3, A7.7: no change in the gate.
- A7.4: `replayUser` (line 676) refuses with `KERNEL` a constant that is stored as unsafe or partial although the kernel
  holds one of that name. `replay` leaves unsafe constants out but makes the constructors and recursors of a safe type
  itself, so before this the stored one was never compared. Found by Astra.
- A7.5: `isEntry` lists the directory when the system answers "name too long" (that answer can mean the name or the
  whole path), and the listed file is recognised by its file name, not by its path (line 378). Found by Astra.
- A7.6: `check` (line 736) keeps an error of `findBase` until the table is loaded (lines 741-754). The manifest is
  checked before both. Found by Astra.

## A6 (by the coordinator, after the review of exit pack 4)

- A6.1: `checkBlocks` accepts a type, constructor or recursor of a block only from the module that stores the type
  (`home` in the table of constants, `here` in `checkBlocks`, line 602). Found by MiniMax.
- A6.2: missing constants are also looked for from `fn` alone (line 581). Found by Astra.
- A6.3: `moduleName` allows blanks in a component in `«»` (lines 305-307). Found by Astra.
- A6.4: no change in the gate; the comment at line 681 names the rule. Narrowed by A7.4.
- A6.5: the rebuild keeps the content of metadata nodes (line 233), so the comparison sees it.
- A6.6: `isEntry` (line 319) does not follow links, and any answer but "no such file" counts as an entry.
- A6.7: a path named twice is read once (`firstRead`, line 353).
- A6.8: concerns the suite only.

## A5 (by the coordinator, after the review of exit pack 3)

- A5.1: the file name of a row must be the last component of the module name plus one of the five part suffixes
  (lines 372-374). Before, `Thm.olean` could be listed under any name, and the search for other parts used the stem of
  the file and not that of the module.
- A5.2: no change in the gate. The verdict covers the bytes named and hashed in the table; the caller must load
  exactly these files. `ACCEPTED` for a table whose directory differs from the later search path is therefore right.
- A5.3: `sameConst` compares type, value and recursor rules with `sameExpr` (until pack 5 `Expr.equal`), which also
  compares binder names and binder information. Before, `==` ignored both.

## Quoted module names (by the coordinator, found by the suite for A5)

`moduleName` (line 296) split the name at every dot, also inside `«»`, so `A.«x.y»` was refused with `PARTS`. A dot
between `«` and `»` no longer separates. An unclosed `«` gives no module name.

## A3.6

- First thing in `main`: unless `LEAN_ABORT_ON_PANIC` is exactly `1`, exit 2, message on stderr. A panic then ends
  the process with status 134. `sha256sum` gets an empty environment, so the variable goes no further.
- A manifest origin other than `T` or `L` is exit 2.
- A killed gate leaves its private directory. A later run makes a new one (`mkdtemp`) and reads only below it.
  Checked with `strace` after `SIGKILL`: no file call names the old directory.

### Panic-capable and fallback constructs (line numbers of this version)

`Gate.lean`: no `a[i]!`, `get!`, `panic!`, `unreachable!` or other `!` call is left. `toUInt64LE!` is gone, and a
listed constant that is not stored is now exit 3 instead of being skipped.

| Lines | Construct | Why it stays |
|---|---|---|
| 330 `findCycle`, 353 `sameTree`, 454 `listBase`, 655 `sameSyntax` | `partial def` (needs an `Inhabited` result) | a total version is not simple; the run executes the body, not the default |
| 159, 174, 204, 581, 672 | `repeat`, `while` (built on a `partial` loop) | the same |
| 175, 205, 582, 673 | `Array.back` | takes a proof that the array is not empty |
| 300, 374, 503, 528 | `.elim`, `.getD #[]` | the value for "path not read yet", "no open `«`", "no suffix" and "first part", not an error case |

`Decode.lean` (not changed): none of these. Its `| _ => none` arms are explicit "does not decode" answers.

Code of the Lean library that the gate calls was not searched; a panic there ends with status 134.

## Changes for A3

- A3.1: every base part is copied into the private directory; the copy is hashed and loaded. Before, the original
  path was hashed and opened again, and a `Kernel.olean` changed in between gave `ACCEPTED`.
- A3.2: only validated base lines make a module part of the base. Before, any manifest line did. A base line now
  names exactly `Init.olean*`, `Std.olean*`, a part below `Init` or `Std`, or `Kernel.olean*`.
- A3.4: a malformed manifest is exit 2 even if the table is bad too.
- A3.4: a failing `sha256sum` or an unwritable copy is exit 3, no longer `BASE`.
- A3.5: the output line has no control characters or Unicode line separators, and the detail is never empty.
- The private directory is set to mode 0700 explicitly.
- A3.3: no change.

## Results (Lean 4.36.0)

Run by the coordinator on this version, first run: the suite of pack 5, 438 of 438; own cases 51 of 51, A4 cases 20 of 20,
metadata 5 of 5, A7 cases 10 of 10; Astra's six probes of pack 4 as A6 demands and those of pack 5 as A7 demands;
MiniMax's cases of pack 4 33 of 33, of pack 5 17 of 18 (`x5_bogus_unsafe_recursor_unreached` expects `ACCEPTED`, A7.4
demands `KERNEL`). The suite with rows for A7: see `../README.md`.

Measured in round 3, not repeated: one accepted case, median of 5 runs on 4 cores: 3.2 s before, 4.7 s after. Peak private disk: 20 KB before,
665 MB after (`TMPDIR` needs that much free per run).

## Readings

- "Reached" (A3.3) is what types, values and proofs name. The constants a literal stands for (`Nat.zero`,
  `String.ofList`) are not counted unless named.

- `build.sh` passes `-DautoImplicit=false` when it compiles `Kernel` and `Decode`; `Gate.lean` itself is elaborated by
  `lean --run` without it (note by Grok).

## Limits

- Trusted: `Gate.lean`, `Decode.lean`, the Lean 4.37.1 kernel and runtime, `/usr/bin/sha256sum`, the manifest.
- Nobody else may write in the private directory (A3.1), nor rename it: `TMPDIR` must not let another account do so.
- A killed or crashed process (signal, stack overflow) does not remove the private directory.
- A panic ends with status 134, not 3, and leaves the private directory.
- An `.olean` is mapped, not parsed: arbitrary bytes can crash the process or worse (known limit in A1).
  The rebuild covers well-formed objects with false cached words.
- The name hash in the `.olean` can be forged (A2). The digest in the table binds the bytes.
- Compiled code (IR) stored inside a user `.olean` is not compared with the definition it belongs to. The gate
  answers for the theorem and the listed attributes, not for the code that Lean would run.
- A `local` attribute leaves no trace (contract).
