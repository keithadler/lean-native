# Replacement gate, amendment A3 (23 December)

Order of precedence: A3, A2, A1, CONTRACT. Source: exit reviews of Astra (`86ecadac`) and Grok (`bd7e67fa`).

**A3.1 Base bytes.** Every base part that is loaded consists of the exact bytes whose digest was compared with the manifest, also if the file at its original path changes at any moment during the run. The gate copies each base part into its own private directory (mode 0700, made by the gate), hashes the copy and loads only the copy. A hard link, a symbolic link or a reflink to the original does not count as a copy, except a reflink made by a full-file clone (later writes to the original do not reach it). A part whose copy has another digest is `BASE`.
Nobody else may write in the private directory: that is an assumption about the user account, and the only one of this kind.

**A3.2 Base membership.** Only a validated base line counts: origin `T` with a path below `Init` or `Std` (or `Init.olean*`, `Std.olean*`), or origin `L` with `LeanNative/Roadmap/Replace/Kernel.olean*`. Every admitted import is a module of the table or a base module that was verified under A3.1. A manifest line of another origin or path never makes a module part of the base; an import that only such a line names is `IMPORT`.
A valid base line without its file, or a base file without its line, stays `BASE`.

**A3.3 Attributes.** `implemented_by`, `extern`, `csimp`, `init` and `builtin_init` in a user module on any reached constant are `ATTR`, a reached base constant included. "Reached" is the transitive closure from `fn` through types and values, of base definitions too; constants reached only through a proof or a type inside `fn` count. Names in attribute entries are rebuilt as in A1.1.

**A3.4 Further readings, now part of the contract.**
- All base names and all repeated generated names count for `SHADOW`, whether imported or reached or not; also one name twice in one module.
- `BASE`: the manifest and the folders agree both ways for all `.olean*` parts of `Init`, `Std` and `Kernel`. `.ir` lines are ignored.
- `MODNAME`: also a module listed twice. `IMPORT`: also an import cycle.
- `KERNEL`: also a quotient constant or an incomplete inductive block in a user module, a user constant that differs from what the kernel holds after the replay, a term that cannot be rebuilt.
- `SHAPE`: `fn` and `K.denote` without universe levels; `thm` is a theorem.
- Exit 2: a relative path, a flag given twice, an unreadable or malformed table or manifest.
- Exit 3: an internal failure, message on stderr, nothing on stdout. It is never an acceptance and never a contractual refusal, and it fails the suite.

**A3.5 Output.** Exit 0 and 1 print exactly one line and one final newline on stdout. Exit 0: `ACCEPTED <fn> <description>`. Exit 1: `REFUSED <CODE> <detail>` with a non-empty detail. The judge fails anything else, more lines included.

**A3.6 Decisions after the round 3 gate (23 December, 19:58 UTC).**
- A manifest line whose origin is neither `T` nor `L` is malformed: exit 2 (A2, T-A2). "Another origin" in A3.2 therefore only concerns an `L` line in place of a `T` line or the reverse; another path under a valid origin is ignored, and an import that only such a line names is `IMPORT`.
- Panic. By default a Lean panic prints a message and the program goes on with a default value. The gate is therefore run with `LEAN_ABORT_ON_PANIC=1`; it reads this variable first and gives exit 2 if it is not `1`. A panic then ends the process by a signal. Every exit status other than 0 is no acceptance, and any status other than 0, 1 or 2 fails the suite. The caller of the gate sets the variable (the suite, later the compiler); the generated gate command does not, so the suite can test that a run without it exits 2. The gate reports an internal failure with status 3.
- A gate that is killed may leave its private directory behind. That costs disk space, not correctness: a later run makes its own new directory and never reads an old one.
