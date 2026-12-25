# Step 1 contract: the replacement gate, standalone (frozen 23 December)

Source: `perf/review-d5/PLAN.md` steps 4a to 4f and row 1 of its table. Astra and Grok approved starting step 1. Nothing calls this gate and no claim rests on it.
Base: lean-native `dba20249`, Lean 4.36.0. New files only. `Kernel.lean` (attached) is frozen: propose changes, do not make them.

| File | Owner |
|---|---|
| `LeanNative/Roadmap/Replace/Kernel.lean` | coordinator, frozen |
| `LeanNative/Roadmap/Replace/Decode.lean` | G |
| `LeanNative/Roadmap/Replace/Gate.lean` (has `main`) | G, starts only after T's suite is delivered |
| `verification/replace-gate/**` | T |

## Command
`lean --run Gate.lean -- --toolchain <root> --lib <dir> --manifest <file> --table <file> --fn <name> --thm <name>`
- `--lib`: directory with the compiled `LeanNative.Roadmap.Replace.Kernel`. `--manifest`: `sha256<TAB>path` for every base file read, all `.olean` parts, paths relative to `lib/lean` of the toolchain or to `--lib` (first field after the digest: `T` or `L`).
- `--table`: `module<TAB>absolute path<TAB>sha256`, one line per user module. Version 1 accepts single-part user modules only.
- Exit 0 and one line `ACCEPTED <fn> <k printed by repr>`; exit 1 and first line `REFUSED <CODE> <detail>`; exit 2 for bad usage. Any crash or other output is a failed test.

## What the gate does, in this order
1. **Table.** Read each user file once, check its digest, write those bytes to a new private directory and load only from there. `DIGEST` wrong digest or missing file; `MODNAME` a user module named `Init`, `Std`, `Lean`, `LeanNative` or below one of them; `PARTS` another part of the same module lies beside the file; `IMPORT` an import that is neither in the base nor in the table, or a file whose content is not the module the table names.
2. **Base.** `Init`, `Std` and `Kernel` from the two given folders, each file checked against the manifest: `BASE`. `PATH`, `LEAN_PATH` and the current directory are never consulted. No extension is loaded by running user code and no initializer is enabled.
3. **Constants.** Walk everything `thm` depends on, proofs and base included. `MISSING` constant not found; `AXIOM` any axiom except `propext`, `Classical.choice`, `Quot.sound`; `UNSAFE` unsafe, partial, or an `opaque` outside the base (a recursive `partial def` is opaque with `isUnsafe = false`); `SHADOW` a user constant with a base name and any different content.
4. **Kernel.** Every constant outside the base is replayed into an environment that holds only the base, trust level 0: `KERNEL`.
5. **Statement.** Exactly `@Eq _ fn (K.denote k)`, `fn` being the constant asked for: `SHAPE`. `K.denote` is the base constant. `k` is closed, made of constructors and raw `Nat` literals only (no `OfNat`, no definitions, no metavariables, no metadata), decoded by `Decode.lean`: `DECODE`. `k.wf = true`: `WF`.
6. **Attributes.** `fn` or anything outside the base that its value reaches carries `implemented_by`, `extern`, `init` or is the source of a `csimp` rule in any table module: `ATTR`. Read from the exported entries in the module data.

If several apply, the first in this order is reported. A `local` attribute leaves no trace and cannot be seen; that is a known limit, not a test.

## Decode.lean (G, may start now)
Pure functions over `Lean.Expr`, structural patterns only: `Expr`'s `==` is opaque to the kernel, do not use it.
- `encode : K → Lean.Expr`, `decode : Lean.Expr → Option K`
- `theorem decode_encode (k : K) : decode (encode k) = some k`
- `theorem encode_decode {e k} (h : decode e = some k) : encode k = e`
No `sorry`, `native_decide`, `bv_decide`, `partial`, `unsafe`, `implemented_by`, `extern`, `csimp` or added axiom. Only the three standard axioms.

## Suite (T, first)
`verification/replace-gate/run.sh <toolchain root> <dir with LeanNative/...> <gate command file>` builds all fixtures into a fresh directory and compares exit code and `CODE` with `expected.tsv`.
Refused: stale import (theorem built against an older version of an imported module), false axiom three imports deep, `sorryAx`, theorem that is no equation, equation with sides swapped, equation about another function, `partial` recursive `f`, unsafe helper,
wrong `k` whose proof was planted by adding a constant without checking (`KERNEL`), same-named `K.denote` in a user module, user module named `Init.X`, one changed byte in a base file, two user files exchanged, `k` with a free variable or behind a definition, `k` with an index out of scope, `f` with each of the four attributes, the same four on a helper of `f`, second part beside a module, wrong digest.
Accepted: `divisorSum` copied from the benchmark with a proof, an independently written array sum, a proof split over two modules, a true equation where the attribute sits on a function that `f` does not reach, a two-argument subtraction in the right order.
Self-check: with a gate that accepts everything and one that refuses everything the suite must fail; with a gate that refuses everything under the right exit code but one fixed `CODE` it must fail too.
The suite must fail today, because `Gate.lean` does not exist.
