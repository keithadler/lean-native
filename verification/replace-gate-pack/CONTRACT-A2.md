# Step 1 contract, amendment A2 (23 December)

Answers to the contract points in T's `EVIDENCE.md` (suite pack `c7d37d93...`). Order of precedence: A2, A1, `CONTRACT.md`.

## Settled readings
- **T-A1, command file:** run by `/bin/bash` with the gate's arguments. It sets its own `LEAN_PATH` to one directory with the gate's compiled `Kernel` and `Decode`; this replaces "`--lib` only" in A1.6. That directory is not the `--lib` under test. `main` still empties the search path.
- **T-A2, manifest:** three fields, `sha256<TAB>T|L<TAB>relative path`. A file that is read but has no line: `BASE`.
- **T-A3, module identity:** A1.5 holds. Exact value of bytes 80 to 87, little endian: `(name.hash % 0x7f0000000000) &&& ~0xffff`, checked here on `M`, `N` and `User.Init.X`. It is a short hash and can be forged: it finds mix-ups, it is no protection. The digest in the table is what binds the bytes.
- **T-A4:** a `.ir` or `.ir.sig` beside a user module is `PARTS`.
- **T-A5, A6, A8, A9, A10, A11:** as T reads them. `REFUSED` and `ACCEPTED` leave stderr empty.
- **T-A7, shadowing:** content is not compared at all. A base name repeated in a user module, or one name in two user modules, is `SHADOW`, whatever it contains and whether or not the theorem reaches it (A1.3). So the question about level names disappears.
  This refuses some projects that Lean can import (it tolerates certain repeated theorems). Accepted as a limit of version 1.
- **Order:** the rebuild of A1.1 comes after step 2; `SHADOW` for the whole table is reported in step 3, in the order `MISSING`, `AXIOM`, `UNSAFE`, `SHADOW`.

## Changes this forces in the suite
1. `shadow_denote_lies~ok` and `shadow_denote_same_meaning~ok` import a copy of `Kernel.lean`, which is now `SHADOW` itself. New twins: the same module `X` with its namespace renamed, while the theorem uses the base `K.denote`. An unchanged copy of `Kernel.lean` as module `X` becomes a refused case, `SHADOW`.
2. `module_named_*~ok` compile a module as `M` and call it `User....` in the table: now `IMPORT`. Compile them under their real name.
3. `Plant.lean` saves under the name `Planted`: save under the module's own name, or every planted case is refused for the wrong reason.

## New cases (each with a twin, evidence from stock Lean where it can show the defect)
| Case | Expected | Twin |
|---|---|---|
| `forged_word`: one cached bit cleared, `False` proved from it, used for a wrong equation | `KERNEL` | same module, honest words, true equation |
| `forged_word` in an inductive type, constructor or recursor that the theorem reaches, if one can be built; otherwise say why not | `KERNEL` | same |
| `csimp` in a table module on `Nat.gcd`, `fn` uses `Nat.gcd` | `ATTR` | the rule on a base constant that `fn` does not reach |
| `builtin_init` on `fn` | `ATTR` | on a constant that `fn` does not reach |
| `Nat.add_comm` repeated with a bogus proof | `SHADOW` | the same statement, right proof, new name |
| one name in two user modules, theorem reaches neither copy | `SHADOW` | two names |
| `constNames` naming something else than the constants; of another length | `IMPORT` | untouched module |
| `isModule = true` in a single-part module | `PARTS` | flag false |
| two leaf modules with equal imports exchanged in the table | `IMPORT` | not exchanged |
