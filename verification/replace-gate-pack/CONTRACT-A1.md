# Step 1 contract, amendment A1 (23 December)

`CONTRACT.md` stays as it is; where the two differ, this file holds. It only makes the gate stricter or clearer. Reason: G's experiments, rerun by the coordinator (`perf/decode-result/local-rerun.log`).

1. **Rebuild before use (new, between steps 2 and 3).** The kernel trusts the flag word cached in each `Expr`, and an `.olean` carries that word. With one bit cleared, `replay` and `leanchecker --fresh` accept `boom : False`. So every name, level and term of every user constant, inductive types, constructors and recursors included, is rebuilt through its ordinary constructors. Steps 3 to 6 read only the rebuilt constants. Same for names in attribute entries.
   Test: `forged-word`, a module with one cleared bit that proves `False` from it and uses that to prove a wrong equation. Expected `KERNEL`. Twin: same module with honest words and a true equation. Evidence: stock `leanchecker --fresh` accepts the forged file.
2. **`ATTR`** also covers `builtin_init`, and a `csimp` rule in any table module whose source is ANY constant that `fn`'s value reaches, base included. Test: a table module with a `csimp` rule on `Nat.gcd`, `fn` using `Nat.gcd`; twin: the rule on a base constant that `fn` does not reach.
3. **The gate checks by itself** what `replay` does not: new axioms; skipped unsafe and partial constants; a base name repeated in a user module, now `SHADOW` whatever its content (`replay` skips a base theorem's name even with a bogus proof); two user modules defining one name (`SHADOW`); `constNames` different from the names inside the constants, or differing lengths (`IMPORT`).
   Test: `Nat.add_comm` repeated with a bogus proof, expected `SHADOW`.
4. **`PARTS`** also refuses a user module with `isModule = true`.
5. **`IMPORT`, module identity:** an `.olean` holds no module name; compare the name hash in its base address (bytes 80 to 87) with the table's module name.
6. **Start-up:** `LEAN_PATH` may be set to `--lib` only, so that `Gate.lean` can import `Decode`. `main` then empties the search path and uses explicit paths for everything. A leading `--` in the arguments is dropped.
7. **`check/Examples.lean`** shows equations only. Its style, `k` behind a name, is refused with `DECODE`; fixtures write `k` inline with `nat_lit`.
8. **Digests:** `/usr/bin/sha256sum` by absolute path with an empty environment is allowed. It joins the trust list.

Known limit, stated and not tested: an `.olean` is mapped into memory, not parsed, so a file with arbitrary bytes can break the gate process itself. A1.1 covers well-formed objects with false cached words only. Whether step 3 needs a text form that the gate parses itself goes to the reviewers with draft 6.
