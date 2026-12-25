# Replacement gate, amendment A4 (23 December)

Order of precedence: A4, A3, A2, A1, CONTRACT. Source: the three exit reviews of pack 2 (Astra `aa9d14b2`, Grok `f19ac366`, MiniMax `3703463b`).

**A4.1 Recursors.** An inductive block in a user module is complete only if it stores every recursor the kernel makes for it: `<type>.rec` for each type of the block, and `rec_1` to `rec_n` under the first type of the block, where `n` is the number of nested occurrences (`numNested`). A missing one is `KERNEL`, whether or not `fn` or `thm` reaches the type.

**A4.2 Manifest paths.** The path field of a manifest line is a non-empty relative path. An empty or an absolute path is malformed: exit 2, also on a line nothing uses. Another relative path under a valid origin stays ignored (A3.6).

**A4.3 Parts, both directions.** The parts of a module are `X.olean`, `X.olean.server`, `X.olean.private`, `X.ir` and `X.ir.sig`. If the table names one of them and any other one lies beside it, that is `PARTS`, also if the table names a part other than `X.olean`.

**A4.4 The open readings are settled** (three reviewers, same answer).
- B1: the gate reads a user file once. A change after that read has no effect, so the gate judges the original bytes: `KERNEL` in the swap cases, whose original bytes are a false theorem. `DIGEST` if the change came before that read.
- B2: a `T` line that names `Kernel.olean` gives no membership: `IMPORT`.
- B3: an attribute entry of a user module on a reached base constant is `ATTR`.
- B4: a wrong cached hash in a name is repaired by the rebuild and is no reason for a refusal; the rebuilt theorem is judged.

**A4.5 Two points raised by the suite author.**
- If `thm` or `fn` itself uses a recursor that its block does not store, step 3 answers before the block is checked: `MISSING`. The order of the steps is unchanged; A4.1 holds for every other incomplete block.
- The gate opens each input file once and works on what that read gave (A3.1 for the base, A4.4 B1 for user files). The swap cases of the suite allow one code for this reason: a gate that opens a file a second time does not meet the contract.
