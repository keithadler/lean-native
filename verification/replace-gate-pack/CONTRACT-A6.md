# Amendment 6 to the step 1 contract (24 December 2026)

Order of precedence: A6, A5, A4, A3, A2, A1, CONTRACT. Source: the reviews of exit pack 4 (Astra `5c900a3b`, MiniMax `6ce46a76`, Grok `ae19ce38`). Every point except A6.4 makes the gate stricter or restores what the contract already said. A6.4 writes down an exception that the gate always had.

**A6.1 A block lies in one module.** An inductive block of a user module is complete only if the module that stores the type also stores all types of the block, all constructors and every recursor of A4.1. A part that only another module of the table stores counts as missing: `KERNEL`, also if nothing reaches the type. `MISSING` (A4.5) is only for a constant that no table module and no base module stores.

**A6.2 `MISSING` for `fn` too.** Step 3 looks for missing constants from `thm` and from `fn`, each on its own, also if `thm` is about another function. Both come before `AXIOM`, `UNSAFE`, `SHADOW` and the check of blocks.

**A6.3 Module names.** A component in `«»` may contain spaces and other blanks that a table line can hold; its file name contains them too. `MODNAME` stays for: a blank in a component without quotes; `/` and an inner `«` or `»` anywhere; an empty component; a quote that is not closed.

**A6.4 Unsafe and partial constants that nothing reaches.** Step 4 covers every constant outside the base except those that are unsafe or partial. The kernel does not hold these, because `replay` leaves them out, and the gate does not compare them. This gives them no way into a verdict:
- if `thm` depends on one, the answer is `UNSAFE` (step 3);
- if another safe constant of the table mentions one, the replay fails: `KERNEL`;
- if one replaces compiled code of something `fn` reaches, the attribute is `ATTR` (step 6).
A table module with `unsafe def unused : Nat := 7` that nothing mentions is therefore accepted. Any ordinary module with a `partial def` holds such constants.

**A6.5 Metadata.** The rebuild of A1.1 keeps the content of a metadata node. "Differs" in A5.3 means the content too, not only the presence of the node. The content is compared and otherwise not used; names and terms inside it are not rebuilt.

**A6.6 Parts beside the file.** "Lies beside it" (A4.3) means that the directory has an entry with this name. A symbolic link counts, also if its target does not exist.

**A6.7 One read for each path.** If two rows name the same path, the gate reads that path once and uses the same bytes for both. The answer is `MODNAME` for a repeated module and otherwise as before.

**A6.8 One code for each swap case.** A4.5 stands: a case of the suite that swaps a file while the gate runs allows exactly one code. An expectation with two codes is an error of the suite.
