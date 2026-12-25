# Amendment A7 (25 December 2026)

From the reviews of exit pack 5 (MiniMax A7.1 to A7.3, Astra A7.4 to A7.7). The newest amendment wins.

**A7.1 Metadata to the last position.** A6.5 covers all of the content of a metadata node. For a value of kind syntax this includes every source position, every piece of text kept with a position, and, for the raw text of an identifier, the text it was cut from and both ends of the cut. Lean's `==` on syntax skips these, and so does `Expr.equal`. A difference in any of them is `KERNEL`. Equal content stays accepted.

**A7.2 A name twice in one module.** The code `SHADOW` of step 3 also covers a table module that lists the same constant twice.

**A7.3 Swap cases count only the gate.** In a case of the suite that swaps a file while the gate runs (A4.5, A6.8), only an open or a close by the gate, that is by the process the suite started or one of its descendants, may trigger the swap. Reads by any other process on the machine must neither trigger it nor be counted. If the suite cannot tell on some machine whose read it was, the case is an error of the run (never a pass, never silently repeated). The gate's behaviour does not change by this rule.

**A7.4 One safety for a block.** The kernel makes the constructors and recursors of a safe inductive type itself. If a constructor or a recursor of a safe type (A4.1, with the nested `rec_1`, `rec_2`, ...) is stored as unsafe, the stored constant and the one the kernel holds are two different things under one name. The answer is `KERNEL`, whether or not anything mentions the constant. The same holds for a safe part of an unsafe type. A6.4 stays for all other unsafe and partial constants; a block that is unsafe as a whole and that no safe constant mentions is accepted.

**A7.5 A name that cannot exist.** A6.6 asks for an entry of the directory. If the name of another part would be longer than the file system allows, there is no such entry, and the row is not refused for it. This is about the name of the entry only: an existing part whose whole path is too long to be asked for is still `PARTS`. The listed file itself never counts as "beside", however its path is written (also directly below `/`).

**A7.6 Step 1 before the base.** A directory of the base that cannot be read is `BASE` (step 2). It is reported only if step 1 finds no defect in the table; in particular a missing or changed table file is `DIGEST`. A malformed manifest stays exit 2 and comes before both. If the base cannot be listed, an import below `Init` or `Std` or of the module `LeanNative.Roadmap.Replace.Kernel` is not called `IMPORT`.

**A7.7 Blanks and paths, wording only.** A blank in A6.3 is a character for which Lean's `Char.isWhitespace` holds: space, tab, carriage return, line feed. Other Unicode blanks are ordinary characters in a component, with or without quotes. "The same path" in A6.7 means the same text in the table; two spellings of one file are two reads, and each copy has to match its own digest.
