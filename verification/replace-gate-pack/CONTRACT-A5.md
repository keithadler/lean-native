# Amendment 5 to the step 1 contract (24 December 2026)

Cause: finding B1 of the MiniMax review of exit pack 3. A row could name a file that is not a part of its module, and the search for other parts then used the wrong stem.

**A5.1 File names in the table.** The file name in a row is the last component of the row's module name (without `«»`), followed by exactly one of the five part suffixes of A4.3. Any other file name is `PARTS`. A4.3 is unchanged and uses the same stem, in the directory of the named path.

**A5.2 What a verdict covers.** The verdict is about the bytes named and hashed in the table. The gate does not know the search path of a later loader. Whoever uses a verdict must load exactly these files, with these hashes, and no other file of the same module from another directory. This was true before; it is now written down, because the review showed a loader that picks up a different `Thm.olean` one directory up. The step 3 driver must meet this and test it.

**A5.3 Comparison with the kernel (A3.4).** "Differs" includes binder names, binder information and metadata in types, values and recursor rules.
