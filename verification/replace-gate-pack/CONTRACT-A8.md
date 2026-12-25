# Amendment A8 (25 December 2026)

For the move from Lean 4.36.0 to 4.37.1. Found by the coordinator, not by a reviewer. The newest amendment wins.

**A8.1 The name index.** Since Lean 4.37 a module file also holds two prefix trees: `constTrie?` over `constNames` and `constants`, and `extraConstTrie?` over `extraConstNames`. `import` takes the constants from the trees and no longer reads the arrays (`Lean/Environment.lean`, `importModules`). Every other rule of this contract speaks about the arrays. So for each table module both trees must be present and be the ones Lean itself writes for the arrays: `ConstTrie.ofArrays constNames constants` and `ConstTrie.ofNames extraConstNames`. This means the same shape and order; the same names as keys, with the right stored hash at every prefix; and as value at a key the very object that stands in `constants`, not a copy of it. Anything else is `IMPORT`, checked in step 1 directly after A1.3. A file written by Lean 4.37.1 fulfils this.

Without this rule a file could show the gate one definition of `fn` and give another to everyone who imports the file, although both read the same hashed bytes (A5.2).

**A8.2 Version.** The toolchain of the contract is Lean 4.37.1. Where an older text says 4.36.0, read 4.37.1.
