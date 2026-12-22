# Automatic algorithm rewrites

`build-exe --enable-dataflow` looks at every definition of the user's file. When one matches a rule,
it proves `original = optimized` for that definition and uses the optimized one from then on. No
annotation, hint or program name is involved.

| Rule | Theorem | Accepts | Refuses |
| :--- | :--- | :--- | :--- |
| Fold over divisors, search up to √n | `fold_small_divisors` | any fold over `0 … n-1` whose step does nothing off the divisors of `n` and whose steps commute | order-dependent steps, other residues |
| Counter-mode keystream, 16 blocks at a time | `keystream_rewrite` | message xored with words computed from the block number and fixed words | blocks that depend on earlier output, rounds that depend on the round number, big-endian output |
| Maximum subarray, one pass | `max_subarray_guarded` | all starts, all ends, best sum; `Int8`, `Int16`, `Int32` elements | `Int64` elements (sums can wrap), other comparisons |
| Matrix product, tiled or on the GPU | `contract_rewrite` | `Σ k, a[..] * b[..]` over `UInt32` with row- or column-major operands of any shape | `Float`, other accumulations |

**Proved (kernel-checked).** Each theorem above; for every rewritten program, `foo.lean_native_eq : foo = foo.lean_native`,
with axioms `propext`, `Classical.choice`, `Quot.sound` only. The work splits used by the kernels:
`Keystream.wordsLanes_eq` (SIMD lanes), `MaxSubarray.seg_cat` and `join_seg` (lanes and threads),
`Contract.entry_split` (blocks). Size and overflow conditions are tested at run time, and the
original code runs when they fail.

**Mutant-refuted.** `LeanNative/Tests/RewriteTests.lean` accepts 8 programs and refuses 7 lookalikes.
`scripts/check_rewrites.py --mutate` breaks four kernels and requires a wrong answer.

**Unchecked.** That the C and CUDA kernels compute their Lean definitions, the compilers, the driver
and the hardware: see `TRUSTED.md`.

**Outside scope.** Running time, `module` files, programs elaborated from `.olean` files, and
`--backend=lnir`.

**Example.** `def matmul … := n.fold (fun i _ out => n.fold (fun j _ out => out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out) …`
becomes `if fits then kernel n n n n 1 n 1 a b else (the original loops)`.
