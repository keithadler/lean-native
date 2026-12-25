# ARM64 lowering: result

One theorem covers all programs of the supported subset of `K`, from the program to instruction bytes. Steps 1 to 5 are
done, on branch `mc/arm64-lowering`: `main` at d1234052, a merge of the ARM model (`mc/arm64-feasibility` at 854c2381), and
the lowering. The numbers below were measured on the bases before (90761282 and a858af62); the merge changed no file of the lowering. Outside `Loop/Mach/` and `verification/machine-code/arm64/` it changes only generated
snapshots, the source pin `TREE` in `verification/continuity/report.py` and, from the merge, `observatory/collect_observatory.py`. Final statement (`lower/ArmLower/Search.lean`; `Before` and `After` are in `Main.lean`):

```lean
theorem compile_correct {k : K} {bytes : List (BitVec 8)} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) (prog : CpuProgram) {s : St} (hs : Before k xs bytes s) :
    StepReaches prog (After k xs s) s
```

- `Before`: `bytes` mapped r-x at a 4-aligned pc; arguments per AAPCS64 with open upper bits; each input readable and apart
  from the output buffer; the buffer (pointer after the arguments) readable, writable, not executable.
- `After`: pc is the old x30; x0 or the buffer holds `k.denote xs`; no other byte and no permission changed; sp, x18-x30 and
  d8-d15 kept. The code uses no stack. `StepReaches` is about every execution and includes termination.
- `check_correct` says the same for any byte list and any hint that `check` accepts. Search and encoder are not trusted.

What `Before` and `After` do not promise:
- The flags, x0-x17, v0-v7, v16-v31 and the high halves of v8-v15 may change, as AAPCS64 allows.
- Inputs may overlap each other, but not the output buffer. The buffer is cleared first.
- The length register that follows a buffer pointer is not constrained and not used: the size comes from `K.outSize`.
- A narrow result is zero-extended in x0.
- The model is one user thread on ordinary little-endian memory. Whoever maps the bytes at run time must make them visible to
  the instruction fetch, and may not require branch landing pads (`BTI`), because the code has none.

## Covered
- `load`, `store`, `set`, `ite`, `for_`, `while_`, all scalar operations and popcount, widths i1 to i64, `Out.word`, `Out.into`.
- Vectors 4 x u32 and 2 x u64, all by NEON: load, store, splat, compare and select, and/or/xor, add/sub, rotations, windows, `lane`.
- Compaction of u32 and u64 without `VExp.compress`, which left the language: a program of `K` that moves the kept lanes by 1
  and by 2 with `sel`, `shuffle` and add. No table, no branch per word in the blocks, no SVE.
- Instances, each one application of the theorem: u64 sum, divisor sum (trial division and the pair kernel), gcd, u32 scaling,
  u64 filter, popcount, compaction of u32 and u64. `Witness.lean` meets all hypotheses for the sum and the u32 compaction.

## Missing
- No spills: more than 16 live words or 16 live vectors gives `none`, as can an unlucky colouring. About 10% of the random test
  programs are refused; in a sample of 2000 programs, before the rebase, all 196 refusals had this cause.
- `inBounds` stays a hypothesis, as in `lower_correct`. No bounds check and no `while_` fuel is compiled.
- `compile` gives `none` for `alloc`, `Out.buf`, words above 64 bits, more than 8 argument registers, vector mul, shift, min and
  max, add/sub on masks, other shuffles and other vector shapes.
- Nothing ran on real hardware, only under qemu. No object file, linking or threads.
- Compaction code is 692 bytes (u32) and 476 (u64). `mc/arm64-compress`, on top, has SVE `COMPACT`.
  Speed was not measured. The code is not tuned: `Out.into` first clears the buffer.

## Numbers (16 cores, Lean 4.37.1)
| | Time | Peak memory of a process |
|---|---|---|
| Clean build of the 23 new modules | 73 s | 2.7 GiB |
| Slowest module, `Witness` | 32 s | 2.7 GiB |
| `leanchecker` on the 23 modules | 52 s | 7.8 GiB |

- Axioms of `compile_correct`, instances and witnesses: `propext`, `Classical.choice`, `Quot.sound`.
- Lines: 3226 for any CPU (`LeanNative/Roadmap/Loop/Mach`), 2938 for ARM64 (`lower/ArmLower`), 374 in `lower/test`.
- Code size: u64 sum 60 bytes, divisor sum 372.
- Runs against `K.denote` on a Cortex-A72 of qemu: `test/run.sh 303 5000`, 18300 cases, 0 failures; 36708 more with the seeds
  101 and 202 before the last merge of `main`, for the same lowering files. Sizes 0, 1, 2,
  15, 16, 17, 1003 and random programs. Inputs end at an unmapped page. The harness reports all 3 planted faults.
- Changed bytes: `test/Tamper.lean` puts the 255 other values into every byte of the 9 examples: 549780 changes, 0 accepted.
  `mutants_refused` proves it in the kernel for each single bit of the sum.

## Commands
    git fetch origin mc/arm64-lowering; git checkout FETCH_HEAD; cd verification/machine-code/arm64/lower
    lake build                                     # all theorems
    lake env lean --run test/Tamper.lean           # 5 minutes on 16 cores
    QEMU=<qemu-aarch64> test/run.sh 1 300          # needs clang and lld
