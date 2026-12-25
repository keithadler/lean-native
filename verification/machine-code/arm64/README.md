# ARM64 processor model: feasibility (phase 1 of the machine-code backend)

**Result: GO for ARM.** Nothing here is part of a production build or of the compiler's trusted base yet.

The model is `arm64-semantics` of google-deepmind/code-verification at `af5086ea93b3b41e989462d01991333ff78d5553`
(Apache-2.0, `vendor/LICENSE`). `vendor/` holds 21 Lean modules, byte for byte as upstream: `git rev-parse HEAD:./vendor`
gives `ed0841f1a3af4e489bb3e008161c55652360b6c7`. No other part of that repository is used. The port to Lean 4.37.1
changes no model file; it only adds the build files.

## Measured
| | Time | Peak memory |
|---|---|---|
| Model, one module at a time | 18.7 s (slowest module 4.9 s) | 570 MiB |
| Scalar u64 sum, check of the proof | 3.7 s | 521 MiB |
| SVE filter loop, check of the proof | 6.1 s | 499 MiB |

The limits for a stop were 300 s or 14 GiB for one module. A second full build on another machine (i7-7700, 3 threads)
took 27 s, and `leanchecker` accepted both proofs there.

## Proved
Both theorems start from instruction words in memory, go through the model's own fetch and decoder, and state termination on
every path, the result, the return to `x30`, the preserved registers and which memory may change.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

- `Feas.Sum.sum_correct`: the wrapping sum of a u64 array, every length n below 2^64 for which the start state meets the
  hypotheses. Addresses wrap at 2^64; that 8n bytes of distinct memory exist is not claimed.
- `Feas.Compact.compact_correct`: the SVE loop that keeps the u32 elements above a bound (`COMPACT`), every length with
  4n + 1024 <= 2^64 and every vector length, for start states that meet the hypotheses (two separate buffers of 4n bytes
  exist only for n <= 2^61). `x0 x4 x5`, `z0 z1 z3`, `p0 p1` and the flags may change. The output needs room for all n elements and must not overlap the input; its
  bytes after the last kept element are unspecified.

`SumCheck` and `CompactCheck` give concrete start states that meet the hypotheses. The two programs are specimens for
measuring proof cost. They are not kernels, the compiler does not use them, and a general lowering will replace them.

## Instruction coverage
74 snippets, 100 random states each, compared with qemu-aarch64 10.0.13 at 128-bit vectors: 71 agree, 3 are missing in the
model, none gave a wrong value (`results/`). Compared: x0 to x27, flags, FPSR, all P and Z registers, 1 KiB of memory that the
snippets use, and that the other 6 KiB of the data pages outside the saved registers stay as they were. Not compared: x28 to
x30, SP and memory beyond those pages. A second run with QEMU 8.2.2 gives the same table.

The same test ran on real hardware, the DGX Spark, on a Cortex-X925 and a Cortex-A725 core: the same 71 agree and the same 3 are
not modelled, with no differing value (`results/difftest-spark-hardware.md`).

| Kernel | Modelled | Missing |
|---|---|---|
| Compaction, SVE | whole u32 and u64 loops, incl. `COMPACT` .s and .d, `WHILELO`, `CNTP`, `INCP` | - |
| Compaction, NEON | whole u32 body (`TBL`, `ADDV`, ...) | - |
| crc32c | `CRC32C*`, `PMULL`, `EOR3` | SVE2 `PMULLB`/`PMULLT` .q |
| matmul f64 | `FMLA` by element, SVE `FMLA`, `FMADD` | NEON vector `FADD`/`FMUL`/`FMLA` .2d |
| max_subarray, chacha20, divisor_sum | everything tried | - |

How well upstream tests these: base and NEON instructions against LLVM, Unicorn/QEMU and Sail; SVE only against QEMU at
128, 256 and 384 bits. By text search, `COMPACT` .d and `INCP` occur in upstream's SVE encoder but in no upstream test.

## Not done
- **Hardware validation is not complete.** 71 of the 74 snippets agree on one machine with 128-bit vectors; the model lacks the other 3. An instruction that the
  lowering emits and that is not among them needs its own test first. A mismatch blocks the instruction.
- The body of a NEON compaction loop is tested, not a whole loop, and nothing about NEON is proved. Vector lengths other than 128 bits are proved about the model, not tested here.
- One thread, user level, default floating-point mode. Nothing is said about signals, timing or other threads.
- No general lowering, register allocation, Lean object layout or linking.

## Reproduce
    lake build Arm64 Feas        # prints the axioms
    LEAN_PATH=.lake/build/lib/lean leanchecker Feas.Compact Feas.Sum
    python3 difftest/compare-test.py <lean> .lake/build/lib/lean    # damaged input that compare.py and Run.lean must refuse
    difftest/run.sh <qemu-aarch64> <lean> .lake/build/lib/lean <work dir> 100
