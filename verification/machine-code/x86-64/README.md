# x86-64 processor model: feasibility (phase 1 of the machine-code backend)

**Result: GO for scalar integer code. Open for vector code:** the model has the instructions, but no vector loop is proved
yet. Nothing here is part of a production build or of the compiler's trusted base.

The model is `x86-model` of anthropics/rattle at `3237c1496bb7566637d2bacf51c67d8c984d4e56` (Apache-2.0, no Mathlib).
`fetch.sh` clones exactly this commit and applies `port.patch`, the port from Lean 4.33.1 to 4.37.1: 10 files, +22/-12.
No definition of the model changes. The patch gives a reason for each hunk; the one to read is
`X86/Proofs/Proved.lean`, where upstream's own audit learns that Lean 4.37 gives every `T.ctorIdx` an implementation.

## Measured
On an EPYC 9575F with 16 threads.

| | Time | Largest process |
|---|---|---|
| Model (`x86`) | 82 s | 1.98 GB |
| Process machine (`x86-user`) | 66 s | 1.79 GB |
| Program logic (`x86-demo`) | 32 s | 1.76 GB |
| Both proofs, model already built | 11.4 s (slowest module 7.8 s) | 1.75 GB |

The limits for a stop were 300 s or 14 GiB for one module. A second build from the pinned commit and the patch, on an i7-7700
with 3 threads, took 137, 53, 80 and 12 s. `leanchecker` accepted the proof modules there, and GNU `as` gave the proved bytes.

## Proved
Both theorems start from a list of bytes in memory and go through the model's own fetch and decoder. They state termination,
the result in RAX, the return address, RSP, unchanged memory, and that every integer register other than RAX, RDI and RSI
keeps its value. Axioms: `propext`, `Classical.choice`, `Quot.sound`; `Audit.lean` fails the build otherwise.

- `Kernels.Sum.correct`: the wrapping sum of a u64 array, 20 bytes.
- `Kernels.Crc32c.correct`: CRC-32C with `crc32 r64,m64`, 28 bytes, against a definition bit by bit (`CrcSpec.lean`).
  It also assumes SSE4.2 on every core.

Range: every length n with RDI + 8n <= 2^47. Assumed: array and stack slot are 8-byte aligned, readable and not written by
anyone else during the call; code and return address lie below 2^47. `Call.satisfiable` shows that these assumptions can be
met. `Reaches.halts` carries a result to the full machine with store buffers, paging and interrupts, for a caller that itself
ends well; no complete program is built that way here.

The two programs are specimens for measuring proof cost. They are not kernels, the compiler does not use them, and a general
lowering will replace them.

## Instruction coverage
126 instruction forms were listed for compaction (AVX-512 and AVX2), crc32c, matmul, max_subarray, chacha20, divisor_sum and
loop scaffolding. All 126 decode in the model. 119 were compared with an EPYC 9575F, 16 random states each: registers, memory
and defined flags agree for all 119 (`coverage/nativem.txt`, `modelm.txt`). Without the mask for undefined flags
(`coverage/mask.py`), 16 rows differ, in the flags column only. The other seven are jne, jb, jmp, push, pop, ret and endbr64.

## Not done
- **Vectors.** Upstream's program logic covers integer registers and aligned accesses of 8 bytes. Vector and mask registers
  and accesses of 16 to 64 bytes, which the model may tear, need new lemmas. One proved AVX-512 loop is the condition for GO.
- **Hardware.** One processor and 16 states per instruction is a first look, not phase 2. Upstream reports large hardware
  tests, but they are not in its repository. The model is tested, not proved equal to a processor.
- Floating-point rounding in the model is not proved to follow IEEE 754. This matters for matmul.
- No general lowering, register allocation, Lean object layout or linking.

## Reproduce
    ./fetch.sh
    (cd kernels && lake build && ./measure.sh)     # builds the model too; prints the axioms
    (cd kernels && lake env leanchecker Kernels.Sum Kernels.Crc32c)

`results/REPRODUCE.md` says how the coverage files and the timings were made.
