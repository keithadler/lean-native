# x86-64 processor model: feasibility (phase 1 of the machine-code backend)

**Result: GO for scalar integer code and for AVX-512 integer kernels.** An AVX-512 loop and one step of an AVX-512 compaction
are proved from their bytes. Open: a whole compaction loop, floating point, masked memory accesses, AVX2 code. Nothing here is
part of a production build or of the compiler's trusted base.

The model is `x86-model` of anthropics/rattle at `3237c1496bb7566637d2bacf51c67d8c984d4e56` (Apache-2.0, no Mathlib).
`fetch.sh` clones exactly this commit and applies `port.patch`, the port from Lean 4.33.1 to 4.37.1: 10 files, +46/-12.
No definition of the model changes its meaning; two parameters named `given`, now a keyword, are escaped. The patch gives a
reason for each hunk. The one to read is `X86/Proofs/Proved.lean`: upstream's own audit rejects every `implemented_by`, but
since 4.37 Lean itself adds one to `T.ctorIdx` for most types with several constructors. The audit now accepts exactly the
term that Lean generates, and only if `T.ctorIdx` is right on every constructor. `audit-test.lean` checks that five forged
replacements are rejected.

## Measured
On an EPYC 9575F with 16 threads.

| | Time | Largest process |
|---|---|---|
| Model (`x86`) | 82 s | 1.88 GiB |
| Process machine (`x86-user`) | 66 s | 1.71 GiB |
| Program logic (`x86-demo`) | 32 s | 1.68 GiB |
| The two scalar proofs, model already built, one module after the other | 19 s (slowest 7.8 s) | 1.67 GiB |
| Vector layer and the two vector proofs, the same way | 19 s (slowest 2.6 s) | 1.68 GiB |

The 1.7 GiB in the last two rows are `Audit.lean`, which imports all four proofs. Without it the largest process has 1.03 GiB
for the scalar proofs and 1.05 GiB for the vector ones.

The limits for a stop were 300 s or 14 GiB for one module. The logs are in `results/`. `leanchecker` accepts the proof modules,
and GNU `as` gives the proved bytes.

## Proved
All theorems start from a list of bytes in memory and go through the model's own fetch and decoder. Axioms: `propext`,
`Classical.choice`, `Quot.sound`; `Audit.lean` fails the build otherwise.

### Scalar programs
Both theorems state termination, the result in RAX, the return address, RSP 8 higher, unchanged memory, and that every other
integer register except RDI and RSI keeps its value.

- `Kernels.Sum.correct`: the wrapping sum of a u64 array, 20 bytes.
- `Kernels.Crc32c.correct`: CRC-32C with `crc32 r64,m64`, 28 bytes, against a definition bit by bit (`CrcSpec.lean`).
  It also assumes SSE4.2 on every core.

Range: every length n with RDI + 8n <= 2^47. Assumed: array and stack slot are 8-byte aligned, readable and not written by
anyone else during the call; code and return address lie below 2^47. `Call.satisfiable` shows that these assumptions can be
met. `Reaches.halts` carries a result to the full machine with store buffers, paging and interrupts, for a caller that itself
ends well; no complete program is built that way here.

### Vector programs
Upstream's program logic covers integer registers and aligned accesses of 8 bytes. A layer in new files adds vector and mask
registers and unmasked loads and stores of 16, 32 and 64 bytes at any address; the model may tear such an access or let it cross
a page. A wide store can also write some pieces, take a page fault and start again on partly written memory, so `Vec.Step` is
stated for every partly written memory. The model is unchanged.

- `Kernels.AddConst.correct`: add EDX to every u32 of an array, 65 bytes: a loop over 64-byte vectors, then a scalar tail. For
  every length n with RDI + 4n <= 2^47 and **any alignment of the array**, the array holds the new words, no other byte of memory
  changes, and the call returns with RSP 8 higher. RAX, RDI and RSI are not specified; every other integer register is kept.
  Mask registers and ZMM16 to 31 are unchanged, ZMM2 to 15 keep their low 128 bits (`vzeroupper` clears the rest), ZMM0 and 1 are
  overwritten.
- `Kernels.Compact.correct`: one step of a compaction, 47 bytes, with `vpcmpltud`, `vpcompressd`, `kmovw` and `popcnt`. Of the 16
  words at RDI, those below ESI (unsigned) are at RDX in their order, followed by zeros up to 64 bytes; no other byte changes;
  RAX is their number and RDX is advanced past them. Input and output may overlap in any way. `Compact.step` states the same
  before `vzeroupper`, for use in a loop. **The loop, its tail and the running output size are not proved.** Each step needs 64
  writable bytes at the output.

Assumed for both: code, data and return slot are mapped with the right permissions and not written by anyone else during the
call; the data written is apart from code and return slot; no two linear addresses share a physical byte; the return slot is
8-byte aligned; code and return address lie below 2^47; every core has AVX and AVX512F, for `Compact` also POPCNT, and the
operating system has enabled the AVX-512 state. All of it lies in the lower half of the address space: RSP and the end of the
code are below 2^47, and the data ends at or below 2^47: the array of `AddConst`, and both the input and the output of `Compact`.
"At any address" means any address and alignment within these bounds. "Apart" is asked of the address RDI for length 0 too: an empty array must not point into the middle
of the code or of the return slot. `AddConst.satisfiable` and `Compact.satisfiable` show that these assumptions
can be met together. `Vec.Halts.total` carries a result to the full machine, again without a complete program.

`listing/check.sh` compares the proved bytes with the output of GNU `as` and runs them on the processor: `AddConst` on lengths
0 to 80 at offsets 0 to 63, `Compact` on 8192 pairs of offsets, half of them overlapping. No result was wrong on the EPYC. On the
model 160 and 128 of these runs were repeated, none wrong.

All four programs are specimens for measuring proof cost. They are not kernels, the compiler does not use them, and a general
lowering will replace them.

## Instruction coverage
126 instruction forms were listed for compaction (AVX-512 and AVX2), crc32c, matmul, max_subarray, chacha20, divisor_sum and
loop scaffolding. All 126 decode in the model. 119 were compared with hardware (AMD EPYC, family 26 model 68, in a virtual
machine), 32 random states each: the observed registers, 8 KiB of memory and the defined flags agree for all 119
(`coverage/compare.log`). Observed are ZMM0 to 4, K1, RAX, RCX, RDX, RSI and RDI. A change in another register would not show;
`vzeroupper`, for example, changes ZMM0 to 15. Twelve rows
differ only in flags that the manual leaves undefined. The other seven forms are jne, jb, jmp, push, pop, ret and endbr64.

## Not done
- **Vectors.** A whole compaction loop, masked loads and stores, AVX2 programs, floating point.
- **Hardware.** One processor and 32 states per instruction is a first look, not phase 2. Upstream reports large hardware
  tests, but they are not in its repository. The model is tested, not proved equal to a processor.
- Floating-point rounding in the model is not proved to follow IEEE 754. This matters for matmul.
- No general lowering, register allocation, Lean object layout or linking.

## Reproduce
    ./fetch.sh
    (cd kernels && lake build && ./measure.sh)     # builds the model too; prints the axioms
    (cd kernels && lake env leanchecker Kernels.Sum Kernels.Crc32c Kernels.AddConst Kernels.Compact)
    kernels/listing/check.sh                       # the last two programs need AVX-512

`results/REPRODUCE.md` says how the coverage files and the timings were made.
