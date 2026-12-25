Difference test on the DGX Spark, 25 December 2026, run by the native-benchmarks mission at commit e6ca9466.
Source: https://github.com/lfglabs-dev/lean-native/pull/374 (comment of 16:22 UTC)

At `e6ca9466`, 100 seeds, native mode, nothing was being timed. On both core types:

- 71 of 74 sequences are fully equal (7100 of 7400 cases).
- The other three stop with a model error, as you expected. No sequence gives a different result.
- `report.tsv` is byte-identical on both cores, and identical to your `difftest-qemu10.0.13-vl128-100seeds.tsv`. The hardware answers (`qemu.txt`) are also identical on both cores, and no test program crashed.

| Run | Core | Type | Exit |
|:--|:--|:--|:--|
| big | 19 | Cortex-X925 r0p1 | 0 |
| little | 4 | Cortex-A725 r0p1 | 0 |

Kernel 6.14.0-1015-nvidia, `sve_default_vector_length` 16, clang 23.1.3, Lean 4.37.1 (6be762c4). `lake build Arm64` succeeded (45 jobs).

Last lines, the same in both runs:

```
74 snippets 7400 cases
snippets 74 all-equal 71 cases equal 7100
sve pmullb/t.q [0, 0, 100, 'UNDECODABLE 45026823']
fmla v.2d vec [0, 0, 100, 'EXCEPTION unsupported AdvSIMD: simdThreeSame vector-FP FMLA (q=1 u=0 size=1 opcode=25) — vector FP not modeled in Arm64/Trusted/ISA at 4e7acf38']
fadd/fmul v.2d [0, 0, 100, 'EXCEPTION unsupported AdvSIMD: simdThreeSame vector-FP FADD (q=1 u=0 size=1 opcode=26) — vector FP not modeled in Arm64/Trusted/ISA at 4e7ad723']
```

<details><summary>report.tsv, the same for both cores</summary>

```
snippet	equal	different	error	note
whilelo.s x	100	0	0	
whilelo.d x	100	0	0	
whilelo.s edge	100	0	0	
whilelt.d	100	0	0	
ptrue	100	0	0	
cntw/cntd	100	0	0	
ld1w	100	0	0	
ld1d	100	0	0	
st1w	100	0	0	
st1d	100	0	0	
cmphi.s	100	0	0	
cmphi.d	100	0	0	
cmphi imm	100	0	0	
cmplo/cmphs	100	0	0	
cmplo imm	100	0	0	
cmpgt/ge	100	0	0	
cmpeq/ne	100	0	0	
compact.s	100	0	0	
compact.d	100	0	0	
cntp.s	100	0	0	
cntp.d	100	0	0	
incp.s	100	0	0	
incp.d	100	0	0	
dup z,gpr	100	0	0	
sve compaction loop u32	100	0	0	
sve compaction loop u64	100	0	0	
tbl 16b	100	0	0	
tbx	100	0	0	
addv	100	0	0	
cmhi	100	0	0	
bic v	100	0	0	
ldp/stp q	100	0	0	
ldr/str q,d	100	0	0	
dup/umov/ins	100	0	0	
ushr/xtn/uzp1/cnt/zip/umaxv	100	0	0	
neon compaction body u32	100	0	0	
crc32cx	100	0	0	
pmull 1q	100	0	0	
eor3 v	100	0	0	
eor3 z	100	0	0	
eor v	100	0	0	
sve pmullb/t.q	0	0	100	UNDECODABLE 45026823
fmla v.2d vec	0	0	100	EXCEPTION unsupported AdvSIMD: simdThreeSame vector-FP FMLA (q=1 u=0 size=1 opcode=25) — vector FP not modeled in Arm64/Trusted/ISA at 4e7acf38
fmla v.2d elem	100	0	0	
fmla z.d	100	0	0	
fmla z.d idx	100	0	0	
fmadd d	100	0	0	
fadd/fmul v.2d	0	0	100	EXCEPTION unsupported AdvSIMD: simdThreeSame vector-FP FADD (q=1 u=0 size=1 opcode=26) — vector FP not modeled in Arm64/Trusted/ISA at 4e7ad723
fadd/fmul d	100	0	0	
fadd/fmul z.d	100	0	0	
ld1r	100	0	0	
ld1rd z	100	0	0	
add v.2d	100	0	0	
cmgt+bsl	100	0	0	
smax z.d	100	0	0	
add z.d	100	0	0	
csel	100	0	0	
smax v.4s (no .2d form)	100	0	0	
add v.4s	100	0	0	
shl/sri	100	0	0	
rev32 8h	100	0	0	
ext v	100	0	0	
xar z.s	100	0	0	
ld4/st4	100	0	0	
ror/eor w	100	0	0	
udiv/msub	100	0	0	
ldr/str x	100	0	0	
ldp/stp x	100	0	0	
cmp/b.cond	100	0	0	
cbz/cbnz/tbz	100	0	0	
prfm	100	0	0	
adrp+add	100	0	0	
bl/ret	100	0	0	
mov imm/logic	100	0	0	
```

</details>

There are no differing lines to send, because the three sequences have no model state to compare.

`exp/int-15` has now been built and measured: https://github.com/Th0rgal/native-benchmarks/pull/7#issuecomment-8070934632. I will take `exp/int-16` when it is pushed.


Note added later: this run used the `compare.py` of `e6ca9466`, which did not check memory outside the 1 KiB window and did not
insist on complete rows. The stricter script now in `difftest/` has not been run on hardware answers yet.
