"""Differential test of the ISA model against qemu-aarch64, for the instructions in the coverage table.
usage: cases.py QEMU WORKDIR NSEEDS   (writes WORKDIR/cases.txt and qemu.txt; Run.lean writes model.txt)
QEMU = "native" runs the same programs directly on an ARM64 Linux machine with 128-bit SVE vectors; qemu.txt then holds the hardware's answers.
Pin the caller (taskset -c CORE) to choose the core."""
import os, random, struct, subprocess, sys
QEMU, WD, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
CODE, DATA, MEM = 0x400000, 0x500000, 0x501000
# x0..x15 random small/large; x16 = MEM, x17 = MEM+512 are reserved bases; x18 index 0..7
C = {
# --- compaction, SVE
 'whilelo.s x': 'whilelo p1.s, x18, x2', 'whilelo.d x': 'whilelo p1.d, x18, x2', 'whilelo.s edge': 'whilelo p1.s, x0, x1',
 'whilelt.d': 'whilelt p1.d, x0, x1', 'ptrue': 'ptrue p5.s\nptrue p6.d\nptrue p7.b', 'cntw/cntd': 'cntw x3\ncntd x4\nincw x5\nincd x6',
 'ld1w': 'ld1w {z3.s}, p1/z, [x16]\nld1w {z4.s}, p2/z, [x16, x18, lsl #2]\nld1w {z5.s}, p3/z, [x16, #2, mul vl]',
 'ld1d': 'ld1d {z3.d}, p1/z, [x16]\nld1d {z4.d}, p2/z, [x16, x18, lsl #3]\nld1d {z5.d}, p3/z, [x16, #2, mul vl]',
 'st1w': 'st1w {z3.s}, p1, [x17]\nst1w {z4.s}, p2, [x17, x18, lsl #2]\nst1w {z5.s}, p3, [x17, #2, mul vl]',
 'st1d': 'st1d {z3.d}, p1, [x17]\nst1d {z4.d}, p2, [x17, x18, lsl #3]\nst1d {z5.d}, p3, [x17, #2, mul vl]',
 'cmphi.s': 'cmphi p4.s, p1/z, z1.s, z2.s', 'cmphi.d': 'cmphi p4.d, p1/z, z1.d, z2.d',
 'cmphi imm': 'cmphi p4.s, p1/z, z1.s, #77\ncmphi p5.d, p2/z, z1.d, #3',
 'cmplo/cmphs': 'cmplo p4.s, p1/z, z1.s, z2.s\ncmphs p5.d, p1/z, z1.d, z2.d', 'cmplo imm': 'cmplo p4.s, p1/z, z30.s, #100',
 'cmpgt/ge': 'cmpgt p4.s, p1/z, z1.s, z2.s\ncmpge p5.d, p2/z, z1.d, z2.d', 'cmpeq/ne': 'cmpeq p4.s, p1/z, z30.s, z31.s\ncmpne p5.d, p2/z, z30.d, z31.d',
 'compact.s': 'compact z3.s, p1, z1.s\ncompact z4.s, p2, z2.s', 'compact.d': 'compact z3.d, p1, z1.d\ncompact z4.d, p2, z2.d',
 'cntp.s': 'cntp x3, p1, p2.s\ncntp x4, p3, p3.s', 'cntp.d': 'cntp x3, p1, p2.d\ncntp x4, p3, p3.d',
 'incp.s': 'incp x3, p1.s\nincp x4, p2.s', 'incp.d': 'incp x3, p1.d\nincp x4, p2.d',
 'dup z,gpr': 'mov z3.s, w1\nmov z4.d, x2',
 'sve compaction loop u32': '''mov x3, #0
mov x4, #0
mov x5, #29
mov z9.s, w1
whilelo p1.s, x3, x5
1: ld1w {z1.s}, p1/z, [x16, x3, lsl #2]
cmphi p2.s, p1/z, z1.s, z9.s
compact z2.s, p2, z1.s
cntp x6, p1, p2.s
st1w {z2.s}, p1, [x17, x4, lsl #2]
add x4, x4, x6
incw x3
whilelo p1.s, x3, x5
b.first 1b''',
 # stores with a predicate for all 15 inputs, so it may write past the kept elements and past 15: a test of
 # the instructions, not of a correct filter
 'sve compaction loop u64': '''mov x3, #0
mov x4, #0
mov x5, #15
mov z9.d, x1
whilelo p1.d, x3, x5
1: ld1d {z1.d}, p1/z, [x16, x3, lsl #3]
cmphi p2.d, p1/z, z1.d, z9.d
compact z2.d, p2, z1.d
whilelo p3.d, xzr, x5
st1d {z2.d}, p3, [x17, x4, lsl #3]
incp x4, p2.d
incd x3
whilelo p1.d, x3, x5
b.mi 1b''',
# --- compaction, NEON
 'tbl 16b': 'tbl v3.16b, {v1.16b}, v31.16b\ntbl v4.16b, {v1.16b, v2.16b}, v31.16b\ntbl v5.8b, {v1.16b}, v31.8b',
 'tbx': 'tbx v3.16b, {v1.16b}, v31.16b', 'addv': 'addv s3, v1.4s\naddv b4, v1.16b\naddv h5, v1.8h',
 'cmhi': 'cmhi v3.4s, v1.4s, v2.4s\ncmhi v4.2d, v1.2d, v2.2d\ncmhi v5.4s, v30.4s, v31.4s', 'bic v': 'bic v3.16b, v1.16b, v2.16b\nand v4.16b, v1.16b, v2.16b',
 'ldp/stp q': 'ldp q3, q4, [x16]\nldp q5, q6, [x16, #32]\nstp q3, q6, [x17]\nstp q1, q2, [x17, #64]',
 'ldr/str q,d': 'ldr q3, [x16, x18, lsl #4]\nldr q4, [x16], #16\nstr q3, [x17, #32]\nstr d1, [x17], #8\nldr d5, [x16, #24]',
 'dup/umov/ins': 'dup v3.4s, w1\ndup v4.2d, x2\numov w3, v1.s[1]\nmov x4, v2.d[1]\nfmov w5, s1\nfmov x6, d2\nmov v5.d[1], x1',
 'ushr/xtn/uzp1/cnt/zip/umaxv': 'ushr v3.4s, v1.4s, #31\nxtn v4.2s, v1.2d\nuzp1 v5.4s, v1.4s, v2.4s\ncnt v6.16b, v1.16b\nzip1 v7.4s, v1.4s, v2.4s\numaxv s8, v1.4s\nshrn v9.4h, v1.4s, #16',
 'neon compaction body u32': '''dup v9.4s, w1
ldr q1, [x16]
cmhi v2.4s, v1.4s, v9.4s
bic v3.16b, v2.16b, v28.16b
addv s3, v3.4s
fmov w6, s3
and x6, x6, #15
ldr q4, [x16, x6, lsl #4]
tbl v5.16b, {v1.16b}, v4.16b
add x7, x17, x18, lsl #2
str q5, [x7]''',
# --- crc32c
 'crc32cx': 'crc32cx w3, w1, x2\ncrc32cw w4, w1, w2\ncrc32cb w5, w1, w2', 'pmull 1q': 'pmull v3.1q, v1.1d, v2.1d\npmull2 v4.1q, v1.2d, v2.2d',
 'eor3 v': 'eor3 v3.16b, v1.16b, v2.16b, v4.16b', 'eor3 z': 'eor3 z3.d, z3.d, z1.d, z2.d', 'eor v': 'eor v3.16b, v1.16b, v2.16b',
 'sve pmullb/t.q': 'pmullb z3.q, z1.d, z2.d\npmullt z4.q, z1.d, z2.d',
# --- matmul
 'fmla v.2d vec': 'fmla v24.2d, v25.2d, v26.2d', 'fmla v.2d elem': 'fmla v24.2d, v25.2d, v26.d[0]\nfmla v27.2d, v25.2d, v26.d[1]',
 'fmla z.d': 'ptrue p7.d\nfmla z24.d, p7/m, z25.d, z26.d\nfmla z27.d, p1/m, z25.d, z26.d', 'fmla z.d idx': 'fmla z24.d, z25.d, z2.d[1]',
 'fmadd d': 'fmadd d3, d25, d26, d24', 'fadd/fmul v.2d': 'fadd v3.2d, v25.2d, v26.2d\nfmul v4.2d, v25.2d, v26.2d', 'fadd/fmul d': 'fadd d3, d25, d26\nfmul d4, d25, d26',
 'fadd/fmul z.d': 'fadd z3.d, z25.d, z26.d\nfmul z4.d, z25.d, z26.d', 'ld1r': 'ld1r {v3.2d}, [x16]', 'ld1rd z': 'ld1rd {z3.d}, p1/z, [x16, #8]',
# --- max_subarray
 'add v.2d': 'add v3.2d, v1.2d, v2.2d', 'cmgt+bsl': 'cmgt v3.2d, v1.2d, v2.2d\nbsl v3.16b, v1.16b, v2.16b\ncmgt v4.2d, v1.2d, #0\nbif v5.16b, v1.16b, v4.16b',
 'smax z.d': 'smax z1.d, p1/m, z1.d, z2.d\nsmax z3.d, z3.d, #0', 'add z.d': 'add z3.d, z1.d, z2.d\nadd z4.d, p1/m, z4.d, z2.d',
 'csel': 'cmp x1, x2\ncsel x3, x1, x2, gt\ncsel x4, x1, x2, hi\ncset x5, lt\nsubs x6, x1, x2\nadds x7, x1, x2\ncsinc x8, x1, x2, vs',
 'smax v.4s (no .2d form)': 'smax v3.4s, v1.4s, v2.4s',
# --- chacha20
 'add v.4s': 'add v3.4s, v1.4s, v2.4s', 'shl/sri': 'shl v3.4s, v1.4s, #12\nsri v3.4s, v1.4s, #20\nshl v4.4s, v1.4s, #7\nsri v4.4s, v1.4s, #25', 'rev32 8h': 'rev32 v3.8h, v1.8h',
 'ext v': 'ext v3.16b, v1.16b, v2.16b, #4\next v4.16b, v1.16b, v1.16b, #12', 'xar z.s': 'xar z3.s, z3.s, z1.s, #16', 'ld4/st4': 'ld4 {v3.4s, v4.4s, v5.4s, v6.4s}, [x16]\nst4 {v3.4s, v4.4s, v5.4s, v6.4s}, [x17]',
 'ror/eor w': 'eor w3, w1, w2\nror w3, w3, #16\nadd w4, w1, w3',
# --- divisor_sum
 'udiv/msub': 'udiv x3, x1, x2\nmsub x4, x3, x2, x1\nudiv x5, x1, xzr\nudiv w6, w1, w2\nmadd x7, x1, x2, x3',
# --- scaffolding
 'ldr/str x': 'ldr x3, [x16, #8]\nldr x4, [x16, x18, lsl #3]\nldr x5, [x16], #8\nstr x3, [x17], #8\nstr x4, [x17, #16]\nldr w6, [x16, x18, lsl #2]\nstr w6, [x17, #4]\nldrb w7, [x16, #3]\nldur x8, [x16, #-1]',
 'ldp/stp x': 'stp x1, x2, [x17, #-16]!\nldp x3, x4, [x17], #16', 'cmp/b.cond': 'cmp x1, x2\nb.hi 1f\nadd x3, x3, #1\n1: b.ge 2f\nadd x4, x4, #1\n2: b.eq 3f\nadd x5, x5, #1\n3: nop',
 'cbz/cbnz/tbz': 'cbz x18, 1f\nadd x3, x3, #1\n1: cbnz x18, 2f\nadd x4, x4, #1\n2: tbz x18, #1, 3f\nadd x5, x5, #1\n3: nop', 'prfm': 'prfm pldl1keep, [x16, #256]\nprfm pldl1keep, [x16, x18, lsl #3]',
 'adrp+add': '.inst 0x90000003\nadd x3, x3, #0x123\nadr x4, .+8', 'bl/ret': 'bl 1f\nadd x3, x3, #1\nb 2f\n1: add x4, x4, #1\nret\n2: nop',
 'mov imm/logic': 'movz x3, #0x1234, lsl #16\nmovk x3, #0x5678\nmovn x4, #3\nand x5, x1, #0xff\nlsr x6, x1, #7\nlsl x7, x1, x18\nlsl x8, x2, #3',
}
PRO = ''.join(f'ldp x{i}, x{i+1}, [x29, #{8*i}]\n' for i in range(0, 28, 2)) + ''.join(f'ldr p{i}, [x30, #{i}, mul vl]\n' for i in range(16)) + \
      'add x30, x29, #512\n' + ''.join(f'ldr q{i}, [x30, #{16*i}]\n' for i in range(32)) + 'msr nzcv, xzr\nmsr fpsr, xzr\n'
EPI = 'stp x0, x1, [x29]\nmrs x0, nzcv\nmrs x1, fpsr\nstp x0, x1, [x29, #240]\n' + ''.join(f'stp x{i}, x{i+1}, [x29, #{8*i}]\n' for i in range(2, 28, 2)) + \
      'add x0, x29, #256\n' + ''.join(f'str p{i}, [x0, #{i}, mul vl]\n' for i in range(16)) + 'add x0, x29, #512\n' + ''.join(f'str q{i}, [x0, #{16*i}]\n' for i in range(32)) + \
      'mov x0, #1\nmov x1, x29\nmov x2, #8192\nmov x8, #64\nsvc #0\nmov x0, #0\nmov x8, #93\nsvc #0\n'
SETUP = 'movz x29, #0x50, lsl #16\nadd x30, x29, #256\n'
def asm(src):
    p, o = f'{WD}/t.s', f'{WD}/t.o'
    open(p, 'w').write('.text\n' + src + '\n')
    subprocess.run(['clang', '--target=aarch64-linux-gnu', '-march=armv9-a+sve2+sve2-aes+sha3+aes+crc', '-c', p, '-o', o], check=True)
    b = open(o, 'rb').read()
    off, = struct.unpack_from('<Q', b, 0x28); es, n, si = struct.unpack_from('<HHH', b, 0x3a)
    sh = [struct.unpack_from('<IIQQQQIIQQ', b, off + i * es) for i in range(n)]
    st = b[sh[si][4]:]
    assert not any(s[1] == 4 and s[5] for s in sh), 'relocation in ' + src
    return next(b[s[4]:s[4] + s[5]] for s in sh if st[s[0]:st.index(b'\0', s[0])] == b'.text')
def elf(code, data):
    H = 0x1000
    eh = b'\x7fELF\x02\x01\x01' + bytes(9) + struct.pack('<HHIQQQIHHHHHH', 2, 183, 1, CODE, 64, 0, 0, 64, 56, 2, 0, 0, 0)
    ph = struct.pack('<IIQQQQQQ', 1, 5, H, CODE, CODE, len(code), len(code), 4096)
    code_p = code + bytes(-len(code) % 4096)
    ph += struct.pack('<IIQQQQQQ', 1, 6, H + len(code_p), DATA, DATA, len(data), len(data), 4096)
    return (eh + ph).ljust(H, b'\0') + code_p + data
pro, epi = asm(SETUP + PRO), asm(EPI)
rnd = random.Random(1)
INT = [0, 1, 2, 3, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 1, 2**64 - 2]
FPV = [0, 1 << 63, 0x3ff0000000000000, 0xbff0000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001, 1, 0x7fefffffffffffff, 0x000fffffffffffff]
r64 = lambda: rnd.choice(INT) if rnd.random() < .4 else rnd.getrandbits(rnd.choice([3, 8, 32, 64]))
fp = lambda: rnd.choice(FPV) if rnd.random() < .3 else struct.unpack('<Q', struct.pack('<d', rnd.uniform(-9, 9) * 10 ** rnd.randint(-8, 8)))[0]
def state():
    d = bytearray(8192)
    x = [r64() for _ in range(28)] + [0]
    x[16], x[17], x[18] = MEM + 16, MEM + 512, rnd.randrange(8)
    struct.pack_into('<29Q', d, 0, *x)
    for i in range(16): struct.pack_into('<H', d, 256 + 2 * i, rnd.choice([0, 0xffff, 0x1111, 0x0101, rnd.getrandbits(16), rnd.getrandbits(16)]))
    for i in range(32):
        v = [r64(), r64()] if i < 24 else [fp(), fp()] if i < 28 else [rnd.getrandbits(64) & 0x1f1f1f1f1f1f1f1f for _ in '12']
        if i in (30, 31): v = [rnd.choice([5, 7, 0x500000007, 0x700000005, 0x0302010007060504, 0x1f0e0d0c10111213]) for _ in '12']
        struct.pack_into('<2Q', d, 512 + 16 * i, *v)
    d[4096:5120] = b''.join(struct.pack('<Q', r64()) for _ in range(128))
    return bytes(d)
RUN = [] if QEMU == 'native' else [QEMU, '-cpu', 'max,sve-max-vq=1']
fc, fq = open(f'{WD}/cases.txt', 'w'), open(f'{WD}/qemu.txt', 'w')
for name, src in C.items():
    body = asm(src)
    code = pro + body + epi
    a, b = CODE + len(pro), CODE + len(pro) + len(body)
    for k in range(N):
        d = state()
        open(f'{WD}/t.elf', 'wb').write(elf(code, d)); os.chmod(f'{WD}/t.elf', 0o755)
        r = subprocess.run([*RUN, f'{WD}/t.elf'], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out = r.stdout.hex() if r.returncode == 0 and len(r.stdout) == 8192 else f'{"qemu" if RUN else "qemu-native"} rc={r.returncode} {r.stderr[:80]}'
        fc.write(f'{name}#{k}|{a}|{b}|{code.hex()}|{d.hex()}\n'); fq.write(f'{name}#{k}|{out}\n')
print(len(C), 'snippets', len(C) * N, 'cases')
