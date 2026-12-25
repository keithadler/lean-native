"""Write t.s and main.c: run every instruction of list.txt that is not a jump, call, stack or marker instruction on
STATES random register, flag and memory states. Output, one line per instruction: its text, a hash of what is observed
after each state (ZMM0 to 4, K1, RAX, RCX, RDX, RSI, RDI and 8 KiB of memory, no other register), and its flags after
each state, three hex digits each."""
STATES = 32
FLAGS = 0x8d5  # OF SF ZF AF PF CF
SKIP = ('jne', 'jb ', 'jmp', 'ret', 'push', 'popq ', 'endbr')

rows = [l.rstrip('\n').split(' ', 1) for l in open('list.txt')]
tests = [(i, kind, t) for i, (kind, t) in enumerate(rows) if not t.startswith(SKIP)]

asm = ['.text']
for i, _, t in tests:
    # Two loads have an index register; it must stay small. lea has one too, but reads no memory.
    index = 'and $7,%eax\n and $7,%ecx' if ('(%r8,%rax' in t or '(%rdi,%rcx' in t) and not t.startswith('lea') else ''
    # lea returns an address: store it relative to the buffer, so that it does not depend on where that is.
    relative = 'sub %r12,%rax' if t.startswith('lea') else ''
    asm.append(f'''.globl t{i}
t{i}: push %rbx
 push %rbp
 push %r12
 mov %rdi,%r12
 vmovdqu64 (%r12),%zmm0
 vmovdqu64 64(%r12),%zmm1
 vmovdqu64 128(%r12),%zmm2
 vmovdqu64 192(%r12),%zmm3
 vmovdqu64 256(%r12),%zmm4
 kmovq 320(%r12),%k1
 mov 328(%r12),%rax
 mov 336(%r12),%rcx
 mov 344(%r12),%rdx
 lea 512(%r12),%rsi
 lea 1536(%r12),%rdi
 lea 512(%r12),%r8
 {index}
 mov 376(%r12),%r9
 and ${FLAGS},%r9
 push %r9
 popfq
 {t}
 pushfq
 pop %r9
 {relative}
 vmovdqu64 %zmm0,(%r12)
 vmovdqu64 %zmm1,64(%r12)
 vmovdqu64 %zmm2,128(%r12)
 vmovdqu64 %zmm3,192(%r12)
 vmovdqu64 %zmm4,256(%r12)
 kmovq %k1,320(%r12)
 mov %rax,328(%r12)
 mov %rcx,336(%r12)
 mov %rdx,344(%r12)
 sub %r12,%rdi
 sub %r12,%rsi
 mov %rdi,352(%r12)
 mov %rsi,360(%r12)
 and ${FLAGS},%r9
 mov %r9,368(%r12)
 vzeroupper
 pop %r12
 pop %rbp
 pop %rbx
 ret''')
c = '''#include <stdio.h>
#include <stdint.h>
#include <string.h>
static uint64_t s = 88172645463325252ull;
static uint64_t R(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 2685821657736338717ull; }
static _Alignas(4096) uint8_t b[8192];
'''
c += ''.join(f'void t{i}(void *);\n' for i, _, _ in tests)
c += 'static const struct { const char *name; void (*run)(void *); int real, divide; } T[] = {\n'
c += ''.join('  {"%s", t%d, %d, %d},\n' % (t, i, kind == 'matmul', t.startswith('div')) for i, kind, t in tests)
c += '''};
int main(void) {
  for (unsigned i = 0; i < sizeof T / sizeof *T; i++) {
    uint64_t h = 0, *q = (void *)b; unsigned flags[%d];
    for (int r = 0; r < %d; r++) {
      for (int k = 0; k < 1024; k++) {
        q[k] = R();
        if (T[i].real) {
          double d = (double)(int64_t)R() * (r & 1 ? 1e-12 : 1.37e-3);
          if (k < 40 || (k >= 64 && k < 320)) memcpy(q + k, &d, 8);
        }
      }
      if (T[i].divide) {  /* a quotient that fits: no divide error */
        q[43] = (uint32_t)q[42] ? q[43] %% (uint32_t)q[42] : 0;
        q[42] |= 1ull << 63 | 1;
      }
      T[i].run(b);
      flags[r] = q[46]; q[46] = 0;
      for (int k = 0; k < 1024; k++) h = (h ^ q[k]) * 1099511628211ull, h ^= h >> 29;
    }
    printf("%%s\\t%%016llx\\t", T[i].name, (unsigned long long)h);
    for (int r = 0; r < %d; r++) printf("%%03x", flags[r]);
    printf("\\n");
  }
}
''' % (STATES, STATES, STATES)
if __name__ == '__main__':
    open('t.s', 'w').write('\n'.join(asm) + '\n.section .note.GNU-stack,"",@progbits\n')
    open('main.c', 'w').write(c)
