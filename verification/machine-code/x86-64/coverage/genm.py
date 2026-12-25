import random
L=[l.rstrip('\n').split(' ',1) for l in open('list.txt')]
skip=('jne','jb ','jmp','ret','push','pop','endbr')
T=[(i,x[1]) for i,x in enumerate(L) if not x[1].startswith(skip) or x[1].startswith('popcnt')]
a=['.text']
def M(t):
    m=0x8d5
    if '(%r8,%rax' in t or '(%rdi,%rcx' in t or '0(%rax' in t: m&=~0x10
    for p,k in (('bzhi',~0x14),('rol',~0x800),('div',0),('mulq',0x801),('imul',0x801),('xorl',~0x10),('test',~0x10),('andq',~0x10),('shrq',~0x810),('tzcnt',0x41)):
        if t.startswith(p): m&=k
    return m
for i,t in T:
    a.append(f'''.globl t{i}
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
 cmp %r12,%r12
 {t if '(%r8,%rax' not in t and '(%rdi,%rcx' not in t and '0(%rax' not in t else 'and $7,%eax'+chr(10)+' and $7,%ecx'+chr(10)+' '+t}
 pushfq
 pop %r9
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
 and ${M(t)},%r9
 mov %r9,368(%r12)
 vzeroupper
 pop %r12
 pop %rbp
 pop %rbx
 ret''')
open('tm.s','w').write('\n'.join(a)+'\n.section .note.GNU-stack,"",@progbits\n')
c='''#include <stdio.h>
#include <stdint.h>
#include <string.h>
static uint64_t s=88172645463325252ull; static uint64_t R(void){s^=s<<13;s^=s>>7;s^=s<<17;return s*2685821657736338717ull;}
static _Alignas(4096) uint8_t b[8192];
'''
c+=''.join(f'void t{i}(void*);\n' for i,_ in T)
c+='struct{const char*n;void(*f)(void*);int fl,dv;}T[]={'+','.join('{"%s",t%d,%d,%d}'%(t,i,int(L[i][0]=='matmul'),int(t.startswith('div'))) for i,t in T)+'};\n'
c+='''int main(void){for(unsigned i=0;i<sizeof T/sizeof*T;i++){uint64_t h=0,f=0;for(int r=0;r<16;r++){
 uint64_t*q=(void*)b;for(int k=0;k<1024;k++){q[k]=R();if(T[i].fl){double d=(double)(int64_t)R()*((r&1)?1e-12:1.37e-3);if(k<40||(k>=64&&k<320))memcpy(q+k,&d,8);}}
 if(T[i].dv)q[43]=(q[42]&0xffffffff)?((q[43]%(q[42]&0xffffffff))):0; if(T[i].dv)q[42]|=1ull<<63;
 T[i].f(b); f=f*31+q[46]; q[46]=0; for(int k=0;k<1024;k++)h=(h^q[k])*1099511628211ull, h^=h>>29;}
 printf("%s\\t%016llx\\t%016llx\\n",T[i].n,(unsigned long long)h,(unsigned long long)f);} return 0;}
'''
open('mm.c','w').write(c)
