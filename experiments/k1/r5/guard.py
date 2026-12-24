"""guard.py <dir of .ll> <work dir>: take the wrapper out of the emitted module, put markers in place of the kernel and
of the original function, and look which one each size reaches."""
import re,sys,subprocess as sp,pathlib
src,wd=map(pathlib.Path,sys.argv[1:]); wd.mkdir(exist_ok=True)
def fn(ll,name): return re.search(r'(?ms)^define [^\n]*@'+name+r'\(.*?^}\n',ll)[0]
q=fn((src/'nqueens.k.lnir.ll').read_text(),'l_run')
(wd/'q.ll').write_text(q+'''define i64 @e2_loop(i64 %x) {
  ret i64 1
}
define i64 @e2_fallback_l_run(i32 %x) {
  ret i64 0
}
''')
w=fn((src/'walsh_hadamard.k.lnir.ll').read_text(),'l_walshHadamard')
(wd/'w.ll').write_text(w+'''@obj = global [64 x i8] zeroinitializer
define ptr @lean_native_rt_mk_empty_array_with_capacity(ptr %n) {
  ret ptr @obj
}
define ptr @k1_walsh_hadamard(ptr %a, i64 %b, ptr %c, i64 %d) {
  ret ptr %c
}
define ptr @e2_fallback_l_walshHadamard(ptr %x) {
  ret ptr null
}
''')
(wd/'m.c').write_text('''#include <stdint.h>
#include <stdio.h>
uint64_t l_run(uint32_t); void *l_walshHadamard(void *);
int main(void) { uint32_t q[]={0,1,2,15,31,32,33,34,63,64,65,1u<<16,1u<<31,(1u<<31)+32,0xffffffffu}; int bad=0;
 for (int i=0;i<15;i++) { int f=l_run(q[i]); printf("nqueens n=%u: %s\\n",q[i],f?"kernel":"original"); bad+=f!=(q[i]<=32); }
 uint64_t s[80]; int m=0; for (int k=0;k<64;k++) s[m++]=1ull<<k;
 uint64_t t[]={0,3,5,6,33,1000,(1ull<<32)-1,(1ull<<32)+1,(1ull<<61)+1,(1ull<<61)+2,~0ull}; for (int i=0;i<11;i++) s[m++]=t[i];
 for (int i=0;i<m;i++) { uint64_t o[3]={0,s[i],s[i]}; int f=l_walshHadamard(o)!=0, want=s[i] && !(s[i]&(s[i]-1)) && s[i]<(1ull<<32);
  printf("walsh size=%llu: %s\\n",(unsigned long long)s[i],f?"kernel":"original"); 
  if(f!=want){ if (s[i]>>61) puts("  ^ 8*size wraps: no such array fits in memory, excluded by the premise Object"); else { puts("  ^ WRONG"); bad++; } } }
 printf("%d wrong\\n",bad); return bad!=0; }''')
sp.run(['/usr/bin/clang','-Wno-override-module','-O1','-o',wd/'g',wd/'q.ll',wd/'w.ll',wd/'m.c'],check=True)
sys.exit(sp.run([wd/'g']).returncode)
