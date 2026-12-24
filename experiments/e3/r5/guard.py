"""guard.py <emitted .ll> <work dir>: take the functions around the kernel out of the emitted module, put markers in place
of the kernel and of the original function, and look which one each input reaches."""
import re,sys,subprocess as sp,pathlib
src,wd=map(pathlib.Path,sys.argv[1:]); wd.mkdir(exist_ok=True); ll=src.read_text()
fn=lambda n: re.search(r'(?ms)^define [^\n]*@'+n+r'\(.*?^}\n',ll)[0]
(wd/'m.ll').write_text("".join(map(fn,("l_matmul","l_matmul__word","l_matmul__back")))+'''@obj = global [64 x i8] zeroinitializer
@seen = global ptr null
define ptr @lean_native_rt_mk_empty_array_with_capacity(ptr %n) {
  ret ptr @obj
}
define ptr @lean_native_matmul(i64 %n, ptr %a, i64 %la, ptr %b, i64 %lb, ptr %c, i64 %lc) {
  ret ptr %c
}
define ptr @e2_fallback_l_matmul(ptr %n, ptr %a, ptr %b) {
  store ptr %n, ptr @seen
  ret ptr null
}
''')
(wd/'m.c').write_text('''#include <stdint.h>
#include <stdio.h>
void *l_matmul(void *,void *,void *); extern void *seen;
int main(void) { int bad=0,cnt=0,ran=0; uint64_t s[]={0,1,2,3,4,5,6,7,8,48,96,1000,2048,(1<<20)-1,1<<20,(1<<20)+1,1ull<<21,1ull<<31,1ull<<32,(1ull<<32)+4,(1ull<<62)+4,(1ull<<63)-1};
 for (unsigned i=0;i<sizeof s/8;i++) for (int da=-1;da<=1;da++) for (int db=-1;db<=1;db++) { uint64_t n=s[i],q=n*n,a[3]={0,q+da,q+da},b[3]={0,q+db,q+db};
  if ((q+da)>>60 || (q+db)>>60) continue; void *t=(void*)(2*n+1); seen=0; int f=l_matmul(t,a,b)!=0, want=n>=4&&n<(1<<20)&&!da&&!db; cnt++; ran+=f;
  if (f!=want || (!f && seen!=t)) { bad++; printf("WRONG n=%llu %d %d: %s\\n",(unsigned long long)n,da,db,f?"kernel":"original"); } 
  if (!da&&!db) printf("n=%llu: %s\\n",(unsigned long long)n,f?"kernel":"original"); }
 uint64_t big[8]={0},a[3]={0,16,16}; seen=0; int f=l_matmul(big,a,a)!=0; if (f||seen!=big) { bad++; puts("WRONG for an object"); } else puts("n is an object: original, same pointer");
 printf("%d inputs, kernel %d times, %d wrong\\n",cnt+1,ran,bad); return bad!=0; }''')
sp.run(['/usr/bin/clang','-Wno-override-module','-O1','-o',wd/'g',wd/'m.ll',wd/'m.c'],check=True)
sys.exit(sp.run([wd/'g']).returncode)
