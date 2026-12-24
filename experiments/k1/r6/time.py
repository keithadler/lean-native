"""time.py <native-benchmarks> <dir> <program> [size:calls]...: 21 alternating rounds, two copies of expert C, pinned to one CPU; medians of ns per call."""
import subprocess as sp,sys,pathlib,os,shutil,statistics as st
nb,d=map(pathlib.Path,sys.argv[1:3]); p=sys.argv[3]; b=d/"c"; b.mkdir(exist_ok=True)
env=dict(os.environ,GLIBC_TUNABLES="glibc.malloc.mmap_threshold=1073741824:glibc.malloc.trim_threshold=2147483647:glibc.malloc.hugetlb=1",LEAN_NUM_THREADS="1")
src=nb/"programs"/p/"expert_x86.c"
if not src.exists(): src=src.with_name("expert.c")
sp.run(["/usr/bin/clang","-O3","-march=native","-pthread","-o",b/f"{p}.c1",src,"-lm"],check=True); shutil.copy(b/f"{p}.c1",b/f"{p}.c2")
# size, calls, calls of stock (0: not run)
cells={"max_subarray":[(16,200001,100001),(2000,40001,3),(16384,8001,0),(100000,1001,0),(1<<20,101,0),(1<<24,7,0)],
"divisor_sum":[(1,5001,101),(1000,5001,101),(10**6,5001,11),(10**9,20001,0),(10**12,1001,0),(10**14,101,0),(10**16,4,0)],
"lower_bound":[(16,200001,1001),(1000,40001,101),(16384,2001,5),(1<<20,11,0),(1<<22,4,0)],
"histogram":[(16,100001,3),(1024,100001,3),(65536,4001,0),(1<<20,301,0),(1<<24,21,0),(1<<26,7,0)],
"life":[(64,20001,11),(256,2001,3),(1024,201,0),(2048,51,0),(4096,13,0),(8192,5,0)],
"chacha20":[(1024,100001,101),(65536,3001,3),(1<<20,201,0),(1<<24,11,0)]}[p]
if sys.argv[4:]: cells=[(*map(int,a.split(":")),0) for a in sys.argv[4:]]
print("C source:",src.name)
def run(x,n,it): return sp.run(["taskset","-c","3",x,str(n),str(it)],env=env,capture_output=True,text=True,check=True).stdout.split()
for n,it,stock in cells:
    v={"C-1":b/f"{p}.c1","C-2":b/f"{p}.c2","K1":d/"k"/p,"E2":d/"e2"/p}; v={k:x for k,x in v.items() if x.exists()}
    t={k:[] for k in v}; dig=set(); l=list(v); N=len(l)
    for r in range(21):
        o=l[r%N:]+l[:r%N]
        for k in(o if r%2 else o[::-1]):
            f=run(v[k],n,it); t[k].append(int(f[3])/(it-1)); dig.add(f[2])
    s=f"{int(run(d/'stock'/p,n,stock)[3])/(stock-1):.0f}ns" if stock else "-"
    m={k:st.median(x) for k,x in t.items()}
    print(f"{p} n={n} iters={it} digests_equal={len(dig)==1} | "+" ".join(f"{k}={x:.0f}ns" for k,x in m.items())+f" stock={s} | K1/C={m['K1']/m['C-1']:.3f} C2/C={m['C-2']/m['C-1']:.3f}"+(f" E2/C={m['E2']/m['C-1']:.3f} K1/E2={m['K1']/m['E2']:.3f}" if "E2" in m else ""),flush=True)
    for k,x in t.items(): print("   raw",k," ".join(f"{y:.0f}" for y in x))
