"""time.py <native-benchmarks> <dir>: 11 alternating rounds, two copies of expert C, pinned to one CPU; medians of ns per call."""
import subprocess as sp,sys,pathlib,os,shutil,statistics as st
nb,d=map(pathlib.Path,sys.argv[1:]); b=d/"c"; b.mkdir(exist_ok=True)
env=dict(os.environ,GLIBC_TUNABLES="glibc.malloc.mmap_threshold=1073741824:glibc.malloc.trim_threshold=2147483647:glibc.malloc.hugetlb=1",LEAN_NUM_THREADS="1")
for p in("walsh_hadamard","nqueens"):
    sp.run(["/usr/bin/clang","-O3","-march=native","-pthread","-o",b/f"{p}.c1",nb/"programs"/p/"expert.c","-lm"],check=True); shutil.copy(b/f"{p}.c1",b/f"{p}.c2")
cells=[("walsh_hadamard",1024,20001,1),("walsh_hadamard",65536,301,0),("walsh_hadamard",1<<20,21,0),("nqueens",7,20001,1),("nqueens",12,31,1),("nqueens",14,4,0)]
for p,n,it,stock in cells:
    v={"C-1":b/f"{p}.c1","C-2":b/f"{p}.c2","K1":d/"k"/f"{p}.k","E2":d/f"{p}.e2"}; t={k:[] for k in v}; dig=set()
    for r in range(11):
        o=list(v)[r%4:]+list(v)[:r%4]
        for k in(o if r%2 else o[::-1]):
            f=sp.run(["taskset","-c","3",v[k],str(n),str(it)],env=env,capture_output=True,text=True,check=True).stdout.split(); t[k].append(int(f[3])/(it-1)); dig.add(f[2])
    if stock:
        i2=3; f=sp.run(["taskset","-c","3",d/"stock"/p,str(n),str(i2)],env=env,capture_output=True,text=True,check=True).stdout.split(); s=f"{int(f[3])/(i2-1):.0f}"
    else: s="-"
    m={k:st.median(x) for k,x in t.items()}
    print(f"{p} n={n} iters={it} digests_equal={len(dig)==1} | "+" ".join(f"{k}={x:.0f}ns" for k,x in m.items())+f" stock={s}ns | K1/C={m['K1']/m['C-1']:.3f} C2/C={m['C-2']/m['C-1']:.3f} E2/C={m['E2']/m['C-1']:.3f} K1/E2={m['K1']/m['E2']:.3f}",flush=True)
    for k,x in t.items(): print("   raw",k," ".join(f"{y:.0f}" for y in x))
