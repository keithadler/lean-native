"""time.py <cpu> <name>=<binary>... [-- size:calls ...]: 21 alternating rounds of the suite's divisor_sum programs, pinned to
one CPU, all rounds printed. The first name is the reference; a second copy of the same file (its name with `'`) gives A/A.
Each program is timed by itself (the harness), without start-up and without its first call."""
import subprocess as sp,sys,os,shutil,statistics as st,tempfile,pathlib
cpu=sys.argv[1]; a=sys.argv[2:]; cells=[]
if "--" in a: i=a.index("--"); cells=[tuple(map(int,x.split(":"))) for x in a[i+1:]]; a=a[:i]
cells=cells or [(1,200001),(100,200001),(1000,200001),(10**4,100001),(10**5,50001),(10**6,20001),(10**9,2001),(10**12,101),(10**14,11)]
t=pathlib.Path(tempfile.mkdtemp()); v={}
for x in a:
    n,f=x.split("=",1); v[n]=t/f"p{len(v)}"; shutil.copy(f,v[n])
    if len(v)==1: v[n+"'"]=t/"p1"; shutil.copy(f,t/"p1")
env=dict(os.environ,LEAN_NUM_THREADS="1"); ref=next(iter(v)); names=list(v); N=len(names)
sp_=lambda x:100*(max(x)-min(x))/st.median(x)
for n,it in cells:
    r={k:[] for k in v}; dig=set()
    for i in range(21):
        o=names[i%N:]+names[:i%N]
        for k in(o if i%2 else o[::-1]):
            f=sp.run(["taskset","-c",cpu,v[k],str(n),str(it)],env=env,capture_output=True,text=True,check=True).stdout.split(); r[k].append(int(f[3])/(it-1)); dig.add(f[2])
    m={k:st.median(x) for k,x in r.items()}; aa=m[ref+"'"]/m[ref]-1
    print(f"n={n} calls={it-1} rounds=21 cpu={cpu} digests_equal={len(dig)==1} A/A={100*aa:+.1f}%{' undecided at 1%' if abs(aa)>.01 else ''} | "+" ".join(f"{k}={x:.1f}ns({m[k]/m[ref]:.3f})" for k,x in m.items())+" | largest spread "+f"{max(map(sp_,r.values())):.0f}%",flush=True)
    for k,x in r.items(): print("   raw",k," ".join(f"{y:.1f}" for y in x),flush=True)
