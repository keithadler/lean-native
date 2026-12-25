"""par_time.py <cpu list> <name>=<binary>... -- size:calls ...: 21 alternating rounds, all printed. The first name is the reference;
a second copy of the same file (name with ') gives A/A. Every program may use the whole cpu list. Before the rounds each
program runs once per size under strace, and the number of clone calls per call of the kernel is printed: threads really start."""
import subprocess as sp,sys,os,shutil,statistics as st,tempfile,pathlib,re
cpu=sys.argv[1]; a=sys.argv[2:]; i=a.index("--"); cells=[tuple(map(int,x.split(":"))) for x in a[i+1:]]; a=a[:i]
t=pathlib.Path(tempfile.mkdtemp()); v={}
for x in a:
    n,f=x.split("=",1); v[n]=t/f"p{len(v)}"; shutil.copy(f,v[n])
    if len(v)==1: v[n+"'"]=t/"p1"; shutil.copy(f,t/"p1")
env=dict(os.environ,LEAN_NUM_THREADS="1"); ref=next(iter(v)); names=list(v); N=len(names)
def clones(p,n,k):
    e=sp.run(["strace","-f","-e","trace=clone,clone3",p,str(n),str(k)],env=env,capture_output=True,text=True).stderr
    return len(re.findall(r"\bclone3?\(",e))  # each call once: a resumed call reads "<... clone3 resumed>"
for n,it in cells:
    c={k:(clones(p,n,22)-clones(p,n,2))/20 for k,p in v.items()}
    print(f"n={n} threads created per call: "+" ".join(f"{k}={x:g}" for k,x in c.items()),flush=True)
    for k,x in c.items():  # a name F<W> or P<W> claims W-1 new threads in every call, S none
        if k[0] in "FP": assert x==int(k[1:])-1,(k,x)
        if k[0]=="S": assert x==0,(k,x)
    r={k:[] for k in v}; dig=set()
    for i in range(21):
        o=names[i%N:]+names[:i%N]
        for k in(o if i%2 else o[::-1]):
            f=sp.run(["taskset","-c",cpu,v[k],str(n),str(it)],env=env,capture_output=True,text=True,check=True).stdout.split(); r[k].append(int(f[3])/(it-1)/1000); dig.add(f[2])
    m={k:st.median(x) for k,x in r.items()}; aa=m[ref+"'"]/m[ref]-1
    print(f"n={n} calls={it-1} rounds=21 cpus={cpu} digests_equal={len(dig)==1} A/A={100*aa:+.1f}%")
    for k,x in r.items():
        q=st.quantiles(x,n=4); print(f"   {k:8} median {m[k]:9.4f} us  ratio {m[k]/m[ref]:.3f}  quartiles {q[0]:.4f}..{q[2]:.4f}",flush=True)
    for k,x in r.items(): print("   raw",k," ".join(f"{y:.4f}" for y in x),flush=True)
