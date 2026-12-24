"""measure.py OUT.json N ITERS ROUNDS name=exe ...  Alternating rounds on one pinned core; the first program runs twice per round (A/A).
Reports timed region (ns per call, warm-up excluded by the program) and whole process (user+sys, wall)."""
import sys,subprocess,os,json,statistics as st,time
out,n,it,rounds=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); progs=[a.split("=",1) for a in sys.argv[5:]]
env={**os.environ,"THREADS":"1","LEAN_NUM_THREADS":"1","GLIBC_TUNABLES":"glibc.malloc.mmap_threshold=1073741824:glibc.malloc.trim_threshold=2147483647:glibc.malloc.hugetlb=1"}
order=[("A/A",progs[0][1])]+[tuple(p) for p in progs]; T={k:[] for k,_ in order}; P={k:[] for k,_ in order}; ref=None
for r in range(rounds):
    k=r%len(order); seq=order[k:]+order[:k]
    if r%2: seq=seq[::-1]
    for name,exe in seq:
        t0=time.monotonic(); p=subprocess.Popen([exe,n,str(it)],stdout=subprocess.PIPE,env=env,preexec_fn=lambda:os.sched_setaffinity(0,[2])); o=p.stdout.read().split(); _,s,ru=os.wait4(p.pid,0); w=time.monotonic()-t0
        if s: raise SystemExit(f"{name}: status {s}")
        ref=ref or o[:3]
        if o[:3]!=ref: raise SystemExit(f"WRONG ANSWER {name} {o} {ref}")
        T[name].append(int(o[3])/(it-1)); P[name].append(w)
b=st.median(T[progs[0][0]]); pb=st.median(P[progs[0][0]])
print(f"n={n} iterations={it} rounds={rounds} digest={ref[2].decode()} A/A timed {100*abs(st.median(T['A/A'])/b-1):.2f}% process {100*abs(st.median(P['A/A'])/pb-1):.2f}%")
for k,_ in order: m=st.median(T[k]); print(f"  {k:14} {m/1e3:11.2f} us  x{m/b:6.2f}  spread {min(T[k])/1e3:.2f}..{max(T[k])/1e3:.2f}   process {st.median(P[k])*1e3:8.1f} ms x{st.median(P[k])/pb:.2f}")
json.dump({"n":n,"iterations":it,"argv":sys.argv,"timed_ns":T,"process_s":P,"digest":ref[2].decode()},open(out,"w"))
