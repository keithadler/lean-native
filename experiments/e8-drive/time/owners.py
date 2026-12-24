"""owners.py OUT.json ROUNDS OURS STOCK: alternating rounds on core 2; ours runs twice per round (A/A). Equal answers required."""
import sys,subprocess as sp,os,json,statistics as st
out,R,ours,stock=sys.argv[1],int(sys.argv[2]),sys.argv[3],sys.argv[4]; res={}
for mode in("one","kept","half","threads"):
    for d,k in((10,4000),(18,12)):
        T={"A/A":[],"ours":[],"stock":[]}; ref=None; order=[("A/A",ours),("ours",ours),("stock",stock)]
        for r in range(R):
            seq=order[r%3:]+order[:r%3]
            for n,x in(seq[::-1] if r%2 else seq):
                o=sp.run([x,mode,str(d),str(k)],capture_output=True,text=True,check=True,preexec_fn=lambda:os.sched_setaffinity(0,[2])).stdout.splitlines()[-1].split()
                ref=ref or o[:3]; assert o[:3]==ref,(mode,d,n,o,ref); T[n].append(int(o[3])/k/1e3)
        a,b,c=[st.median(T[n]) for n in("A/A","ours","stock")]; res[f"{mode} {d}"]=T
        print(f"{mode:8} depth {d:2} ours {b:10.2f} us  stock {c:10.2f} us  stock/ours {c/b:5.2f}  A/A {100*abs(a/b-1):.1f}%  spread ours {min(T['ours']):.2f}..{max(T['ours']):.2f} stock {min(T['stock']):.2f}..{max(T['stock']):.2f}",flush=True)
json.dump(res,open(out,"w"))
