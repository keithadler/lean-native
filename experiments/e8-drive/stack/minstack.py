"""minstack.py N [prog...]: smallest LEAN_STACK_SIZE_KB (the thread of `main`; `ulimit -s` has no effect on it) with which each program ends normally, stock against ours, by bisection;
bytes per level = (smallest(N) - smallest(8)) / N."""
import subprocess as sp,sys,os
here=os.path.dirname(os.path.abspath(__file__)); N=int(sys.argv[1]); progs=sys.argv[2:] or ["stay","swap"]
def go(exe,args,kb):
    p=sp.run([exe]+args,capture_output=True,text=True,env={**os.environ,"LEAN_STACK_SIZE_KB":str(kb)})
    return p.stdout if p.returncode==0 else None
def least(exe,args):
    lo,hi=64,1<<20
    ref=go(exe,args,hi); assert ref,(exe,args)
    while hi-lo>max(4,hi//400):
        m=(lo+hi)//2
        if go(exe,args,m)==ref: hi=m
        else: lo=m
    return hi,ref
bad=0
for p in progs:
    for side in("left","right","zigzag"):
        for mode in("own","keep","half"):
            r={}
            for w in("stock","ours"):
                a,x=least(f"{here}/{p}.{w}",[side,str(N),mode]); b,_=least(f"{here}/{p}.{w}",[side,"8",mode]); r[w]=(a,b,x)
            assert r["stock"][2]==r["ours"][2]
            levels=2*N if mode=="half" else N
            s,o=[1024*(r[w][0]-r[w][1])/levels for w in("stock","ours")]; ok=r["ours"][0]<=r["stock"][0]*1.01+8; bad+=not ok
            print(f"{p:5}{side:7}{mode:5} levels {levels:8} stock {r['stock'][0]:7} KB ({s:5.1f} B/level)  ours {r['ours'][0]:7} KB ({o:5.1f} B/level) {'' if ok else 'MORE'}",flush=True)
print("ours needs more in",bad,"cases")
