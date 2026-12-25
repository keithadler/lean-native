# edge.py <out file>: values whose odd part is around the class limits of the root search, with sigma from coreutils factor
import subprocess as sp,sys
o=[2**e+i for e in(16,32,48) for i in range(-3000,3001)]
o+=[(2**e+i)<<k for e in(16,32) for i in range(-41,42,2) for k in range(1,31)]
o+=[(2**e+i)**2+d for e in(8,16) for i in range(-60,61) for d in(-2,-1,0,1,2)]
o=sorted({n for n in o if 0<n<2**64})
f=sp.run(["factor"],input="\n".join(map(str,o)),capture_output=True,text=True,check=True).stdout.splitlines()
with open(sys.argv[1],"w") as w:
    for n,l in zip(o,f):
        a,b=l.split(":"); assert int(a)==n; q=list(map(int,b.split())); s=1
        for p in set(q): s*=sum(p**i for i in range(q.count(p)+1))
        print(n,s%2**64,file=w)
