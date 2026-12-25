import random,subprocess as sp
random.seed(5); T=2**64
o=[2**48+i for i in range(-200,200)]+[(2**48+i)<<k for i in range(-9,10,2) for k in(1,3,7,15)]
o+=[(2**24+j)**2 for j in range(-20,21)]+[T-1-i for i in range(100)]+[(2**32-1-2*j)**2 for j in range(10)]
o+=[random.getrandbits(b)|1<<(b-1) for b in range(41,65) for _ in range(40)]
o+=[(2*j+1)**2 for j in range(511,4200,64)]+[(2*r+1)**2+d for r in (511,512,513,1023,1024,1025,16383,16384,16385) for d in(-2,0,2)]
for _ in range(600):  # many divisors
    n=1
    while True:
        p=random.choice([2,3,3,5,7,11,13,101,65537,999983])
        if n*p>=2**random.randint(40,64): break
        n*=p
    o.append(n)
o=[n for n in o if 0<n<T]
f=sp.run(["factor"],input="\n".join(map(str,o)),capture_output=True,text=True,check=True).stdout.splitlines()
for n,l in zip(o,f):
    a,b=l.split(":"); assert int(a)==n; q=list(map(int,b.split())); s=1
    for p in set(q): s*=sum(p**i for i in range(q.count(p)+1))
    print(n,s%T)
