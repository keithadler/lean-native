"""digest.py <dir of route.py with stock and native> <max n for stock> <file of extra "n sigma" lines>...
Inputs: those of inputs.py. Stock Lean tries every number up to n, so it can only be asked up to the given n (all inputs
below it are asked, on 7 processes). For ALL inputs the answer is also compared with sigma(n) mod 2^64 by factorisation
(sympy is not used: trial division by primes below 2^16, then Miller-Rabin and Pollard rho)."""
import subprocess as sp,sys,pathlib,hashlib,math,random,concurrent.futures as cf
d=pathlib.Path(sys.argv[1]); top=int(sys.argv[2]); here=pathlib.Path(__file__).resolve().parent
ns=list(map(int,sp.run([sys.executable,here/"inputs.py"],capture_output=True,text=True,check=True).stdout.split()))
def ask(b,l): return [int(x.split()[1]) for x in sp.run([d/b],input="".join(f"{n}\n" for n in l),capture_output=True,text=True,check=True).stdout.splitlines()]
def many(b,l,k=7):
    o=sorted(range(len(l)),key=lambda i:l[i]); parts=[o[j::k*8] for j in range(k*8)]; r=[0]*len(l)
    with cf.ThreadPoolExecutor(k) as e:
        for p,a in zip(parts,e.map(lambda p:ask(b,[l[i] for i in p]),parts)):
            assert len(p)==len(a)
            for i,x in zip(p,a): r[i]=x
    return r
sv=bytearray([1])*65536; sv[0]=sv[1]=0
for i in range(2,256):
    if sv[i]: sv[i*i::i]=bytes(len(sv[i*i::i]))
P=[i for i in range(65536) if sv[i]]
def prime(n):
    if n<2**32: return True  # no factor below 2^16
    t=n-1; k=0
    while t%2==0: t//=2; k+=1
    for a in(2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,t,n)
        if x in(1,n-1): continue
        for _ in range(k-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def split(n):
    if n==1: return []
    if prime(n): return [n]
    q=math.isqrt(n)
    if q*q==n: return split(q)*2
    while True:
        c=random.randrange(1,n); x=y=random.randrange(n); g=1
        while g==1: x=(x*x+c)%n; y=(y*y+c)%n; y=(y*y+c)%n; g=math.gcd(x-y,n)
        if g!=n: return split(g)+split(n//g)
def sigma(n):
    if n==0: return 0
    r=1
    for p in P:
        if p*p>n: break
        if n%p==0:
            t=1
            while n%p==0: n//=p; t=t*p+1
            r*=t
    if n>1:
        f=split(n) if n>=2**32 else [n]
        for p in set(f): r*=sum(p**i for i in range(f.count(p)+1))
    return r%2**64
dg=lambda n,a: hashlib.sha256("".join(f"{x} {y}\n" for x,y in zip(n,a)).encode()).hexdigest()
nat=many("native",ns); orc=[sigma(n) for n in ns]
print(f"native against factorisation: {len(ns)} inputs, {sum(a!=b for a,b in zip(nat,orc))} differ, sha256 {dg(ns,nat)[:16]} / {dg(ns,orc)[:16]}",flush=True)
bad=nat!=orc
for f in sys.argv[3:]:
    l=[tuple(map(int,x.split())) for x in open(f)]; a=many("native",[x for x,_ in l]); k=sum(x!=y for x,(_,y) in zip(a,l)); bad|=k>0
    print(f"native against {pathlib.Path(f).name}: {len(l)} inputs, {k} differ",flush=True)
low=[(n,x) for n,x in zip(ns,nat) if n<=top]; l=[n for n,_ in low]; st=many("stock",l); k=sum(x!=y for x,(_,y) in zip(st,low)); bad|=k>0
print(f"native against stock Lean: {len(l)} inputs up to {top}, {k} differ, sha256 {dg(l,[x for _,x in low])[:16]} / {dg(l,st)[:16]}; not asked of stock: {len(ns)-len(l)}")
sys.exit(bad)
