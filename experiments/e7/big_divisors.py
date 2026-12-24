"""big_divisors.py <binary>: sigma(n) mod 2^64 for inputs where stock Lean would run for years, against the product formula."""
import subprocess as sp,sys,random
random.seed(7)
def pr(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def prevp(n):
    while not pr(n): n-=1
    return n
def case():
    while True:
        f={};n=1;B=2**random.choice([20,33,40,50,58,63,64])
        while True:
            p=prevp(random.randrange(3,2**random.randrange(2,33))) if random.random()<.8 else 2
            if n*p>=B: break
            n*=p; f[p]=f.get(p,0)+1
        return n,f
C=[(2**64-1,{3:1,5:1,17:1,257:1,641:1,65537:1,6700417:1}),(2**63,{2:63}),(0xffffffff*0+4294967291**2,{4294967291:2}),(3*2**62,{3:1,2:62}),(3**40,{3:40}),(prevp(2**64-1),{prevp(2**64-1):1}),(4294967291*4294967279,{4294967291:1,4294967279:1}),(2*prevp(2**32),{2:1,prevp(2**32):1}),(3*prevp(2**32),{3:1,prevp(2**32):1})]+[case() for _ in range(300)]
bad=0
for n,f in C:
    s=1
    for p,k in f.items(): s*=(p**(k+1)-1)//(p-1)
    # digest of the harness with one iteration: ((h0 ^ v) * prime) mod 2^64
    want=((0xcbf29ce484222325^(s%2**64))*0x100000001b3)%2**64
    got=int(sp.run([sys.argv[1],str(n),"1"],capture_output=True,text=True,check=True).stdout.split()[2])
    if got!=want: bad+=1; print("WRONG",n,f)
print(len(C),"inputs,",bad,"wrong")
