"""inputs.py: the 318463 inputs of ../e9/divisor/cmp.c, in its order, one per line."""
M=2**64-1; s=88172645463325252; o=list(range(300000))
for b in range(20,48):
    for _ in range(300):
        s^=(s<<13)&M; s^=s>>7; s^=(s<<17)&M; o+=[(s>>(64-b))|1,s>>(64-b)]
for b in range(1,64):
    for i in range(-2,3):
        if b<50 or i==0: o.append(((1<<b)+i)&M)
o+=[r*r for r in range(65000,66100)]
for r in range(1000001,1000301,2): o+=[r*r,r*(r+2)]
o+=[M,M-58,4294967291**2,4294967295**2]
print("\n".join(map(str,o)))
