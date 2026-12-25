import subprocess as sp,sys
l=[tuple(map(int,x.split())) for x in open(sys.argv[1])]
for b in sys.argv[2:]:
    o=sp.run([b],input="".join(f"{n}\n" for n,_ in l),capture_output=True,text=True,check=True).stdout.splitlines()
    assert len(o)==len(l)
    print(b.split("/")[-1],len(l),"inputs,",sum(int(x.split()[1])!=s for x,(_,s) in zip(o,l)),"differ")
