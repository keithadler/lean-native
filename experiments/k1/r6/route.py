"""route.py <binary> <size>...: which kernel runs? A copy of the binary gets a trap at the start of one function; exit code -5 means that it was called."""
import sys,subprocess as sp,os,tempfile
b=sys.argv[1]; raw=open(b,"rb").read()
sym={l.split()[2]:int(l.split()[0],16) for l in sp.run(["nm",b],capture_output=True,text=True,check=True).stdout.split("\n") if len(l.split())==3}
load=[l.split() for l in sp.run(["readelf","-lW",b],capture_output=True,text=True,check=True).stdout.split("\n") if l.strip().startswith("LOAD")]
def off(a):
    for l in load:
        o,v,s=int(l[1],16),int(l[2],16),int(l[4],16)
        if v<=a<v+s: return a-v+o
names=[s for s in sym if s in("k1_stream_own","e2_stream") or s.startswith(("e2_fallback","k1_inner"))]
print("functions:",*names)
for n in sys.argv[2:]:
    r=[]
    for s in names:
        q=bytearray(raw); q[off(sym[s])]=0xcc
        with tempfile.NamedTemporaryFile(delete=False) as f: f.write(q)
        os.chmod(f.name,0o755); c=sp.run([f.name,n,"3"],capture_output=True).returncode; os.unlink(f.name)
        if c==-5: r.append(s)
    print(f"n={n}: called:",*r)
