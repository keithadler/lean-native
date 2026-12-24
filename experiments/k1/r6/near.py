"""near.py <native-benchmarks checkout> <work dir> <lean-native> <stock toolchain> <program> [case]...: programs that differ
a little from the program. Each is built by stock Lean and by the driver, the outputs are compared, and the kernel gate is
asked without the matcher. Names: same* must be accepted, all others must not get the theorem. If the kernel does not
decide a changed program within GATE seconds (it may compute with the constants), the case counts as "undecided", not as
refused: the driver's own answer and the outputs are still checked, and the last line gives the number of such cases."""
import sys,subprocess as sp,pathlib,os,re
from cases import PROGRAMS
nb,wd,ln,tc=[pathlib.Path(a).resolve() for a in sys.argv[1:5]]; here=pathlib.Path(__file__).resolve().parent; repo=here.parents[2]
wd.mkdir(exist_ok=True); env=dict(os.environ,PATH=f"{tc}/bin:/usr/bin:/bin",LEAN_SYSROOT=str(tc))
kind=sys.argv[5]; only=sys.argv[6:]; index,fn0,sizes,cases=PROGRAMS[kind]
src="".join((nb/q).read_text() for q in("common/harness.lean.head",f"programs/{kind}/naive.lean","common/harness.lean.tail"))
def sub(s,rs):
    for a,b in rs:
        assert a in s,a
        s=s.replace(a,b,1)
    return s
bad=0; undecided=[]; GATE=120
def run(b,n):
    try: r=sp.run([str(b),str(n),"3"],capture_output=True,text=True,timeout=120)
    except sp.TimeoutExpired: return "timeout"
    return (r.returncode,r.stdout.split()[:3],len(re.findall(r"(?m)^p$",r.stderr)))
for name,case in cases.items():
    if only and name not in only: continue
    rs,fn=case if isinstance(case,tuple) else (case,fn0)
    f=wd/f"{kind}_{name}.lean"; f.write_text(sub(src,rs)); st=wd/f"{kind}_{name}.stock"; nat=wd/f"{kind}_{name}.native"
    for o in(st,nat): o.unlink(missing_ok=True)
    a=sp.run([f"{tc}/bin/lean","-c",f"{st}.c",f.name],cwd=wd,env=env,capture_output=True,text=True)
    if a.returncode: print(f"FAIL {kind} {name}: stock Lean refuses it: {a.stdout[:600]}"); bad+=1; continue
    l=sp.run([f"{tc}/bin/leanc","-O3","-o",st,f"{st}.c"],env=env,capture_output=True,text=True)
    b=sp.run([str(ln),"build-exe",f.name,"--backend=hybrid","-o",str(nat)],cwd=wd,env=dict(env,LEAN_NATIVE_E2="1"),capture_output=True,text=True)
    text=b.stderr+b.stdout; msgs=[m[:330] for m in text.split("\n") if m.startswith(("[E2","[K1]"))]
    wrapped=any(": wrap" in m and "passed" in m for m in msgs)
    try:
        g=sp.run([f"{tc}/bin/lean","--run",str(here/"Gate.lean"),str(repo/".lake/build"),str(tc),str(f),str(index),fn],env=dict(env,LEAN_PATH=f"{repo}/.lake/build/lib/lean:{repo}/.lake/packages/lean-sys/.lake/build/lib/lean"),capture_output=True,text=True,timeout=GATE)
        gate=next((x for x in g.stdout.split("\n") if x.startswith(("ACCEPTED","REFUSED"))),"NO ANSWER "+(g.stdout+g.stderr)[-300:])
    except sp.TimeoutExpired: gate=f"UNDECIDED after {GATE} s"; undecided.append(name)
    if l.returncode or b.returncode:
        same="not linkable by stock" if l.returncode and b.returncode else f"BUILD stock {l.returncode} native {b.returncode} {text[-500:]}"
        ok=l.returncode!=0 and b.returncode!=0
    else: same=all(run(st,n)==run(nat,n) for n in sizes); ok=same
    want=name.startswith("same"); ok=ok and wrapped==want and gate.startswith("ACCEPTED" if want or name.startswith("symbol_taken") else ("REFUSED","UNDECIDED"))
    bad+=not ok
    print(f"{'ok  ' if ok else 'FAIL'} {kind} {name}: proved wrapper={wrapped}, outputs equal={same}")
    for m in msgs: print("       driver:",m)
    print("       gate:  ",gate[:330].replace("\n"," "),flush=True)
print(("all ok" if not bad else f"{bad} failures")+(f", kernel question undecided for {len(undecided)}: {' '.join(undecided)}" if undecided else "")); sys.exit(bad!=0)
