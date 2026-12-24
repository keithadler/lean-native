"""check.py [file...]: builds the programs of both/ with stock Lean and with both routes on. The outputs must be equal and
every function must take the route its first line names (gen.py). An empty line of routes: only the outputs count.
sum/ (gen_sum.py): the first line says whether the array must be read by `sum_pack`."""
import os,re,subprocess as sp,sys,pathlib,tempfile
here=pathlib.Path(__file__).resolve().parent; ln=here.parents[1]; tc=os.environ["TC"]; bad=0
env=dict(os.environ,LEAN_NATIVE_E2="1",LEAN_NATIVE_RULES="1",LEAN_NATIVE_MARCH=os.environ.get("MARCH","znver5"))
for f in [pathlib.Path(a).resolve() for a in sys.argv[1:]] or sorted([*(here/"both").glob("*.lean"),*(here/"filter").glob("*.lean"),*(here/"sum").glob("*.lean")]):
    with tempfile.TemporaryDirectory() as t:
        (pathlib.Path(t)/"Main.lean").write_text(f.read_text())
        sp.run([tc+"/bin/lean","-c","a.c","Main.lean"],check=True,cwd=t,stdout=sp.DEVNULL)
        l=sp.run([tc+"/bin/leanc","-O3","-o",t+"/a",t+"/a.c"],capture_output=True,text=True)
        b=sp.run([str(ln/".lake/build/bin/lean-native"),"build-exe",str(f),"--backend=hybrid","--lto=thin","--enable-dataflow","-o",t+"/b"],cwd=ln,env=env,capture_output=True,text=True)
        got=dict(re.findall(r"^\[route\] (\S+): ([KR]),",b.stderr,re.M)); want=re.findall(r"(\S+)=(\S)",f.read_text().split("\n")[0])
        got={} if "rules: build failed" in b.stderr and not f.name.startswith("no") else got
        route=all(got.get(n,"-")==r for n,r in want)
        if f.parent.name=="sum":
            got["sum_pack"]="+" if "read by LeanNative.Rules.Packed.sum_pack" in b.stderr else "-"; want=re.findall(r"(sum_pack)([+-])",f.read_text().split("\n")[0]); route=route and got["sum_pack"]==want[0][1]
        if f.name.startswith("nolink"):
            ok=all("undefined symbol" in r.stderr for r in(l,b)); res=f"stock_links={not l.returncode} ours_links={not b.returncode}"
        elif f.name.startswith("nobuild"): ok=bool(l.returncode and b.returncode); res=f"stock_builds={not l.returncode} ours_builds={not b.returncode}"
        elif l.returncode or b.returncode: ok=False; res=f"BUILD stock {l.returncode} ours {b.returncode} {(l.stderr+b.stderr)[-800:]}"
        else:
            x,y=[sp.run([t+p],capture_output=True,text=True,timeout=300) for p in("/a","/b")]
            same=(x.returncode,x.stdout,x.stderr)==(y.returncode,y.stdout,y.stderr); ok=same and x.returncode==0 and len(x.stdout)>0
            res=f"outputs_equal={same} exit={x.returncode}/{y.returncode} lines={x.stdout.count(chr(10))}"
        ok=ok and route; bad+=not ok; print(f"{'ok  ' if ok else 'FAIL'} {f.name}: routes {got} {'' if route else 'WANTED '+str(want)} {res}",flush=True)
        for m in b.stderr.split("\n"):
            if any(w in m for w in("kept","refus","failed","C name")): print("       ",m[:260])
print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
