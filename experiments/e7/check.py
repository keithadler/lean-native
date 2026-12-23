"""check.py <dir>...: build every program with stock Lean and with the rules on, compare the complete outputs.
Files named orig/variant* must be rewritten, near*/refuse* must not be."""
import os,subprocess as sp,sys,pathlib,tempfile
here=pathlib.Path(__file__).resolve().parent; ln=here.parent.parent; tc=os.environ["TC"]
env=dict(os.environ,LEAN_NATIVE_RULES="1",LEAN_NATIVE_MARCH=os.environ.get("MARCH","znver5")); bad=0
for d in sys.argv[1:]:
    for f in sorted((here/d).glob("*.lean")) if (here/d).is_dir() else [here/d]:
        with tempfile.TemporaryDirectory() as t:
            sp.run([tc+"/bin/lean","-c",t+"/a.c",str(f)],check=True,stdout=sp.DEVNULL)
            sp.run([tc+"/bin/leanc","-O3","-o",t+"/a",t+"/a.c"],check=True)
            b=sp.run([str(ln/".lake/build/bin/lean-native"),"build-exe",str(f),"--backend=hybrid","--lto=thin","--enable-dataflow","-o",t+"/b"],cwd=ln,env=env,capture_output=True,text=True)
            msgs=[l for l in b.stderr.split("\n") if "rules:" in l]
            if b.returncode: print("BUILD FAILED",f.name,b.stderr[-1500:]); bad+=1; continue
            x,y=[sp.run([t+p],capture_output=True,text=True,timeout=900) for p in("/a","/b")]
            hit=any("replaced by" in m for m in msgs) and not any("build failed" in m for m in msgs); want=f.name.startswith(("orig","variant"))
            ok=x.stdout==y.stdout and x.returncode==y.returncode==0 and x.stdout and hit==want; bad+=not ok
            print(f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.name}: rewritten={hit} outputs_equal={x.stdout==y.stdout} lines={x.stdout.count(chr(10))}")
            for m in msgs: print("       ",m.replace("[lean-native] rules: ","")[:300])
print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
