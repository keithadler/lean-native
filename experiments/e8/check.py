"""check.py <dir>...: build every program with stock Lean and with the rules on, compare the complete outputs.
Files named orig/variant* must be rewritten, near*/refuse* must not. argv: directories or files.
LEAN_NATIVE_E8 selects the parts of the experiment."""
import os,subprocess as sp,sys,pathlib,tempfile
here=pathlib.Path(__file__).resolve().parent; ln=here.parent.parent; tc=os.environ["TC"]
env=dict(os.environ,LEAN_NATIVE_RULES="1",LEAN_NATIVE_MARCH=os.environ.get("MARCH","znver5")); bad=0
def text(r): return [l for l in r.stderr.split("\n") if "backtrace" not in l and "+0x" not in l]
for d in sys.argv[1:]:
    for f in sorted((here/d).glob("*.lean")) if (here/d).is_dir() else [here/d]:
        with tempfile.TemporaryDirectory() as t:
            env["LEAN_PATH"]=t
            (pathlib.Path(t)/"Main.lean").write_text(f.read_text())
            c=sp.run([tc+"/bin/lean","-c",t+"/a.c","Main.lean"],capture_output=True,text=True,env=env,cwd=t)
            if c.returncode: print("STOCK LEAN FAILED",f.name,c.returncode,(c.stdout+c.stderr)[-1500:],flush=True); bad+=1; continue
            link=sp.run([tc+"/bin/leanc","-O3","-o",t+"/a",t+"/a.c"],capture_output=True,text=True)
            if link.returncode and not f.name.startswith("nolink"): sys.exit(link.stderr)
            b=sp.run([str(ln/".lake/build/bin/lean-native"),"build-exe",str(f),"--backend=hybrid","--lto=thin","--enable-dataflow","-o",t+"/b"],cwd=ln,env=env,capture_output=True,text=True)
            msgs=[l for l in b.stderr.split("\n") if "rules:" in l]
            if f.name.startswith("nolink"):
                ok=all("undefined symbol" in r.stderr for r in (link,b)); bad+=not ok
                print(f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.name}: stock_links={not link.returncode} ours_links={not b.returncode}",flush=True)
                continue
            if b.returncode: print("BUILD FAILED",f.name,b.stderr[-1500:]); bad+=1; continue
            x,y=[sp.run([t+p],capture_output=True,text=True,timeout=900) for p in("/a","/b")]
            gone=any("build failed" in m or "original program kept" in m for m in msgs)
            hit=any(": replaced by" in m for m in msgs) and not gone; want=f.name.startswith(("orig","variant")) and "a" in os.environ.get("LEAN_NATIVE_E8","ab")
            inplace=[m.replace("[lean-native] rules: ","").split(":")[0].strip("` ") for m in msgs if "changed in place" in m and not gone]; b_on="b" in os.environ.get("LEAN_NATIVE_E8","ab")
            if f.name.startswith("inplace") and b_on and not inplace or f.name.startswith(("stay","refuse")) and inplace: bad+=1; print("FAIL in place:",f.name)
            same=x.stdout==y.stdout and text(x)==text(y)
            ok=same and (f.parent.name!="names" or f.name.startswith("refuse")==any("uses the C name" in m for m in msgs)) and x.returncode==y.returncode==0 and x.stdout and (hit==want or "stress" in str(f)); bad+=not ok
            print(f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.name}: rewritten={hit} in_place={",".join(inplace) or None} outputs_equal={same}{" kept_by_name_check" if any("uses the C name" in m for m in msgs) else ""} lines={x.stdout.count(chr(10))}",flush=True)
            for m in msgs: print("       ",m.replace("[lean-native] rules: ","")[:300])
print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
