"""check.py <dir>...: build every program with stock Lean and with the rules on, compare the complete outputs.
Files named orig/variant* must be rewritten, near*/refuse* must not be. In packed/ all programs must be rewritten; variant*
must also store the array as bytes, boxed* must not. With LEAN_NATIVE_E2=1 a proved kernel counts as a rewrite too, except in names/refuse* and
stock/refuse_clash*, which are about the names of the rules. nolink* must not link, neither with stock Lean nor with the rules."""
import os,subprocess as sp,sys,pathlib,tempfile
here=pathlib.Path(__file__).resolve().parent; ln=here.parent.parent; tc=os.environ["TC"]
env=dict(os.environ,LEAN_NATIVE_RULES="1",LEAN_NATIVE_MARCH=os.environ.get("MARCH","znver5")); bad=0
def text(r): return [l for l in r.stderr.split("\n") if "backtrace" not in l and "+0x" not in l]
for d in sys.argv[1:]:
    for f in sorted((here/d).glob("*.lean")) if (here/d).is_dir() else [here/d]:
        with tempfile.TemporaryDirectory() as t:
            env["LEAN_PATH"]=t; objs=[]
            # modules of the program: compiled by stock Lean for both builds
            for m in [f.parent/"modules"/(l.split()[1]+".lean") for l in f.read_text().split("\n") if l.startswith("import E7")]:
                sp.run([tc+"/bin/lean","-o",f"{t}/{m.stem}.olean","-c",f"{t}/{m.stem}.c",m.name],cwd=m.parent,check=True)
                sp.run([tc+"/bin/leanc","-c","-O3","-o",f"{t}/{m.stem}.o",f"{t}/{m.stem}.c"],check=True); objs.append(f"{t}/{m.stem}.o")
            (pathlib.Path(t)/"Main.lean").write_text(f.read_text())
            sp.run([tc+"/bin/lean","-c",t+"/a.c","Main.lean"],check=True,stdout=sp.DEVNULL,env=env,cwd=t)
            link=sp.run([tc+"/bin/leanc","-O3","-o",t+"/a",t+"/a.c",*objs],capture_output=True,text=True)
            if link.returncode and not f.name.startswith("nolink"): sys.exit(link.stderr)
            b=sp.run([str(ln/".lake/build/bin/lean-native"),"build-exe",str(f),"--backend=hybrid","--lto=thin","--enable-dataflow","-o",t+"/b"],cwd=ln,env=env,capture_output=True,text=True)
            msgs=[l for l in b.stderr.split("\n") if "rules:" in l]
            if objs and "undefined symbol: initialize_E7" in b.stderr:
                # lean-native links single files only, so here there is just the decision to look at
                ok=not any(": equal to" in m for m in msgs) and any(": not rewritten" in m for m in msgs); bad+=not ok
                print(f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.name}: refused={ok} (cannot be linked by lean-native)")
                for m in msgs[:len(msgs)//2]: print("       ",m.replace("[lean-native] rules: ","")[:300])
                continue
            if f.name.startswith("nolink"):
                # the program calls a C function that does not exist: ours must not supply one of its own
                ok=all("undefined symbol" in r.stderr for r in (link,b)); bad+=not ok
                print(f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.name}: stock_links={not link.returncode} ours_links={not b.returncode}")
                for m in msgs: print("       ",m.replace("[lean-native] rules: ","")[:300])
                continue
            if b.returncode: print("BUILD FAILED",f.name,b.stderr[-1500:]); bad+=1; continue
            x,y=[sp.run([t+p],capture_output=True,text=True,timeout=900) for p in("/a","/b")]
            kernel=[l for l in b.stderr.split("\n") if l.startswith("[route]") and ": K" in l]; msgs+=kernel
            hit=(any(": replaced by" in m for m in msgs) or bool(kernel) and not (f.parent.name=="names" and f.name.startswith("refuse") or f.name.startswith("refuse_clash"))) and not any("build failed" in m for m in msgs); want=f.name.startswith(("orig","variant","boxed"))
            if f.parent.name=="packed" and any("four bytes" in m for m in msgs)!=f.name.startswith("variant"): hit=not want
            same=x.stdout==y.stdout and text(x)==text(y)
            ok=same and x.returncode==y.returncode==0 and x.stdout and hit==want; bad+=not ok
            print(f"{'ok  ' if ok else 'FAIL'} {f.parent.name}/{f.name}: rewritten={hit} outputs_equal={same} lines={x.stdout.count(chr(10))}")
            for m in msgs: print("       ",m.replace("[lean-native] rules: ","")[:300])
print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
