"""check.py [-j N] [file...]: build each program with stock Lean and with lean-native (LEAN_NATIVE_E2=1), compare the
complete outputs, and compare the messages with the name of the file (walk_*: `run` is a walk, keep_*: `run` stays;
once: the walk checks and rewrites in one pass, because the function on the data has an inverse).
The copying walk is on here (LEAN_NATIVE_TREE_COPY=1) unless the variable is set. With LEAN_NATIVE_TREE_COPY=0, the default of the
compiler, a walk_* program whose data have no inverse keeps its function: then a walk is not required, but its code must match its message.
Environment: TC = directory of the Lean toolchain."""
import os,subprocess as sp,sys,pathlib,tempfile,concurrent.futures as cf
os.environ.setdefault("LEAN_NATIVE_TREE_COPY","1"); copy=os.environ["LEAN_NATIVE_TREE_COPY"]=="1"
here=pathlib.Path(__file__).resolve().parent; ln=here.parent.parent; tc=os.environ["TC"]
a=sys.argv[1:]; j=1
if a[:1]==["-j"]: j=int(a[1]); a=a[2:]
def one(f):
    env=dict(os.environ,LEAN_NATIVE_E2="1")
    with tempfile.TemporaryDirectory() as t:
        env["LEAN_PATH"]=t; (pathlib.Path(t)/"Main.lean").write_text(f.read_text())
        c=sp.run([tc+"/bin/lean","-c",t+"/a.c","Main.lean"],capture_output=True,text=True,env=env,cwd=t)
        if c.returncode: return False,"STOCK LEAN FAILED "+(c.stdout+c.stderr)[:900]
        l=sp.run([tc+"/bin/leanc","-O3","-o",t+"/a",t+"/a.c"],capture_output=True,text=True)
        if l.returncode: return False,"STOCK LINK FAILED "+l.stderr[-900:]
        b=sp.run([str(ln/".lake/build/bin/lean-native"),"build-exe",str(f),"--backend=hybrid","--lto=thin","--enable-dataflow","-o",t+"/b"],cwd=ln,env=env,capture_output=True,text=True)
        if b.returncode: return False,"BUILD FAILED "+b.stderr[-900:]
        x,y=[sp.run([t+p],capture_output=True,text=True,timeout=1800) for p in("/a","/b")]
        msgs=[m for m in b.stderr.split("\n") if m.startswith(("[E8]","[K1]"))]
        once=any(m.startswith("[K1] run: one tree walk ") for m in msgs); walk=(once or any(m.startswith("[K1] run: tree walk ") for m in msgs)) and not any("left out" in m for m in msgs)
        # `walk` needs the code of the walk in the finished program: a function that is never called is dropped by the linker.
        # Only local symbols (t) count: walk_names exports functions of its own with the same names
        nm=sp.run(["nm",t+"/b"],capture_output=True,text=True).stdout; alone=any(m.startswith("[K1] run: one tree walk ") and "else the original," in m for m in msgs); code=(" t tree_walk_" in nm)!=alone and (" t tree_try_" in nm)==once
        same=x.stdout==y.stdout and x.stdout!="" and x.returncode==y.returncode==0 and x.stderr==y.stderr=="" and "PANIC" not in b.stderr
        ok=same and ((walk and code if copy else code or not walk) if f.name.startswith("walk_") else not walk)
        return ok,f"walk={walk} once={once} code={code} outputs_equal={same} lines={x.stdout.count(chr(10))}"+"".join("\n        "+m[:260] for m in msgs)
files=[pathlib.Path(p).resolve() for p in a] or sorted((here/"programs").glob("*.lean")); bad=0
with cf.ThreadPoolExecutor(j) as ex:
    for f,(ok,m) in zip(files,ex.map(one,files)): bad+=not ok; print("ok  " if ok else "FAIL",f.stem,m,flush=True)
print("all ok" if not bad else f"{bad} failures",len(files),"programs"); sys.exit(bad!=0)
