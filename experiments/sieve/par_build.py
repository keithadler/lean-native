"""par_build.py <lean-native repo> <divisor_sum.lean> <out dir> <tag> <W>...: W=0 is the sequential build. Checks route and receipt."""
import subprocess as sp,sys,pathlib,os,json
ln,src,out,tag=[pathlib.Path(x).resolve() for x in sys.argv[1:4]]+[sys.argv[4]]; out.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_NATIVE_E2="1",LEAN_NATIVE_RULES="1",LEAN_NATIVE_MARCH="native")
for W in map(int,sys.argv[5:]):
    n=out/f"{tag}{W}"; c=[ln/".lake/build/bin/lean-native","build-exe",src,"--backend=hybrid","--enable-dataflow","--lto=off",f"--backend-receipt={n}.json","-o",n]
    if W: c.insert(-2,f"--dataflow-workers={W}")
    p=sp.run(list(map(str,c)),cwd=ln,env=env,capture_output=True,text=True)
    pathlib.Path(f"{n}.log").write_text(p.stderr+p.stdout)
    if p.returncode or not n.exists(): sys.exit(f"{n}: build failed\n{(p.stderr+p.stdout)[-3000:]}")
    r=pathlib.Path(f"{n}.json").read_text(); par='"kernel":"k1s_divisor_sum"' in r
    k=[x for x in p.stderr.splitlines() if x.startswith("[K1] theorem") or "[route]" in x or "sequentially" in x]
    print(f"{n.name}: threaded stage in receipt={par}"); print("   ","\n    ".join(k))
    i=r.find('"kernel":"k1s'); print("   ",r[i-60:i+260] if i>0 else "")
    assert par==(W>0)
