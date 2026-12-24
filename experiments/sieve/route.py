"""route.py <lean-native> [work dir]: builds words.lean with stock Lean and with the driver. Fails unless
  1. the build proves `ComputesSieved divisorSum` (the theorem for the kernel with the sieve) with the three standard axioms,
  2. the route of divisorSum is K and the finished module passed the check `Desc.placed`,
  3. the code of k1_divisor_sum multiplies 32-bit lanes (`vpmulld`), which the kernel without the sieve does not,
  4. the outputs are equal.
This is the disable test: with the entry of `sieveK` removed from `Wrapped.table` it must fail in 1 to 3 and not in 4."""
import subprocess as sp,sys,pathlib,tempfile,os,re
ln=pathlib.Path(sys.argv[1]).resolve(); here=pathlib.Path(__file__).resolve().parent; tc=os.environ["TC"]
wd=pathlib.Path(sys.argv[2] if len(sys.argv)>2 else tempfile.mkdtemp()).resolve(); wd.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_NATIVE_E2="1",LEAN_NATIVE_RULES="1"); env.setdefault("LEAN_NATIVE_MARCH","znver5")
sp.run([tc+"/bin/lean","-c",wd/"a.c","words.lean"],check=True,cwd=here,stdout=sp.DEVNULL)
sp.run([tc+"/bin/leanc","-O3","-o",wd/"stock",wd/"a.c"],check=True)
b=sp.run([ln,"build-exe",here/"words.lean","--backend=hybrid","-o",wd/"native"],cwd=ln.parents[3],env=env,capture_output=True,text=True)
(wd/"build.log").write_text(b.stderr+b.stdout); assert b.returncode==0,(b.stderr+b.stdout)[-1500:]
code=sp.run(["objdump","-d",wd/"native","--no-show-raw-insn"],capture_output=True,text=True,check=True).stdout
fn=re.search(r"<k1_divisor_sum>:\n(.*?)\n\n",code,re.S); lanes=len(re.findall(r"\bvpmulld\b",fn[1])) if fn else 0
ax=re.search(r"^\[K1\] theorem divisorSum\._native : LeanNative\.Loop\.ComputesSieved divisorSum .*accepted by the kernel, axioms \[(.*?)\]",b.stderr,re.M)
route=re.search(r"^\[route\] divisorSum: (.*)$",b.stderr,re.M)
words="".join(f"{n}\n" for n in [*range(3000),46337**2,2**20,999983,720720,10**6])
x,y=[sp.run([wd/p],input=words,capture_output=True,text=True,timeout=300) for p in("stock","native")]
r={"theorem":bool(ax) and set(ax[1].split(", "))=={"propext","Classical.choice","Quot.sound"},
   "route":bool(route) and route[1].startswith("K") and "passed Desc.fresh, ssaCheck, Desc.placed" in b.stderr,
   "lanes":lanes>0,"outputs":(x.returncode,x.stdout,x.stderr)==(y.returncode,y.stdout,y.stderr) and x.returncode==0 and x.stdout.count("\n")==3005}
print(f"route: {route[1] if route else None}; vpmulld in k1_divisor_sum: {lanes if fn else 'no such function'}")
for k,v in r.items(): print("ok  " if v else "FAIL",k)
sys.exit(not all(r.values()))
