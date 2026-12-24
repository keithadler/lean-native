"""near.py <native-benchmarks checkout> <work dir> <lean-native> <stock toolchain> [case...]: programs that differ a little
from matmul. Each is built by stock Lean and by the driver; digests and the error stream are compared, and the kernel gate
(experiments/k1/r5/Gate.lean) is asked without the matcher. The first letter of the expectation: W = the kernel must be
installed, o = the original function must stay. The second: A = the gate accepts, r = it refuses."""
import sys,subprocess as sp,pathlib,os
nb,wd,ln,tc=[pathlib.Path(a).resolve() for a in sys.argv[1:5]]; only=sys.argv[5:]
repo=pathlib.Path(__file__).resolve().parents[3]; gate=repo/"experiments/k1/r5/Gate.lean"
wd.mkdir(exist_ok=True); env=dict(os.environ,PATH=f"{tc}/bin:/usr/bin:/bin",LEAN_SYSROOT=str(tc))
src="".join((nb/q).read_text() for q in("common/harness.lean.head","programs/matmul/naive.lean","common/harness.lean.tail"))
D="def matmul (n"; R="def run"; A="a[i * n + k]!"; B="b[k * n + j]!"
other="def other (_ : Nat) (a _ : Array UInt32) : Array UInt32 := a\n"
text=src[src.index("/-- Product of two"):src.index(R)]
cases={
 "same_original":("WA",[]), "same_names":("WA",[(D,"def product (n"),(":= matmul x.n",":= product x.n")]),
 "same_two_functions":("WA",[(R,text.replace("matmul","again")+R),("matmul x.n x.a x.b","matmul x.n x.a (again x.n x.a x.b)")]),
 "short_second":("WA",[("matmul x.n x.a x.b","matmul x.n x.a x.b.pop")]), "short_first":("WA",[("matmul x.n x.a x.b","matmul x.n x.a.pop x.b")]),
 "long_second":("WA",[("matmul x.n x.a x.b","matmul x.n x.a (x.b.push 7)")]), "smaller_n":("WA",[("matmul x.n x.a x.b","matmul (x.n - 1) x.a x.b")]),
 "constant_start":("or",[(") 0)) out)",") 1)) out)")]), "operator_minus":("or",[("acc + a[","acc - a[")]),
 "operator_xor":("or",[(A+" * "+B,A+" ^^^ "+B)]), "factors_swapped":("or",[(A+" * "+B,B+" * "+A)]),
 "arrays_swapped":("or",[(A+" * "+B,"b[i * n + k]! * a[k * n + j]!")]), "transposed":("or",[(B,"b[j * n + k]!")]),
 "bound_inner":("or",[("out.push (n.fold (fun k","out.push ((n - 1).fold (fun k")]), "bound_outer":("or",[("  n.fold (fun i _ out","  (n - 1).fold (fun i _ out")]),
 "same_function_other_capacity":("or",[("(Array.emptyWithCapacity (n * n))","(Array.emptyWithCapacity 7)")]),
 "same_function_no_panic":("or",[(A,"a[i * n + k]?.getD 0"),(B,"b[k * n + j]?.getD 0")]),
 "same_function_more_reads":("or",[("acc + "+A,"(acc, a[n * n + 5]!).1 + "+A)]),
 "instance_mul":("or",[("/-- Product of two","instance : HMul UInt32 UInt32 UInt32 := ⟨fun x y => UInt32.mul x (UInt32.add y 1)⟩\n/-- Product of two")]),
 "implemented_by":("or",[("/-- Product of two",other+"@[implemented_by other]\n/-- Product of two")]),
 "csimp":("or",[(R,other+"axiom eq : @matmul = @other\nattribute [csimp] eq\n"+R)]),
 "trace":("or",[("acc + "+A,"acc + dbgTrace \"p\" fun _ => "+A)]),
 "library_name":("WA",[(D,"def LeanNative.Loop.E3.matmul := 5\ndef matmul (n")]),
 "theorem_name":("or",[(R,"def matmul._native := 0\n"+R)]),
 "exported":("oA",[("/-- Product of two","@[export my_matmul]\n/-- Product of two")]),
 "symbol_taken":("oA",[(R,"@[export lean_native_matmul, noinline] def mine (x : UInt32) : UInt32 := x + 1\n"+R),(":= digWords r",":= (mine r.size.toUInt32).toUInt64 + digWords r")]),
 "inner_symbol_taken":("WA",[(R,"@[export l_matmul__word, noinline] def mine (x : UInt32) : UInt32 := x + 1\n"+R),(":= digWords r",":= (mine r.size.toUInt32).toUInt64 + digWords r")]),
}
def run(b,n):
    try: r=sp.run([str(b),str(n),"2"],capture_output=True,text=True,timeout=120)
    except sp.TimeoutExpired: return "timeout"
    return (r.returncode,r.stdout.split()[:3],r.stderr.count("index out of bounds"),r.stderr.count("p\n"))
bad=0
for name,(want,rs) in cases.items():
    if only and name not in only: continue
    s=src
    for a,b in rs:
        assert a in s,(name,a); s=s.replace(a,b,1)
    # a doc comment has to follow the attributes and helpers: drop it
    s=s.replace("/-- Product of two row-major `n × n` matrices. -/\n","")
    f=wd/f"{name}.lean"; f.write_text(s); st=wd/f"{name}.stock"; nat=wd/f"{name}.native"
    for o in(st,nat): o.unlink(missing_ok=True)
    a=sp.run([f"{tc}/bin/lean","-c",f"{st}.c",f.name],cwd=wd,env=env,capture_output=True,text=True)
    if a.returncode: print(f"FAIL {name}: stock Lean refuses it: {a.stdout[:300]}"); bad+=1; continue
    l=sp.run([f"{tc}/bin/leanc","-O3","-o",st,f"{st}.c"],env=env,capture_output=True,text=True)
    b=sp.run([str(ln),"build-exe",f.name,"--backend=hybrid","-o",str(nat)],cwd=wd,env=dict(env,LEAN_NATIVE_E2="1"),capture_output=True,text=True)
    msgs=[m[:300] for m in (b.stderr+b.stdout).split("\n") if m.startswith(("[E2","[K1]"))]
    g=sp.run([f"{tc}/bin/lean","--run",str(gate),str(repo/".lake/build"),str(tc),str(f),"matmul","product" if name=="same_names" else "matmul"],env=dict(env,LEAN_PATH=f"{repo}/.lake/build/lib/lean:{repo}/.lake/packages/lean-sys/.lake/build/lib/lean"),capture_output=True,text=True)
    ans=next((x for x in g.stdout.split("\n") if x.startswith(("ACCEPTED","REFUSED"))),"NO ANSWER "+(g.stdout+g.stderr)[-300:])
    wrapped=any(": wrap d around" in m for m in msgs)
    if l.returncode or b.returncode: print(f"FAIL {name}: build, stock {l.returncode}, native {b.returncode} {(l.stderr+b.stderr)[-400:]}"); bad+=1; continue
    rows=[(run(st,n),run(nat,n)) for n in(0,1,2,3,4,5,8,33,49,100)]; same=all(x==y for x,y in rows)
    ok=same and (rows[5][0][2]>0)==name.startswith("short") and wrapped==(want[0]=="W") and ans.startswith("ACCEPTED" if want[1]=="A" else "REFUSED"); bad+=not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: kernel installed={wrapped}, outputs and error stream equal={same}, panics at n=5: {rows[5][0][2]}")
    for m in msgs: print("       driver:",m)
    print("       gate:  ",ans[:300].replace("\n"," "),flush=True)
print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
