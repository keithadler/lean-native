"""near.py <native-benchmarks checkout> <work dir> <lean-native> <stock toolchain>: programs that differ a little from
walsh_hadamard and nqueens. Each is built by stock Lean and by the driver, the outputs are compared, and the kernel gate
is asked without the matcher. Names: same* must be accepted, all others must not get the theorem."""
import sys,subprocess as sp,pathlib,os,re
nb,wd,ln,tc=[pathlib.Path(a).resolve() for a in sys.argv[1:5]]; here=pathlib.Path(__file__).resolve().parent; repo=here.parents[2]
wd.mkdir(exist_ok=True); env=dict(os.environ,PATH=f"{tc}/bin:/usr/bin:/bin",LEAN_SYSROOT=str(tc))
def prog(p): return "".join((nb/q).read_text() for q in("common/harness.lean.head",f"programs/{p}/naive.lean","common/harness.lean.tail"))
W,Q=prog("walsh_hadamard"),prog("nqueens")
def sub(s,*rs):
    for a,b in rs:
        assert a in s,a
        s=s.replace(a,b,1)
    return s
DW="def walshHadamard"; DP="def parity"; DS="def safe"; DPL="def place"; DR="def run"
par2="def parity2 (x : UInt64) : Bool := x &&& 1 == 1\n"
saf2="def safe2 (_c _d : UInt32) (_q : List UInt32) : Bool := true\n"
walsh={
 "same_original":[], "same_names":[(DP,DP),("def parity","def oddBits"),("if parity","if oddBits"),("def walshHadamard (a","def transform (a"),(":= walshHadamard a",":= transform a")],
 "constant_shift":[("x >>> 32","x >>> 31")], "constant_parity":[("x &&& 1 == 1","x &&& 1 == 0")], "constant_start":[("+ a[j]) 0","+ a[j]) 1")],
 "same_function_other_capacity":[("(Array.emptyWithCapacity a.size)\n\n","(Array.emptyWithCapacity 7)\n\n")],
 "operator_swapped":[("then acc - a[j] else acc + a[j]","then acc + a[j] else acc - a[j]")], "operator_or":[("i.toUInt64 &&& j","i.toUInt64 ||| j")],
 "operator_map":[("acc + a[j]","acc + (a[j] ^^^ 5)"),("acc - a[j]","acc - (a[j] ^^^ 5)")],
 "bound_outer":[("  a.size.fold (fun i","  (a.size - 1).fold (fun i")], "bound_inner":[("out.push (a.size.fold (fun j _ acc","out.push ((a.size - 1).fold (fun j _ acc")],
 "instance_add":[(DW,"instance : HAdd UInt32 UInt32 UInt32 := ⟨fun x y => x ^^^ y⟩\n"+DW)],
 "instance_and":[(DW,"instance : HAnd UInt64 UInt64 UInt64 := ⟨fun x y => UInt64.land x (UInt64.lor y 1)⟩\n"+DW)],
 "implemented_by":[(DP,par2+"@[implemented_by parity2]\n"+DP)],
 "implemented_by_root":[(DW,"def other (a : Array UInt32) : Array UInt32 := a\n@[implemented_by other]\n"+DW)],
 "csimp":[(DW,"def parity3 := parity\ntheorem odd : @parity = @parity3 := rfl\nattribute [csimp] odd\n"+DW)] ,
 "csimp_axiom":[(DW,par2+"axiom odd : @parity = @parity2\nattribute [csimp] odd\n"+DW)],
 "extern":[(DP,"@[extern \"other_parity\"]\n"+DP)],
 "trace":[("  let x := x ^^^ (x >>> 32)","  let x := dbgTrace \"p\" fun _ => x ^^^ (x >>> 32)")],
 "axiom_in_proof":[(DW,"axiom trust {p : Prop} : p\n"+DW),("then acc - a[j]","then acc - a[j]'trust")],
 "same_library_name_unused":[(DW,"def Walsh.walshHadamard (a : Array UInt32) : Array UInt32 := a\n"+DW)],
 "library_name_helper":[("def parity","def Walsh.parity"),("if parity","if Walsh.parity")],
 "library_name_is_f":[(DW,"def Walsh.walshHadamard (a : Array UInt32) : Array UInt32 := a\n@[noinline] def identity (a : Array UInt32) : Array UInt32 := Walsh.walshHadamard a\n"+DW),(":= walshHadamard a",":= walshHadamard (identity a)")],
 "theorem_name":[(DR,"def walshHadamard._native := 0\n"+DR)],
 "symbol_taken":[(DW,"@[export k1_walsh_hadamard, noinline] def mine (x : UInt32) : UInt32 := x + 1\n"+DW),("digWords r\n","(mine r.size.toUInt32).toUInt64 + digWords r\n")],
}
queens={
 "same_original":[], "same_names":[("def safe","def free"),("&& safe","&& free"),("if safe","if free"),("def place","def count"),("acc + place","acc + count"),(":= place n",":= count n")],
 "constant_step":[("(d + 1) qs","(d + 2) qs")], "constant_first":[("c.toUInt32 1 qs","c.toUInt32 2 qs")], "constant_leaf":[("| 0, _ => 1","| 0, _ => 2")],
 "operator_dropped":[("q + d != c && ","")], "operator_minus":[("q != c + d","q != c - d")], "bound_rows":[("place n n.toNat []","place n (n.toNat - 1) []")],
 "bound_columns":[("n.toNat.fold (fun c","(n.toNat + 1).fold (fun c")],
 "instance_add":[(DPL,"instance : HAdd UInt64 UInt64 UInt64 := ⟨fun x y => UInt64.add (UInt64.add x y) 1⟩\n"+DPL)],
 "instance_beq":[(DS,"instance (priority := high) : BEq UInt32 := ⟨fun x y => x.toNat % 4 == y.toNat % 4⟩\n"+DS)],
 "implemented_by":[(DS,saf2+"@[implemented_by safe2]\n"+DS)],
 "csimp_axiom":[(DPL,saf2+"axiom all : @safe = @safe2\nattribute [csimp] all\n"+DPL)],
 "equation":[(DPL,"def safe3 := safe\ntheorem all : @safe = @safe3 := rfl\nattribute [csimp] all\n"+DPL)],
 "same_library_name_unused":[(DR,"def LeanNative.Queens.place (_n : UInt32) (_r : Nat) (_q : List UInt32) : UInt64 := 5\n"+DR)],
 "library_name_helper":[("def safe","def LeanNative.Queens.safe"),("&& safe","&& safe"),("if safe","if LeanNative.Queens.safe")],
 "symbol_taken":[(DPL,"@[export e2_loop, noinline] def mine (x : UInt64) : UInt64 := x + 1\n"+DPL),("def digest (r : Output) : UInt64 := r","def digest (r : Output) : UInt64 := mine r")],
}
bad=0
def run(b,n):
    try: r=sp.run([str(b),str(n),"2"],capture_output=True,text=True,timeout=120)
    except sp.TimeoutExpired: return "timeout"
    return (r.returncode,r.stdout.split()[:3],len(re.findall(r"(?m)^p$",r.stderr)))
only=sys.argv[5:]
for kind,src,cases,sizes in(("walsh",W,walsh,(0,1,2,3,5,8,33,64,256)),("queens",Q,queens,(0,1,2,3,5,8,9))):
    for name,rs in cases.items():
        if only and name not in only: continue
        f=wd/f"{kind}_{name}.lean"; f.write_text(sub(src,*rs)); st=wd/f"{kind}_{name}.stock"; nat=wd/f"{kind}_{name}.native"
        for o in(st,nat): o.unlink(missing_ok=True)
        a=sp.run([f"{tc}/bin/lean","-c",f"{st}.c",f.name],cwd=wd,env=env,capture_output=True,text=True)
        if a.returncode: print(f"FAIL {kind} {name}: stock Lean refuses it: {a.stdout[:300]}"); bad+=1; continue
        l=sp.run([f"{tc}/bin/leanc","-O3","-o",st,f"{st}.c"],env=env,capture_output=True,text=True)
        b=sp.run([str(ln),"build-exe",f.name,"--backend=hybrid","-o",str(nat)],cwd=wd,env=dict(env,LEAN_NATIVE_E2="1"),capture_output=True,text=True)
        text=b.stderr+b.stdout; msgs=[m[:330] for m in text.split("\n") if m.startswith(("[E2","[K1]"))]
        proved=any(m.startswith("[K1] theorem") for m in msgs); wrapped=any(": wrap d around" in m for m in msgs)
        fn={"same_names":"transform","library_name_is_f":"identity"}.get(name,"walshHadamard") if kind=="walsh" else "run"
        g=sp.run([f"{tc}/bin/lean","--run",str(here/"Gate.lean"),str(repo/".lake/build"),str(tc),str(f),kind,fn],env=dict(env,LEAN_PATH=f"{repo}/.lake/build/lib/lean:{repo}/.lake/packages/lean-sys/.lake/build/lib/lean"),capture_output=True,text=True)
        gate=next((x for x in g.stdout.split("\n") if x.startswith(("ACCEPTED","REFUSED"))),"NO ANSWER "+(g.stdout+g.stderr)[-300:])
        if l.returncode or b.returncode:
            same="not linkable by stock" if l.returncode and b.returncode else f"BUILD stock {l.returncode} native {b.returncode} {text[-500:]}"
            ok=l.returncode!=0 and b.returncode!=0
        else: same=all(run(st,n)==run(nat,n) for n in sizes); ok=same
        want=name.startswith("same"); ok=ok and wrapped==(want and name!="same_function_other_capacity" or name=="library_name_is_f") and gate.startswith("ACCEPTED" if want or name=="symbol_taken" else "REFUSED")
        bad+=not ok
        print(f"{'ok  ' if ok else 'FAIL'} {kind} {name}: proved wrapper={wrapped}, outputs equal={same}")
        for m in msgs: print("       driver:",m)
        print("       gate:  ",gate[:330].replace("\n"," "),flush=True)
print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
