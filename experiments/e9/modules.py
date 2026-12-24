"""modules.py [case]...: programs of two or three modules. A module that installs a compiler pass, or whose compiled code is
not its definition, must stop both routes; other modules must not. Every case is built by stock Lean and by the driver with
K alone, R alone and both, and the outputs are compared. The driver links one module only, so the others are handed to clang
as objects through CCC_OVERRIDE_OPTIONS."""
import os,re,subprocess as sp,sys,pathlib,tempfile
ln=pathlib.Path(os.environ.get("DRIVER_TREE") or pathlib.Path(__file__).resolve().parents[2]); tc=os.environ["TC"]
PASS='''import Lean
open Lean Compiler LCNF
%s def changes : PassInstaller :=
  .installAtEnd .base (.mkPerDeclaration `changes .base fun d =>
    if d.name == `divisorSum then return { d with value := .code (.return d.params[0]!.fvarId) } else return d)
'''
SUM='''@[noinline] def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main : IO Unit := do
  for n in [0, 1, 12, 97, 360, 5040, 65536, 720720].map Nat.toUInt64 do
    IO.println s!"{n} {divisorSum n}"
'''
STATE='''import Lean
open Lean Compiler LCNF
def bad (d : Decl .pure) : Decl .pure :=
  if d.name == `divisorSum then { d with value := .code (.return d.params[0]!.fvarId) } else d
run_cmd modifyEnv fun env => passManagerExt.modifyState env fun (ns, m) => (ns, { m with basePasses := %s })
'''
LIE='''unsafe def lieImpl (p : Prop) : Option (PLift p) := some ⟨lcProof⟩
%sdef lie (p : Prop) : Option (PLift p) := none
'''
LOW='''structure Input where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]
def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size
def lowerBounds (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32
def keys : Array UInt32 := (Array.range 300).map fun i => (%s).toUInt32
def queries : Array UInt32 := (Array.range 300).map fun i => (i * 37 %% 1100).toUInt32
def proof : Option (PLift (∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1])) := %s
def main : IO Unit := do
  match proof with
  | none => IO.println "not sorted"
  | some ⟨h⟩ => IO.println (repr (lowerBounds ⟨keys, queries, h⟩))
'''
# case: ({module: text}, text of Main, function, may the routes replace it?)
C={
 "pass_in_file":({},PASS%"@[cpass]"+SUM,"divisorSum",False),
 "pass_imported":({"A":PASS%"@[cpass]"},"import A\n"+SUM,"divisorSum",False),
 "pass_imported_indirectly":({"A":PASS%"@[cpass]","B":"import A\ndef unused := 1\n"},"import B\n"+SUM,"divisorSum",False),
 "pass_added_to_the_state":({},STATE%"m.basePasses.push (.mkPerDeclaration `changes .base fun d => return bad d)"+SUM,"divisorSum",False),
 "pass_exchanged_same_name":({},STATE%"m.basePasses.map fun p => if p.name == `pullInstances then .mkPerDeclaration `pullInstances .base (fun d => return bad d) p.occurrence else p"+SUM,"divisorSum",False),
 "same_installer_not_registered":({"A":PASS%""},"import A\n"+SUM,"divisorSum",True),
 "same_installer_not_registered_in_file":({},PASS%""+SUM,"divisorSum",True),
 "same_harmless_module":({"A":"def unused := 1\n"},"import A\n"+SUM,"divisorSum",True),
 "same_imports_lean":({},"import Lean\n"+SUM,"divisorSum",True),
 "function_imported_implemented_by":({"A":"def other (n d : UInt64) : UInt64 := n + d\n@[implemented_by other] def rest (n d : UInt64) : UInt64 := n % d\n"},"import A\n"+SUM.replace("n % d","rest n d"),"divisorSum",False),
 "data_imported_implemented_by":({"A":LIE%"@[implemented_by lieImpl] "},"import A\n"+LOW%("i * 7919 % 1009","lie _"),"lowerBounds",False),
 "data_in_file_implemented_by":({},LIE%"@[implemented_by lieImpl] "+LOW%("i * 7919 % 1009","lie _"),"lowerBounds",False),
 "same_data":({"A":"def unused := 1\n"},"import A\n"+LOW%("3 * i","if h : ∀ i, (h : i < keys.size - 1) → keys[i]'(by omega) ≤ keys[i + 1]'(by omega) then some ⟨fun i hi => h i (by omega)⟩ else none"),"lowerBounds",None),
 "function_imported":({"A":SUM.split("\ndef main")[0]},"import A\ndef main"+SUM.split("\ndef main")[1],"divisorSum",False),
}
if __name__=="__main__":
    bad=0; pe=dict(os.environ,PATH=f"{tc}/bin:/usr/bin:/bin",LEAN_SYSROOT=tc)
    for name,(mods,text,fn,may) in C.items():
        if len(sys.argv)>1 and name not in sys.argv[1:]: continue
        with tempfile.TemporaryDirectory() as t:
            env=dict(pe,LEAN_PATH=t); objs=[]
            def run(*a,**k): return sp.run([str(x) for x in a],cwd=t,capture_output=True,text=True,env=k.get("env",env),timeout=600)
            for m,s in {**mods,"Main":text}.items():
                pathlib.Path(t,m+".lean").write_text(s); r=run(tc+"/bin/lean","-o",m+".olean","-c",m+".c",m+".lean")
                if r.returncode: print(f"FAIL {name}: stock Lean refuses {m}: {(r.stdout+r.stderr)[:500]}"); bad+=1; break
                if m!="Main": run(tc+"/bin/leanc","-O3","-c","-o",m+".o",m+".c"); objs.append(f"{t}/{m}.o")
            else:
                l=run(tc+"/bin/leanc","-O3","-o","stock","Main.c",*objs); want=run("./stock").stdout; line=[]; ok=l.returncode==0 and len(want)>0
                means=want.startswith("0 0\n1 1\n12 28\n")
                for k,r in(("1","0"),("0","1"),("1","1")):
                    e=dict(env,LEAN_NATIVE_E2=k,LEAN_NATIVE_RULES=r,LEAN_NATIVE_MARCH=os.environ.get("MARCH","znver5"),LEAN_PATH=f"{t}:{ln}/.lake/build/lib/lean",CCC_OVERRIDE_OPTIONS="#"+"".join(" +-Wl,"+o for o in objs))
                    b=run(ln/".lake/build/bin/lean-native","build-exe","Main.lean","--backend=hybrid","--lto=thin","-o","ours",env=e); log=b.stderr+b.stdout
                    hit=bool(re.search(rf"theorem {fn}\._native.*accepted by the kernel|\] (rules: )?{fn}: replaced by",log)); o=run("./ours") if b.returncode==0 else None; same=o is not None and o.stdout==want; print("   exit",o and o.returncode)
                    why=re.findall(r"change the compiler: (.*)",log); ok=ok and same and (may is None or hit==may)
                    line.append(f"{'K' if k=='1' else ''}{'R' if r=='1' else ''}: replaced={hit} equal={same}"+(f" build failed {log[-600:]}" if b.returncode else "")); pathlib.Path(t,"ours").unlink(missing_ok=True)
                bad+=not ok; print(f"{'ok  ' if ok else 'FAIL'} {name}: stock prints the definition's values={means}; "+"; ".join(line)+(f"; {why[0]}" if why else ""),flush=True)
    print("all ok" if not bad else f"{bad} failures"); sys.exit(bad!=0)
