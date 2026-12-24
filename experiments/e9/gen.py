"""gen.py: writes both/*.lean, programs with functions for both routes. The first line says which route each function must take:
K = proved kernel, R = rules, - = neither. `nolink` and `nobuild` programs must not link, neither with stock Lean nor with ours."""
import pathlib
out=pathlib.Path(__file__).resolve().parent/"both"; out.mkdir(exist_ok=True)
MIX="""def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025, 4100]
def bytes (s n : Nat) : ByteArray := ByteArray.mk ((Array.range n).map fun i => (mix (s * 77 + i).toUInt64).toUInt8)
def words (s n : Nat) : Array UInt32 := (Array.range n).map fun i => (mix (s * 77 + i).toUInt64).toUInt32
"""
HIST="""def count (a : ByteArray) (b : UInt8) : UInt32 :=
  a.size.fold (fun i h c => if a[i] == b then c + 1 else c) 0
def histogram (a : ByteArray) : Array UInt32 := (Array.range 256).map fun (b : Nat) => count a b.toUInt8
"""
PIPE="""def pipeline (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0
"""
DIV="""def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0
"""
WALSH="""def parity (x : UInt64) : Bool :=
PARITY
"""
def main(*ls): return "def main : IO Unit := do\n  for n in sizes do\n"+"".join(f"    IO.println s!\"{l}\"\n" for l in ls)
H,P,D="{n} {id (histogram (bytes 1 n))}","{n} {id (pipeline (words 2 n))}","{n} {id (divisorSum n.toUInt64)}"
T={
 # one function per route, side by side
 "pair":("histogram=K pipeline=R",MIX+HIST+PIPE+main(H,P)),
 "three":("histogram=K divisorSum=K pipeline=R",MIX+HIST+DIV+PIPE+main(H,P,D)),
 # a kernel's result goes into a rewritten function and the other way round
 "k_into_r":("histogram=K pipeline=R",MIX+HIST+PIPE+main("{n} {id (pipeline (histogram (bytes 3 n)))}")),
 "r_into_k":("divisorSum=K pipeline=R",MIX+DIV+PIPE+main("{n} {id (divisorSum (pipeline (words 3 n) % 5000))}")),
 # the function the rules change calls the kernel's function
 "r_calls_k":("divisorSum=K outer=R",MIX+DIV+"""def outer (a : Array UInt32) : UInt64 :=
  divisorSum (((((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0) % 3000)
"""+main("{n} {id (outer (words 3 n))}")),
 # used after the call, so the argument stays shared
 "shared":("histogram=K pipeline=R",MIX+HIST+PIPE+"def main : IO Unit := do\n  for n in sizes do\n    let a := bytes 4 n\n    let w := words 5 n\n    let h := id (histogram a)\n    let p := id (pipeline w)\n    IO.println s!\"{h} {p} {a.size} {a} {w} {id (histogram a) == h} {id (pipeline w) == p}\"\n"),
 # the same function twice, under two names
 "twice":("histogram=K again=K pipeline=R",MIX+HIST+HIST[HIST.index("def histogram"):].replace("histogram","again")+PIPE+main(H,"{id (again (bytes 6 n))}",P)),
 # an exported function has its own C name: no kernel, the rules may take it
 "exported":("histogram=R pipeline=R",MIX+HIST.replace("def histogram","@[export my_histogram] def histogram")+PIPE+main(H,P)),
 # the kernel's exact text does not fit, the rule is more general
 "only_rule":("divisorSum=R pipeline=R",MIX+DIV.replace("let d := i.toUInt64 + 1\n    if n % d == 0 then acc + d else acc","if n % (i.toUInt64 + 1) == 0 then (i.toUInt64 + 1) + acc else acc")+PIPE+main(D,P)),
 # the rule for the counts allows any start value, no kernel and no rule has the other condition
 "near_kernel":("histogram=R divisorSum=-",MIX+HIST.replace("then c + 1 else c) 0","then c + 1 else c) 1")+DIV.replace("== 0 then","== 1 then")+main(H,D)),
 "implemented_by":("histogram=- pipeline=R",MIX+HIST.replace("def count","def count2 (_ : ByteArray) (b : UInt8) : UInt32 := b.toUInt32\n@[implemented_by count2] def count")+PIPE+main(H,P)),
 # names
 "export_fallback":("",MIX+HIST+"@[export e2_fallback_l_histogram, noinline] def mine (a : ByteArray) : Array UInt32 := #[a.size.toUInt32]\n"+PIPE+main(H,P,"{mine (bytes 1 n)}")),
 "export_kernel":("",MIX+HIST+"@[export v4_histogram, noinline] def mine (a : ByteArray) : Array UInt32 := #[a.size.toUInt32]\n"+PIPE+main(H,P,"{mine (bytes 1 n)}")),
 "export_kernel_divisor":("",MIX+DIV+"@[export k1_divisor_sum, noinline] def mine (a : UInt64) : UInt64 := a * 7\n"+PIPE+main(D,P,"{mine n.toUInt64}")),
 "export_theorem":("",MIX+HIST+"def histogram._native := 5\n"+PIPE+main(H,P,"{histogram._native}")),
 "export_rule":("",MIX+HIST+"@[export l_pipeline___fast, noinline] def mine (a : UInt64) : UInt64 := a * 7\n"+PIPE+main(H,P,"{mine n.toUInt64}")),
 "nolink_kernel":("",MIX+HIST+"@[extern \"v4_histogram\"] opaque twin (x : UInt64) : UInt64\n"+PIPE+main(H,P,"{twin 3}")),
 "nolink_divisor":("",MIX+DIV+"@[extern \"k1_divisor_sum\"] opaque twin (x : UInt64) : UInt64\n"+PIPE+main(D,P,"{twin 3}")),
 "nobuild_inline":("",MIX+DIV+"@[extern c inline \"k1_divisor_sum(#1)\"] opaque twin (x : UInt64) : UInt64\n"+PIPE+main(D,P,"{twin 3}")),
 "nolink_fallback":("",MIX+HIST+"@[extern \"e2_fallback_l_histogram\"] opaque twin (x : UInt64) : UInt64\n"+PIPE+main(H,P,"{twin 3}")),
 "nolink_rule":("",MIX+HIST+"@[extern \"l_pipeline___fast\"] opaque twin (x : UInt64) : UInt64\n"+PIPE+main(H,P,"{twin 3}")),
}
for n,(r,s) in T.items(): (out/f"{n}.lean").write_text(f"-- routes: {r}\n"+s)
