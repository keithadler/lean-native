"""gen_filter.py: writes filter/*.lean, programs with filters of packed numbers. `check.py filter/*.lean` runs them.
First line: the route of the function made for filter i (`F i`), `-` if there must be none."""
import pathlib
d=pathlib.Path(__file__).resolve().parent/"filter"; d.mkdir(exist_ok=True)
HEAD='''def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def words (n : UInt64) (f : UInt64 → UInt32) : Array UInt32 :=
  n.toNat.fold (fun i _ a => a.push (f i.toUInt64)) (Array.emptyWithCapacity n.toNat)
def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 4100, 70001]
/-- kind 0: any numbers, 1: small ones, 2: all 0, 3: all 2^32 - 1, 4: around the limits -/
def setup (n k : UInt64) : Array UInt32 := words n fun i =>
  if k == 0 then (mix i).toUInt32 else if k == 1 then (mix i).toUInt32 % 40 else if k == 2 then 0
  else if k == 3 then 0xffffffff else (mix i).toUInt32 % 5 + 0xfffffffd
'''
MAIN='''def main : IO Unit := do
  for n in sizes do
    for k in [0:5] do
      let r := run (setup n.toUInt64 k.toUInt64)
      IO.println s!"{n} {k} {r.size} {hash r} {r.toList.take 40}"
'''
F=lambda i:f"LeanNative.Rules.Packed.filter_{i}"
def w(name,routes,body,main=MAIN):
    (d/f"{name}.lean").write_text("-- routes: "+" ".join(f"{F(i)}={r}" for i,r in enumerate(routes))+"\n"+HEAD+body+main)
one=lambda t:f"def run (a : Array UInt32) : Array UInt32 := a.filter fun x => {t}\n"
w("hit_three","R",one("x % 3 == 0"))
w("hit_less","R",one("x < 1000000000"))
w("hit_mask_and","R",one("x &&& 7 == 5 && x != 13"))
w("hit_or_not","R",one("!(x % 4294967295 == 0) || x ≥ 4294967294"))
w("hit_named","R",'''def modulus : UInt32 := 641
def good (x : UInt32) : Bool := x % modulus != 0
def run (a : Array UInt32) : Array UInt32 := a.filter good
''')
w("hit_two","RR",'''def f (a : Array UInt32) : Array UInt32 := a.filter fun x => x % 7 == 0
def g (a : Array UInt32) : Array UInt32 := a.filter fun x => x > 30
def h (a : Array UInt32) : Array UInt32 := a.filter fun x => x % 7 == 0
def run (a : Array UInt32) : Array UInt32 := f a ++ g a ++ h a
''')
w("hit_all_none","RR",'''def run (a : Array UInt32) : Array UInt32 := (a.filter fun x => x ≤ 4294967295) ++ a.filter fun x => x < 0
''')
w("hit_push_result","R",'''def run (a : Array UInt32) : Array UInt32 :=
  let r := a.filter fun x => x % 5 == 0
  (((r.push 1).push 2).modify 0 (· + 1)).push 3
''')
w("hit_shared_result","R",one("x % 5 == 0"),'''def main : IO Unit := do
  for n in sizes do
    for k in [0:5] do
      let r := run (setup n.toUInt64 k.toUInt64)
      let s := (r.push 7).reverse
      let t := r.map (· + 1)
      IO.println s!"{n} {k} {r.size} {hash r} {hash s} {hash t} {r.toList.take 9}"
''')
w("near_even","-",one("x % 6 == 0"))
w("near_rest","-",one("x % 3 == 1"))
w("near_quotient","-",one("x / 3 == 0"))
w("near_filterMap","-","def run (a : Array UInt32) : Array UInt32 := a.filterMap fun x => if x % 3 == 0 then some (x + 1) else none\n")
w("near_partial_range","-","def run (a : Array UInt32) : Array UInt32 := a.filter (fun x => x % 3 == 0) 1 5\n")
w("near_captured","-",'''def pick (d : UInt32) (a : Array UInt32) : Array UInt32 := a.filter fun x => x % d == 0
def run (a : Array UInt32) : Array UInt32 := pick a.size.toUInt32 a
''')
w("near_twice","-","def run (a : Array UInt32) : Array UInt32 := (a.filter fun x => x % 3 == 0).filter fun x => x < 9\n")
w("near_array_used","-","def run (a : Array UInt32) : Array UInt32 := (a.filter fun x => x % 3 == 0) ++ a.reverse\n")
w("near_int32","-",'''def back (a : Array Int32) : Array Int32 := a.filter fun x => x < 9
def run (a : Array UInt32) : Array UInt32 := (back (a.map (·.toInt32))).map (·.toUInt32)
''')
w("near_replaced","-",'''def good (x : UInt32) : Bool := x % 3 == 0
@[implemented_by good] def other (x : UInt32) : Bool := x < 9
def run (a : Array UInt32) : Array UInt32 := a.filter other
''')
w("near_kernel_name","-",'@[export v4_compact_0, noinline] def mine (x : UInt32) : UInt32 := x + 1\n'+one("x % 3 == 0"),MAIN+'    IO.println s!"{mine n.toUInt32}"\n')
w("near_function_name","-",'@[export l_LeanNative_Rules_Packed_filter__0, noinline] def mine (x : UInt32) : UInt32 := x + 1\n'+one("x % 3 == 0"),MAIN+'    IO.println s!"{mine n.toUInt32}"\n')
w("near_replaced_deep","-",'''def small (x : UInt32) : Bool := x < 9
@[implemented_by small] def third (x : UInt32) : Bool := x % 3 == 0
def good (x : UInt32) : Bool := third x || x == 5
def run (a : Array UInt32) : Array UInt32 := a.filter good
''')
w("near_extern_constant","-",'''def seven : UInt32 := 7
@[implemented_by seven] def three : UInt32 := 3
def run (a : Array UInt32) : Array UInt32 := a.filter fun x => x % three == 0
''')
w("near_float_order","-","def run (a : Array UInt32) : Array UInt32 := a.filter fun x => x.toInt32 < 9\n")
