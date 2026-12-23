"""gen_tests.py: writes the test programs of the array rules (subarray, histogram, lower_bound, pipeline)."""
import pathlib
here=pathlib.Path(__file__).resolve().parent
MIX='''def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

'''
def put(d,name,prog,main):
    (here/d).mkdir(exist_ok=True); (here/d/(name+".lean")).write_text(MIX+prog.strip("\n")+"\n\n"+main.strip("\n")+"\n")
# ---- subarray
def submain(t,vals,f="solve"):
    v="\n".join(f"  | {k} => {e}" for k,e in enumerate(vals))
    return f'''def value (kind : Nat) (s i : UInt64) : {t} :=
  match kind with
{v}
  | _ => {vals[0]}

def main : IO Unit := do
  for kind in List.range {len(vals)} do
    for n in sizes do
      for s in [1, 2, 3] do
        let a : Array {t} := (Array.range n).map fun i => value kind s i.toUInt64
        IO.println s!"{{kind}} {{n}} {{s}} {{id ({f} a)}}"'''
i32=["(rnd s i 2001).toUInt32.toInt32 - 1000","(mix (s * 77 + i)).toUInt32.toInt32","if rnd s i 2 == 0 then 2147483647 else -2147483648","-2147483648","2147483647","if rnd s i 50 == 0 then 900 else -7","if rnd s i 50 == 0 then -900 else 7","0"]
def sub(name,helper,call,t="Int32",el="a[j].toInt64",vals=i32,b0="0",size="a.size"):
    put("subarray",name,helper+"\n\n"+call,submain(t,vals))
H='''def bestFrom (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    bestFrom a (j + 1) s (if s > best then s else best)
  else best'''
C='''def solve (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => bestFrom a i 0 best) 0'''
sub("orig",H,C)
sub("variant1",'''/-- other names, argument order and element function -/
def climb (top : Int64) (k : Nat) (run : Int64) (xs : Array Int32) : Int64 :=
  if h : k < xs.size then
    climb (if run + (3 * xs[k].toInt64 - 5) > top then run + (3 * xs[k].toInt64 - 5) else top) (k + 1) (run + (3 * xs[k].toInt64 - 5)) xs
  else top''','''def solve (xs : Array Int32) : Int64 :=
  xs.size.fold (fun k _ top => climb top k 0 xs) (-40)''')
sub("variant2",'''/-- bytes around 128, start value 7, the helper has a parameter of its own -/
def scan (c : UInt8) (a : Array UInt8) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let t := s + (if a[j] == c then 1000 else a[j].toUInt64.toInt64 - 128)
    scan c a (j + 1) t (if t > best then t else best)
  else best''','''def solve (a : Array UInt8) : Int64 :=
  a.size.fold (fun i _ best => scan 42 a i 0 best) 7''',t="UInt8",vals=["(mix (s * 77 + i)).toUInt8","0","255","42","if rnd s i 40 == 0 then 42 else 100"])
sub("near1_reset",H.replace("let s := s + a[j].toInt64","let s := (if s < 0 then 0 else s) + a[j].toInt64"),C)
sub("near2_start",H,C.replace("bestFrom a i 0","bestFrom a i 1"))
sub("near3_min",H.replace("s > best","s < best"),C)
sub("near4_unbounded",H.replace("Int32","Int64").replace(".toInt64",""),C.replace("Int32","Int64"),t="Int64",vals=["(mix (s * 77 + i)).toInt64","(rnd s i 2001).toInt64 - 1000","if rnd s i 2 == 0 then 9223372036854775807 else -9223372036854775808"])
sub("near5_stride",H.replace("(j + 1)","(j + 2)"),C)
sub("near6_index",H,C.replace("bestFrom a i 0","bestFrom a (i + 1) 0"))
sub("near7_else",H.replace("else best)\n  else best","else best)\n  else s"),C)
sub("refuse1_implemented_by",'''def other (a : Array Int32) (_ : Nat) (_ best : Int64) : Int64 := best + a.size.toUInt64.toInt64
@[implemented_by other]
'''+H,C.replace("def solve","def solve"))
# ---- buckets
def bmain(vals,t="ByteArray"):
    v="\n".join(f"  | {k} => {e}" for k,e in enumerate(vals))
    mk="(ByteArray.mk ((Array.range n).map fun i => value kind s i.toUInt64))" if t=="ByteArray" else "((Array.range n).map fun i => value kind s i.toUInt64)"
    return f'''def value (kind : Nat) (s i : UInt64) : UInt8 :=
  match kind with
{v}
  | _ => {vals[0]}

def main : IO Unit := do
  for kind in List.range {len(vals)} do
    for n in sizes ++ [2047, 2048, 2049, 4100, 20011] do
      for s in [1, 2] do
        let a : {t} := {mk}
        IO.println s!"{{kind}} {{n}} {{s}} {{id (solve a)}}"'''
bv=["(mix (s * 77 + i)).toUInt8","0","255","if rnd s i 40 == 0 then 42 else 100","i.toUInt8","(i / 4 % 3).toUInt8 + 250"]
def buc(name,prog,**k): put("buckets",name,prog,bmain(bv,**k))
CN='''def count (a : ByteArray) (b : UInt8) : UInt32 :=
  a.size.fold (fun i h c => if a[i] == b then c + 1 else c) 0'''
HI='''def solve (a : ByteArray) : Array UInt32 :=
  (Array.range 256).map fun (b : Nat) => count a b.toUInt8'''
buc("orig",CN+"\n\n"+HI)
buc("variant1",'''/-- other names, argument order, key function, weight, start value and number of buckets -/
def weigh (cls : Nat) (xs : ByteArray) : UInt32 :=
  xs.size.fold (fun k _ acc => if (xs[k] >>> 4) ^^^ 3 == cls.toUInt8 then acc + 40000007 else acc) (cls.toUInt32 * 5 + 1)

def solve (xs : ByteArray) : Array UInt32 := (Array.range 19).map fun c => weigh c xs''')
buc("variant2",'''/-- no helper, buckets from an array of bytes -/
def solve (d : ByteArray) : Array UInt32 :=
  #[0, 7, 42, 100, 255, 7].map fun (c : UInt8) => d.size.fold (fun j _ t => if d[j] == c then t + 1 else t) 0''')
buc("near1_not_equal",CN.replace("==","!=")+"\n\n"+HI)
buc("near2_max",CN.replace("c + 1 else c","c + 1 else 0")+"\n\n"+HI)
buc("near3_neighbour",CN.replace("a[i] == b","a[i] == b && i % 3 == 0")+"\n\n"+HI)
buc("near4_prefix",CN.replace("a.size.fold (fun i h c","(a.size - 1).fold (fun i h c")+"\n\n"+HI)
buc("near5_position",CN.replace("c + 1 else","c + i.toUInt32 else")+"\n\n"+HI)
buc("near6_double",CN.replace("c + 1 else","c * 2 + 1 else")+"\n\n"+HI)
buc("refuse1_implemented_by",'''def other (a : ByteArray) (b : UInt8) : UInt32 := a.size.toUInt32 + b.toUInt32
@[implemented_by other]
'''+CN+"\n\n"+HI)
