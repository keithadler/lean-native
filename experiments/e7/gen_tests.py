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
    for n in sizes ++ [2047, 2048, 2049, 4101, 8190, 8191, 8192, 8193, 8201, 10007] do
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
# ---- search
CK='''def sortedFrom (a : Array KEY) (i : Nat) (done : ∀ j, j < i → (h : j + 1 < a.size) → a[j] LE a[j + 1]) :
    Option (PLift (∀ j, (h : j + 1 < a.size) → a[j] LE a[j + 1])) :=
  if h : i + 1 < a.size then
    if hle : a[i] LE a[i + 1] then
      sortedFrom a (i + 1) fun j hj hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact done j hlt hs
        · exact hle
    else none
  else some ⟨fun j hs => done j (by omega) hs⟩

structure Input where
  keys : Array KEY
  queries : Array KEY
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] LE keys[i + 1]
'''
def smain(t="UInt32",le="≤",proof=True):
    rev=".reverse" if le=="≥" else ""
    mk=("match sortedFrom keys 0 (fun _ h => absurd h (Nat.not_lt_zero _)) with\n          | none => IO.println \"not sorted\"\n          | some ⟨h⟩ => " if proof else "")
    conv="" if t=="UInt64" else f".to{t}"
    inp="⟨keys, queries, h⟩" if proof else "⟨keys, queries⟩"
    return f'''def main : IO Unit := do
  for n in sizes do
    for q in [0, 1, 2, 11, 12, 13, 24, 25, 40] do
      for kind in [0, 1, 2, 3] do
        let m : UInt64 := [4294967296, 7, 1, 2 * n.toUInt64 + 1][kind]!
        let keys := (((Array.range n).map fun i => (rnd 1 i.toUInt64 m){conv}).qsort (· < ·)){rev}
        let queries := (Array.range q).map fun i => if i % 5 == 0 then keys.getD (i * 7 % (n + 1)) 3 else if i == 1 then 0 else if i == 2 then 4294967295 else (rnd 2 i.toUInt64 (m + 2)){conv}
        {mk}IO.println s!"{{n}} {{q}} {{kind}} {{id (solve {inp})}}"'''
def sea(name,prog,t="UInt32",le="≤",proof=True,ck=None):
    put("search",name,(CK if ck is None else ck).replace("KEY",t).replace("LE",le)+"\n"+prog,smain(t,le,proof))
FG='''def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size'''
LB="def solve (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32"
sea("orig",FG+"\n\n"+LB)
sea("variant1",'''/-- upper bound: other names, argument order, comparison and result -/
def above (pos : Nat) (limit : UInt32) (xs : Array UInt32) : Nat :=
  if h : pos < xs.size then
    if limit < xs[pos] then pos else above (pos + 1) limit xs
  else xs.size

def solve (inp : Input) : Array Nat := inp.queries.map fun v => 3 * above 0 v inp.keys + 1''')
sea("variant2",'''/-- descending 64-bit keys, a predicate with arithmetic, Bool test -/
def hit (d : Array UInt64) (v : UInt64) (k : Nat) : Nat :=
  if h : k < d.size then
    if d[k] / 16 ≤ v then k else hit d v (k + 1)
  else d.size

def solve (x : Input) : Array Bool := x.queries.map fun q => hit x.keys q 0 % 2 == 0''',t="UInt64",le="≥")
sea("near1_unsorted",FG+"\n\n"+LB,ck='''structure Input where
  keys : Array KEY
  queries : Array KEY
''',proof=False)
sea("near2_wrong_direction",FG+"\n\n"+LB,le="≥")
sea("near3_equal",FG.replace("≥ q","= q")+"\n\n"+LB)
sea("near4_wraps",FG.replace("keys[i] ≥","keys[i] + 5 ≥")+"\n\n"+LB)
sea("near5_stride",FG.replace("(i + 1)","(i + 2)")+"\n\n"+LB)
sea("near6_start",FG+"\n\n"+LB.replace("q 0","q 1"))
sea("near7_index",FG.replace("then i else","then i + 1 else")+"\n\n"+LB)
sea("refuse1_implemented_by",'''def other (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat := keys.size + q.toNat + i
'''+FG+"\nattribute [implemented_by other] firstGE\n\n"+LB)

# ---- stages
def smain2(t,vals):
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
        IO.println s!"{{kind}} {{n}} {{s}} {{id (solve a)}}"'''
u32=["(mix (s * 77 + i)).toUInt32","4294967295","0","(i % 8).toUInt32","if i % 2 == 0 then 4294967295 else 2147483648","1431655765 + (rnd s i 4).toUInt32"]
def sta(name,prog,t="UInt32",vals=u32): put("stages",name,prog,smain2(t,vals))
P='''def solve (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0'''
sta("orig",P)
sta("variant1",'''/-- other names, constants and predicate, intermediate values bound with `let` -/
def solve (input : Array UInt32) : UInt64 :=
  let scaled := input.map fun v => v * 7 + 9
  let kept := scaled.filter fun (v : UInt32) => v &&& 12 != 4 && v > 1000
  let mixed := kept.map fun (v : UInt32) => v ^^^ (v <<< 3)
  mixed.foldl (fun total v => total + v.toUInt64) 100''')
sta("variant2",'''/-- other types, functions with a name, an operator that depends on the order -/
def high (x : Int64) : UInt64 := x.toUInt64 >>> 5
def step (h : UInt64) (x : UInt32) : UInt64 := (h ^^^ x.toUInt64) * 0x100000001b3
def solve (a : Array Int64) : UInt64 :=
  (((a.map high).filter fun x => decide (x > 1000)).map fun x => x.toUInt32).foldl step 0xcbf29ce484222325''',t="Int64",vals=["(mix (s * 77 + i)).toInt64","-1","9223372036854775807","-9223372036854775808","(rnd s i 70000).toInt64"])
sta("near1_index",P.replace("a.map fun x => x * 3 + 1","a.mapIdx fun i x => x * 3 + i.toUInt32"))
sta("near2_stop",P.replace("x.toUInt64) 0","x.toUInt64) 0 (stop := 5)"))
sta("near3_right",P.replace(".foldl",".foldr").replace("fun acc x => acc +","fun x acc => 3 * acc +"))
sta("near4_reverse",P.replace("x >>> 7)).foldl","x >>> 7)).reverse.foldl").replace("acc + x","3 * acc + x"))
sta("near5_filter_range",'''def solve (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter (fun x => x &&& 5 != 0) 3).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0''')
sta("refuse1_implemented_by",'''def slow (x : UInt32) : UInt32 := x + 1
@[implemented_by slow] def el (x : UInt32) : UInt32 := x * 3 + 1
'''+P.replace("fun x => x * 3 + 1","el"))
sta("refuse2_in_let",'''def slow (x : UInt32) : UInt32 := x + 1
@[implemented_by slow] def el (x : UInt32) : UInt32 := x * 3 + 1
def solve (a : Array UInt32) : UInt64 :=
  let one := a.map el
  let two := one.filter fun (x : UInt32) => x &&& 5 != 0
  let three := two.map fun (x : UInt32) => x ^^^ (x >>> 7)
  three.foldl (fun acc x => acc + x.toUInt64) 0''')
