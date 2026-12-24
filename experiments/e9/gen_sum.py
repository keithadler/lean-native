"""gen_sum.py: writes sum/*.lean, folds that add numbers of a packed array. `check.py sum/*.lean` runs them.
First line: the reader each program must (`+`) or must not (`-`) be given."""
import pathlib
d=pathlib.Path(__file__).resolve().parent/"sum"; d.mkdir(exist_ok=True)
HEAD='''def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def words (n : UInt64) (f : UInt64 → UInt32) : Array UInt32 :=
  n.toNat.fold (fun i _ a => a.push (f i.toUInt64)) (Array.emptyWithCapacity n.toNat)
def sizes : List Nat := List.range 70 ++ [127, 128, 129, 255, 256, 257, 1023, 1024, 1025, 16383, 16384, 16385, 16386, 16400,
  32767, 32768, 32769, 49151, 49152, 49153, 70001, 200003]
/-- kind 0: any numbers, 1: small ones, 2: all 0, 3: all 2^32 - 1, 4: only high halves, 5: only low halves -/
def setup (n k : UInt64) : Array UInt32 := words n fun i =>
  if k == 0 then (mix i).toUInt32 else if k == 1 then (mix i).toUInt32 % 40 else if k == 2 then 0
  else if k == 3 then 0xffffffff else if k == 4 then 0xffff0000 else 0xffff
'''
MAIN='''def main : IO Unit := do
  for n in sizes do
    for k in [0:6] do
      IO.println s!"{n} {k} {run (setup n.toUInt64 k.toUInt64)}"
'''
def w(name,want,body): (d/f"{name}.lean").write_text(f"-- reader: sum_pack{want}\n"+HEAD+body+MAIN)
P=lambda f,p,g,op,b0="0",ty="UInt64":f"def run (a : Array UInt32) : {ty} :=\n  (((a.map fun x => {f}).filter fun (x : UInt32) => {p}).map fun (x : UInt32) => {g}).foldl (fun acc x => {op}) {b0}\n"
S="acc + x.toUInt64"
w("hit_all","+",P("x ^^^ 0","x == x","x ||| 0",S))
w("hit_start","+",P("x + 1","x &&& 1 == 0","x >>> 1",S,"0xffffffffffffff00"))
w("hit_none","+",P("x &&& 1","x > 1","x",S))
w("hit_word","+",P("x * 3","x > 7","x + 5","acc + (x ^^^ 0xffffffff).toUInt64"))
w("hit_pipeline","+",P("x * 5 + 3","x &&& 6 != 0","x ^^^ (x >>> 9)",S))
w("near_xor","-",P("x + 1","x > 1","x",'acc ^^^ x.toUInt64'))
w("near_product","-",P("x + 1","x > 1","x","acc * 3 + x.toUInt64"))
w("near_wide","-",P("x + 1","x > 1","x.toUInt64 * 77777",'acc + x'))
w("near_narrow","-",P("x + 1","x > 1","x","acc + x","0","UInt32"))
w("near_signed","-",P("x + 1","x > 1","x","acc + x.toInt32.toInt64.toUInt64"))
w("near_minus","-",P("x + 1","x > 1","x","acc - x.toUInt64"))
w("near_swapped","-",P("x + 1","x > 1","x","x.toUInt64 + acc"))
