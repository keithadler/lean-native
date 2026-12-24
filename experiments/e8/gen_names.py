"""gen_names.py: write names/. Each program is one of trees/ or stress/ plus an unrelated function whose C name, set by `export` or
`extern`, is one the engine generates in that program. refuse*: the original program must be kept, with nothing done in place.
nolink*: the program calls a C function that does not exist; it must not get ours. variant*/inplace*: similar names that are free."""
import pathlib
here=pathlib.Path(__file__).resolve().parent; out=here/"names"; out.mkdir(exist_ok=True)
E='@[export {0}] def other (x : UInt64) : UInt64 := x * 3 + 1\n'; P=E+'@[extern "{0}"] opaque twin (x : UInt64) : UInt64\n'
A='@[extern "{0}"] opaque twin (x : UInt64) : UInt64\n'; I=E+'@[extern c inline "{0}(#1)"] opaque twin (x : UInt64) : UInt64\n'
# the C types of `_walk`, `_stock` and `_data`: with equal types the C compiler has nothing to complain about
W='@[export {0}] def other (x : Term) : UInt8 := match x with | .leaf v => v.toUInt8 | _ => 77\n'
S='@[export {0}] def other (x : Term) : Term := match x with | .leaf v => .leaf (v + 1) | t => t\n'
D='@[export {0}] def other (x : UInt32) : UInt32 := x + 1000\n'
one='  IO.println s!"{other 13}"\n'; two='  IO.println s!"{other 13} {twin 13}"\n'; tw='  IO.println s!"{twin 13}"\n'
wl='  IO.println s!"{other (.leaf 5)} {other (.plus (.leaf 5) (.leaf 6))}"\n'; sl='  IO.println s!"{digest 7 [other (.leaf 5)]}"\n'
def add(name,src,sym,decl=E,line=one):
    s=(here/(src+".lean")).read_text(); head,sep,tail=s.partition("def main : IO Unit := do\n"); assert sep,src
    (out/(name+".lean")).write_text(head+decl.replace("{0}",sym)+"\n"+sep+line+tail)
B="trees/inplace1_once"; V="trees/variant4_odd"; M="l_run___fusion1_map"
for n in("walk","stock","data1"): add("refuse_"+n,B,"l_step___"+n); add(f"refuse_{n}_pair",B,"l_step___"+n,P,two)
add("refuse_walk_type",B,"l_step___walk",W,wl); add("refuse_stock_type",B,"l_step___stock",S,sl); add("refuse_data_type",B,"l_step___data1",D)
add("refuse_walk_inline",B,"l_step___walk",I,two); add("refuse_walk_boxed",B,"l_step___walk___boxed"); add("refuse_fast",V,"l_run___fast")
add("refuse_map",V,M); add("refuse_map_type",V,M,S,sl); add("refuse_map_walk",V,M+"___walk",W,wl); add("refuse_map_stock",V,M+"___stock",S,sl)
add("refuse_map_data",V,M+"___data1",D)
for n in("walk","stock"): add("nolink_"+n,B,"l_step___"+n,A,tw)
add("nolink_map_walk",V,M+"___walk",A,tw)
add("inplace_free_name",B,"l_step___walks_none".replace("walks","wal"),P,two); add("variant_free_name",V,"l_run___slow",P,two)
