"""gen_names.py: write the programs in names/. Each is a test of another group plus an unrelated function whose C name, set by
`export` or `extern`, is one the engine generates in that program."""
import pathlib
here=pathlib.Path(__file__).resolve().parent; out=here/"names"; out.mkdir(exist_ok=True)
EXPORT='@[export {0}] def other (x : UInt64) : UInt64 := x * 3 + 1\n'
PAIR=EXPORT+'@[extern "{0}"] opaque twin (x : UInt64) : UInt64\n'
ALONE='@[extern "{0}"] opaque twin (x : UInt64) : UInt64\n'
INLINE=EXPORT+'@[extern c inline "{0}(#1)"] opaque twin (x : UInt64) : UInt64\n'
# the C type of `solve._fast`: with equal types the C compiler has nothing to complain about
SAME='@[export {0}] def other (x : String) : String := x ++ "!"\n'
Q='  IO.println (other "text")\n'
O='  IO.println s!"{other 13}"\n'; P='  IO.println s!"{other 13} {twin 13}"\n'; A='  IO.println s!"{twin 13}"\n'
def add(name,src,sym,decl=EXPORT,line=O):
    s=(here/(src+".lean")).read_text(); head,sep,tail=s.partition("def main : IO Unit := do\n"); assert sep,src
    (out/(name+".lean")).write_text(head+decl.replace("{0}",sym)+"\n"+sep+line+tail)
D="divisors/orig"; F="l_divisorSum___fast"
add("refuse_fast",D,F)
add("refuse_fast_boxed",D,F+"___boxed")
add("refuse_fast_pair",D,F,PAIR,P)
add("refuse_fast_inline",D,F,INLINE,P)
add("nolink_fast_extern",D,F,ALONE,A)
add("refuse_specialised",D,"l_LeanNative_Rules_Divisors_twos___at___00divisorSum___fast_spec__0")
add("refuse_const","search/orig","l_solve___fast___boxed__const__1")
add("refuse_helper","buckets/orig","l_LeanNative_Rules_Buckets_carryUp")
add("refuse_once","buckets/orig","l_LeanNative_Rules_Buckets_zero___closed__0_once")
add("refuse_table","crc/orig","l_LeanNative_Rules_Crc_Fold_far___closed__0_value")
add("refuse_subarray","subarray/orig","l_solve___fast")
add("refuse_stages","stages/orig","l_solve___fast")
add("refuse_matmul","matmul/variant1_u64","l_mul___fast")
add("refuse_direct","packed/variant9_record","l_main___direct")
add("variant_direct_pair","packed/variant9_record","l_main___direct",PAIR,P)
add("nolink_direct_extern","packed/variant9_record","l_main___direct",ALONE,A)
add("refuse_packed","packed/variant9_record","l_mul___packed")
# the code of the search rule goes through LNIR, where the driver removes the stock C text of every function it replaces
S="search/orig"; G="l_solve___fast"; H="l_LeanNative_Rules_Search_blocks___at___00solve___fast_spec__1___redArg"
add("refuse_search_fast",S,G)
add("refuse_search_same_type",S,G,SAME,Q)
add("refuse_search_fast_pair",S,G,PAIR,P)
add("refuse_search_helper",S,H)
add("refuse_search_helper_pair",S,H,PAIR,P)
add("nolink_search_extern",S,G,ALONE,A)
add("variant_other_name",D,"l_divisorSum___slow",PAIR,P)
