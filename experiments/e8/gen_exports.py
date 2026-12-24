"""gen_exports.py: write exports/. Every program of both lanes that is rewritten or changed in place, with each changed
function exported under a C name of its own. An exported function must stay under its mangled name for LNIR's calls and under
the C name for others: viaC* programs call it by the C name as well. The list says which functions the rules change."""
import pathlib,re
here=pathlib.Path(__file__).resolve().parent; out=here/"exports"; out.mkdir(exist_ok=True)
L="""e7/buckets orig variant1 variant2 variant3_large: solve
e7/crc orig variant1_ieee variant2_even_polynomial variant3_two: crc
e7/crc variant4_start: crcFrom
e7/crc variant5_task: crc0
e7/divisors orig variant3_stored variant4_sorry_elsewhere: divisorSum
e7/divisors variant1: blend
e7/divisors variant2: tally
e7/matmul variant1_u64 variant2_nat variant3_start_capacity variant4_float variant5_panic variant6_same: mul
e7/packed boxed10_ref boxed11_returned boxed12_panic boxed1_size boxed4_wide boxed6_recursive boxed9_pair variant1_signed variant2_let variant3_two variant4_builders variant5_io variant7_task variant8_alias: pipeline
e7/packed boxed15_record_ref boxed18_record_returned variant9_record variant10_record_panic variant11_record_task variant12_signed_result: mul
e7/packed variant6_blocks: digest
e7/search orig variant1 variant2: solve
e7/stages orig variant1 variant2: solve
e7/subarray orig variant1 variant2: solve
e8/trees inplace1_once inplace2_mixed: step
e8/trees variant1_ternary: run turn
e8/trees variant2_mixed: one
e8/trees variant3_identity variant4_odd: run step
e8/trees variant5_param: Tree.flip Tree.grow
e8/trees variant6_list: adv run"""
def export(s,f):
    c="user_"+f.replace(".","_"); r=re.compile(r"^(@\[(?P<a>[^\]]*)\] ?)?(?P<d>(partial )?def "+re.escape(f)+r"\b)",re.M)
    t,n=r.subn(lambda m:f"@[export {c}{', '+m['a'] if m['a'] else ''}] {m['d']}",s); assert n==1,(f,n); return t
for l in L.split("\n"):
    head,fs=l.split(": "); d,*ps=head.split()
    for p in ps:
        s=(here.parent/d/(p+".lean")).read_text()
        for f in fs.split(): s=export(s,f)
        n=f"{d.split('/')[1]}_{p}"; (out/(f"{'inplace' if p.startswith('inplace') else 'variant'}_{n}.lean")).write_text(s)
# the tree is also changed through the C name, by callers that keep it and callers that do not
for p in "inplace1_once","inplace2_mixed":
    s=export((here/"trees"/(p+".lean")).read_text(),"step"); m="def main : IO Unit := do\n"; assert m in s; T=re.search(r"def step : (\w+)",s)[1]
    s=s.replace(m,"""instance : Inhabited Term := ⟨mk0 0⟩
@[extern "user_step"] opaque viaC (t : Term) : Term
@[noinline] def keptC (t : Term) : UInt64 × UInt64 × UInt64 := let r := viaC t; (digest 7 [t], digest 7 [r], digest 7 [step r, t])
""".replace("Term",T)+m+"""  for d in [0:13] do for s in [1:6] do
    IO.println s!"viaC {digest 7 [viaC (full d (rng (s * 31 + d).toUInt64))]} {keptC (shared d (rng (s * 37 + d).toUInt64))}"
""")
    (out/f"inplace_viaC_{p}.lean").write_text(s)
