s=open('gen.py').read()
s=s.replace(" and $0x8d5,%r9",""" and ${M(t)},%r9""")
s=s.replace("a=['.text']","""a=['.text']
def M(t):
    m=0x8d5
    if '(%r8,%rax' in t or '(%rdi,%rcx' in t or '0(%rax' in t: m&=~0x10
    for p,k in (('bzhi',~0x14),('rol',~0x800),('div',0),('mulq',0x801),('imul',0x801),('xorl',~0x10),('test',~0x10),('andq',~0x10),('shrq',~0x810),('tzcnt',0x41)):
        if t.startswith(p): m&=k
    return m""")
s=s.replace("'t.s'","'tm.s'").replace("'m.c'","'mm.c'")
open('genm.py','w').write(s)
