from pathlib import Path
import sys, tempfile
root = Path.cwd()
pack = root/'pack/step1-exit5'
sys.path.insert(0,str(pack/'suite/replace-gate'))
import suite as s
with tempfile.TemporaryDirectory() as temp:
    e=s.Env(sys.argv[1],pack/'gate/src',temp)
    d=s.hostile(e)
    def test(c):
        c.write_inputs()
        print(c.name,s.run_gate(root/'build/gate-command.sh',c,e,d,600),flush=True)
    for mode in ['control','Box.rec','Box.mk','opaque','lone','space','em-quoted','em-bare','long']:
        c=s.Case(e,mode)
        if mode in ['control','Box.rec','Box.mk']:
            c.simple(s.F_SUB+'inductive Box where\n  | mk\ndef user : Box := Box.mk\nnoncomputable def useRec (x : Box) : Nat := Box.rec (motive := fun _ => Nat) 0 x\n')
            if mode!='control':
                f=c.mods['F']; dest=c.dir/'new.olean'
                r=s.run([e.lean,'--run',Path(__file__).with_name('Flag.lean').resolve(),f,dest,mode]); print(r.stdout,r.stderr); r.check_returncode(); dest.replace(f)
        elif mode=='opaque':
            c.simple(s.F_SUB+'partial def h (n : Nat) : Nat := h n\ndef user := h 1\n')
        elif mode=='lone':
            c.simple(); c.mods['F']=c.mods['F'].rename(c.dir/'F.ir')
        else:
            name={'space':'«   »','em-quoted':'«x\u2003y»','em-bare':'«x\u2003y»','long':'a'*244}[mode]
            c.simple()
            if mode=='long':
                src=c.dir/(name+'.lean'); src.write_text('def extra := 0\n')
                r=s.run([e.lean,'--root='+str(c.dir),src,'-o',c.dir/'short.olean']); print(r.stdout,r.stderr); r.check_returncode()
                c.mods[name]=(c.dir/'short.olean').rename(c.dir/(name+'.olean'))
                print('entries', [p.name for p in c.dir.iterdir()])
            else: c.lean(name,'def extra := 0\n')
            if mode=='em-bare': c.mods[name[1:-1]]=c.mods.pop(name)
        test(c)
