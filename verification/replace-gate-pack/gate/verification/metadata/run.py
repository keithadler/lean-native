# python3 run.py <toolchain> <folder with the .olean files made by mk.lean>. Current directory: a new folder with
# review/step1-exit4 (this pack) and build/gate-command.sh (gate/build.sh). mk.lean checks that metadata is present.
import sys, pathlib, tempfile, shutil
P = pathlib.Path.cwd(); pack=P/'review/step1-exit4'
sys.path.insert(0,str(pack/'suite/replace-gate'))
import suite as s
M=pathlib.Path(sys.argv[2])
with tempfile.TemporaryDirectory(dir=P) as tmp:
    env=s.Env(sys.argv[1],pack/'gate/src',tmp); decoy=s.hostile(env)
    for o in sorted(M.glob('*.olean')):
        c=s.Case(env,'h_'+o.stem); c.simple(); c.lean('Tree','')
        t=list(c.dir.rglob('Tree.olean')); assert len(t)==1,t
        t[0].unlink(); shutil.copy(o,t[0]); c.write_inputs()
        g=s.run_gate(P/'build/gate-command.sh',c,env,decoy,120); print(o.stem,g[0],str(g[1])[:120].strip(),str(g[2])[:200],flush=True)
        if 'Tree' not in (c.dir/'table.tsv').read_text(): print('  NOT IN TABLE')
