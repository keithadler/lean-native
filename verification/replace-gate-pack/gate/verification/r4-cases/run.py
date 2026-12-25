import hashlib,os,shutil,subprocess as sp,sys
from pathlib import Path
tc,F,H=map(Path,sys.argv[1:4]); builds=[Path(x) for x in sys.argv[4:]]
env=dict(os.environ,LEAN_PATH=f'{builds[0]}:{F}',LEAN_ABORT_ON_PANIC='1')
lean=tc/'bin/lean'
def L(*a): sp.run([lean,*map(str,a)],check=True,env=env,cwd=F)
for m in ['Checks','Block','Nest','Use']: L('-o',f'{m}.olean',f'{m}.lean')
def trim(i,o,*d): L('--run',H/'Trim.lean',f'{i}.olean',F/o/f'{i}.olean',*d)
cuts={'block_full':('Block',[],0),'block_norec':('Block',['ReviewToken.rec'],1),
 'nest_full':('Nest',[],0),'nest_norec':('Nest',['NTree.rec'],1),'nest_norec2':('Nest',['NLeaf.rec'],1),
 'nest_norec_1':('Nest',['NTree.rec_1'],1),'nest_norec_last':('Nest',['NTree.rec_2'],1)}
for o,(m,d,_) in cuts.items(): (F/o).mkdir(exist_ok=True); trim(m,o,*d)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
root=tc/'lib/lean'
base=sorted(p for t in ['Init','Std'] for p in [*root.glob(t+'.olean*'),*(root/t).rglob('*.olean*')] if p.is_file())
lines=''.join(f'{sha(p)}\tT\t{p.relative_to(root)}\n' for p in base)
for b in builds:
    print('==',b)
    k=b/'LeanNative/Roadmap/Replace/Kernel.olean'
    good=lines+f'{sha(k)}\tL\t{k.relative_to(b)}\n'
    def run(name,want,rows,extra='',thm='width',code='KERNEL'):
        mf=F/'m.tsv'; mf.write_text(good+extra); t=F/'t.tsv'
        t.write_text(''.join(f'{m}\t{p}\t{sha(p)}\n' for m,p in rows))
        r=sp.run(['/bin/bash',b/'gate-command.sh','--toolchain',tc,'--lib',b,'--manifest',mf,'--table',t,'--fn','topWord','--thm',thm],capture_output=True,text=True,env=env)
        got=r.returncode; ok=got==want and (got!=1 or r.stdout.startswith(f'REFUSED {code} '))
        print('ok  ' if ok else 'BAD ',name,'want',want,'got',got,r.stdout.strip()[:110],r.stderr.strip()[:200],flush=True)
    c=('Checks',F/'Checks.olean')
    for o,(m,_,w) in cuts.items(): run(o,w,[c,(m,F/o/f'{m}.olean')])
    d=sha(k)
    run('manifest_absolute',2,[c],f'{d}\tL\t{k}\n')
    run('manifest_empty_path',2,[c],f'{d}\tL\t\n')
    run('manifest_other_relative',0,[c],f'{d}\tL\tOther/File.olean\n')
    # A4.5: the theorem itself uses the recursor that the table lacks; the first step that refuses answers.
    use=('Use',F/'Use.olean')
    run('used_full',0,[c,('Block',F/'block_full/Block.olean'),use],thm='useRec')
    run('used_norec',1,[c,('Block',F/'block_norec/Block.olean'),use],thm='useRec',code='MISSING')
    # A4.3: the table names one part, another part lies beside it.
    for s in ['.olean.server','.olean.private','.ir','.ir.sig']:
        d=F/('part'+s); d.mkdir(exist_ok=True); (d/'Checks.olean').unlink(missing_ok=True); n=d/('Checks'+s); shutil.copy(F/'Checks.olean',n)
        run('part_alone'+s,0,[('Checks',n)])
        shutil.copy(F/'Checks.olean',d/'Checks.olean'); run('part_beside'+s,1,[('Checks',n)],code='PARTS')
