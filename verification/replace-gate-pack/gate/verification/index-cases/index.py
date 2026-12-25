"""Cases for A8.1. index.py <toolchain> <pack> <gate command> <Index.lean>. Own cases, not independent evidence."""
import os, sys, tempfile
from pathlib import Path
tc, pack, cmd, plant = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), Path(sys.argv[4]).resolve()
sys.path.insert(0, str(pack/'suite/replace-gate'))
import suite as s
SRC = s.F_SUB + 'def other (a b : UInt64) : UInt64 := b - a\ninductive Box where\n  | mk (n : Nat)\n'
WANT = dict(plain='ACCEPTED', keep='ACCEPTED', none='IMPORT', value='IMPORT', missing='IMPORT', extra='IMPORT', swapped='IMPORT',
            order='IMPORT', twice='IMPORT', leafkey='IMPORT', aux='IMPORT', auxnone='IMPORT', hash='IMPORT')
bad = 0
with tempfile.TemporaryDirectory() as temp:
    e = s.Env(tc, pack/'gate/src', temp); d = s.hostile(e)
    for mode, want in WANT.items():
        c = s.Case(e, 'index_' + mode); c.simple(SRC)
        f = c.mods['F']
        if mode != 'plain':
            new = c.dir/'new.olean'
            r = s.run([e.lean, '--run', plant, f, new, mode, 'F']); assert r.returncode == 0 and new.exists(), r.stdout + r.stderr
            new.replace(f)
        c.write_inputs()
        rc, out, err = s.run_gate(cmd, c, e, d, 600)
        got = 'ACCEPTED' if rc == 0 and out.startswith('ACCEPTED') else out.split()[1] if rc == 1 else f'rc{rc}'
        # What an ordinary import of the same file computes for f 5 3 (2 by the arrays).
        u = c.dir/'u.lean'; u.write_text('import F\n#reduce (f 5 3).toNat\n')
        r = s.run([e.lean, u], env={**os.environ, 'LEAN_PATH': str(f.parent)})
        bad += got != want
        print('ok  ' if got == want else 'BAD ', 'index_' + mode, 'want', want, 'got', got, '| import says', (r.stdout + r.stderr).strip().replace('\n', ' ')[:110], '|', out.strip()[:120], flush=True)
print('bad', bad); sys.exit(bad != 0)
