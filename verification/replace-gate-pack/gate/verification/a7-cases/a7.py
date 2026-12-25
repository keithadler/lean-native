"""Own cases for A7.4 to A7.7. a7.py <toolchain> <pack> <gate command> <Flag.lean>; not independent evidence."""
import os, sys, tempfile
from pathlib import Path
tc, pack, cmd, flag = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), Path(sys.argv[4]).resolve()
sys.path.insert(0, str(pack/'suite/replace-gate'))
import suite as s
bad = 0
BOX = 'inductive Box where\n  | mk (n : Nat)\n'
ROSE = 'inductive Rose where\n  | node (xs : List Rose)\n'
with tempfile.TemporaryDirectory() as temp:
    e = s.Env(tc, pack/'gate/src', temp); d = s.hostile(e)
    def go(name, want, build):
        global bad
        c = s.Case(e, name); build(c); c.write_inputs()
        rc, out, err = s.run_gate(cmd, c, e, d, 600)
        got = 'ACCEPTED' if rc == 0 and out.startswith('ACCEPTED') else out.split()[1] if rc == 1 else f'rc{rc}'
        bad += got != want
        print('ok  ' if got == want else 'BAD ', name, 'want', want, 'got', got, out.strip()[:110], err.strip()[:90], flush=True)
    def marked(src, target):
        def b(c):
            c.simple(s.F_SUB + src)
            f, dest = c.mods['F'], c.dir/'new.olean'
            r = s.run([e.lean, '--run', flag, f, dest, target]); assert dest.exists(), r.stdout + r.stderr
            dest.replace(f)
        return b
    go('block_plain', 'ACCEPTED', lambda c: c.simple(s.F_SUB + BOX + ROSE))
    go('unmentioned_unsafe_rec', 'KERNEL', marked(BOX, 'Box.rec'))
    go('unmentioned_unsafe_ctor', 'KERNEL', marked(BOX, 'Box.mk'))
    go('unsafe_nested_rec_1', 'KERNEL', marked(ROSE, 'Rose.rec_1'))
    go('unsafe_block', 'ACCEPTED', lambda c: c.simple(s.F_SUB + 'unsafe inductive Odd where\n  | mk (f : Odd → Nat)\n'))
    def longname(n, sibling=False, deep=False):
        def b(c):
            c.simple(); name = 'a'*n
            src = c.dir/'x.lean'; src.write_text('def extra := 0\n')
            if deep:
                # The path of the file is just short enough, the one of its part is not.
                cur = os.open(c.dir, os.O_RDONLY); path = str(c.dir); rest = 4095 - len(path) - len('/' + name + '.olean')
                while rest > 0:
                    k = min(200, rest - 1) if rest - 201 != 1 else 199
                    os.mkdir('d'*k, dir_fd=cur); nxt = os.open('d'*k, os.O_RDONLY, dir_fd=cur); os.close(cur); cur = nxt
                    path += '/' + 'd'*k; rest -= k + 1
            else: cur = os.open(c.dir, os.O_RDONLY); path = str(c.dir)
            old = c.dir/'x.olean'
            r = s.run([e.lean, '--root=' + str(c.dir), src, '-o', old])
            # Built under its own name, so that the header is right.
            src2 = c.dir/(name + '.lean')
            src.rename(src2); r = s.run([e.lean, '--root=' + str(c.dir), src2, '-o', old]); assert old.exists(), r.stderr
            os.rename(old, name + '.olean', dst_dir_fd=cur)
            if sibling: os.close(os.open(name + '.olean.server', os.O_CREAT | os.O_WRONLY, dir_fd=cur))
            os.close(cur); c.mods[name] = Path(path + '/' + name + '.olean')
            if deep: assert len(str(c.mods[name])) in (4094, 4095), len(str(c.mods[name]))
        return b
    go('name_242_no_sibling', 'ACCEPTED', longname(242))
    go('name_242_sibling', 'PARTS', longname(242, True))
    go('name_244_no_sibling', 'ACCEPTED', longname(244))
    go('path_too_long_no_sibling', 'ACCEPTED', longname(20, deep=True))
    go('path_too_long_sibling', 'PARTS', longname(20, True, True))
print('bad', bad)
