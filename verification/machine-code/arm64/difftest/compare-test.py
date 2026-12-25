"""usage: compare-test.py [LEAN OLEANS] : damage a small valid input in many ways; compare.py must notice each one.
With LEAN and OLEANS (as for run.sh), Run.lean must also refuse every damaged cases.txt whose damage shows in one row."""
import os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
rnd = random.Random(1)
hexes = lambda n: ''.join(rnd.choice('0123456789abcdef') for _ in range(n))
flip = lambda s, i: s[:i] + ('1' if s[i] == '0' else '0') + s[i + 1:]
def model(v): return '|'.join([v[:448], v[480:512], v[512:576], v[1024:2048], v[8192:10240], v[2048:8192] + v[10240:]])
C, Q, M = {}, {}, {}
code = {'a': hexes(48), 'b': hexes(64)}  # one instruction before the snippet, one after it
for k in 'a#0', 'a#1', 'b#0':
    d = hexes(16384); v = hexes(2048) + d[2048:8192] + hexes(2048) + d[10240:]
    C[k], Q[k], M[k] = f'4194308|{4194300 + len(code[k[0]]) // 2}|{code[k[0]]}|{d}', v, model(v)
def write(p, x):
    """x is a dict, a list of lines or the whole text"""
    if isinstance(x, dict): x = [f'{k}|{v}' for k, v in x.items()]
    open(p, 'w', encoding='utf-8', newline='').write(x if isinstance(x, str) else ''.join(l + '\n' for l in x))
def run(c, q, m):
    """exit code and report"""
    with tempfile.TemporaryDirectory() as t:
        for n, x in ('q', q), ('m', m), ('c', c):
            write(f'{t}/{n}', x)
        p = subprocess.run([sys.executable, '-I', f'{HERE}/compare.py', f'{t}/q', f'{t}/m', f'{t}/c', f'{t}/r'], capture_output=True, text=True)
        return p.returncode, open(f'{t}/r').read() if os.path.exists(f'{t}/r') else ''
lines = lambda x: [f'{k}|{v}' for k, v in x.items()]
put = lambda x, v: {**x, 'a#0': v}
drop = lambda x: {k: v for k, v in x.items() if k != 'a#0'}
c, q, m = C['a#0'], Q['a#0'], M['a#0']
bad = {}
for n, i in ('cases', 0), ('qemu', 1), ('model', 2):
    def with_(x, i=i): f = [C, Q, M]; f[i] = x; return f
    X = [C, Q, M][i]; v = X['a#0']
    bad |= {f'{n}: row deleted': with_(drop(X)), f'{n}: row twice': with_(lines(X) + lines(X)[:1]), f'{n}: empty file': with_({}),
            f'{n}: extra row': with_({**X, 'c#0': v}), f'{n}: last digit cut': with_(put(X, v[:-1])), f'{n}: digit added': with_(put(X, v + '0')),
            f'{n}: not hex': with_(put(X, v[:-1] + 'g')), f'{n}: payload empty': with_(put(X, '')), f'{n}: line cut': with_(put(X, v[:300]))}
bad['cases: 2048 digits cut'] = [put(C, c[:-2048]), Q, M]
bad['cases: code cut'] = [put(C, c.replace('|' + c.split('|')[2] + '|', '|' + c.split('|')[2][:-1] + '|')), Q, M]
for n, a, b in ('end before start', 4194312, 4194308), ('no instruction', 4194308, 4194308), ('unaligned', 4194305, 4194305), \
        ('unaligned end', 4194308, 4194314), ('starts early', 4194304, 4194312), ('stops early', 4194308, 4194316), ('beyond the code', 4194308, 4194332):
    bad[f'cases: interval, {n}'] = [put(C, f'{a}|{b}|' + c.split('|', 2)[2]), Q, M]
bad['cases: other code'] = [put(C, c.replace('|' + code['a'], '|' + flip(code['a'], 9))), Q, M]
for n in '', '#0', 'a', 'a#', 'a#x', 'a#00', 'a#\uff10', ' #0', '\u0430#0', 'a#0#0':
    bad[f'all files: name {n!r}'] = [{n if k == 'a#0' else k: v for k, v in x.items()} for x in (C, Q, M)]
for i in 0, 1:  # numbers that int() reads although nobody prints them
    t = c.split('|'); n = t[i]
    for w in n.replace('4', '\uff14', 1), '0' + n, '+' + n, ' ' + n, n[0] + '_' + n[1:]:
        bad[f'cases: number {i} written {w!r}'] = [put(C, '|'.join(t[:i] + [w] + t[i + 1:])), Q, M]
word = bytes.fromhex(code['a'][8:16])[::-1].hex()  # the instruction of snippet a
QE, ME = ["qemu rc=1 b'abc\"'", 'qemu-native rc=-4 b"it\'s"', "qemu rc=0 b''"], [f'UNDECODABLE {word}', f'EXCEPTION not \u2014 modelled at {word}', 'fuel', 'halted']
for e in QE:
    bad |= {f'qemu: {e} cut to {i}': [C, put(Q, e[:i]), M] for i in range(len(e))}
    bad |= {f'qemu: {e} then {w!r}': [C, put(Q, e + w), M] for w in (' ', "'", '\r', e, "b''", 'a#1|' + Q['a#1'])}
for e in ME:
    bad |= {f'model: {e} cut to {i}': [C, Q, put(M, e[:i])] for i in range(len(e))}
    bad |= {f'model: {e} then {w!r}': [C, Q, put(M, e + w)] for w in (' ', '0', '\r', e, 'a#1|' + M['a#1'], 'b#0|' + e)}
bad['model: names an instruction of another snippet'] = [C, Q, put(M, 'UNDECODABLE ' + bytes.fromhex(code['b'][8:16])[::-1].hex())]
for i, n in enumerate(['cases', 'qemu', 'model']):
    f = [C, Q, M]; f[i] = lines(f[i]); f[i][-1] += '\r'; bad[f'{n}: carriage return'] = f
    f = [C, Q, M]; f[i] = '\n'.join(lines(f[i])); bad[f'{n}: no line end at the end'] = f
    f = [C, Q, M]; f[i] = '\n' + '\n'.join(lines(f[i])) + '\n'; bad[f'{n}: empty line'] = f
bad['qemu: only the word qemu'] = [C, put(Q, 'qemu'), M]
f = m.split('|')
bad['model: cut after the registers'] = [C, Q, put(M, f[0])]
bad['model: unknown error text'] = [C, Q, put(M, 'error')]
for i in range(6):
    bad[f'model: field {i} removed'] = [C, Q, put(M, '|'.join(f[:i] + f[i + 1:]))]
    bad[f'model: field {i} differs'] = [C, Q, put(M, '|'.join(f[:i] + [flip(f[i], 0)] + f[i + 1:]))]
for i in 2048, 8191, 10240, 16383:
    w = flip(q, i); bad[f'both wrote the same value outside the window, digit {i}'] = [C, put(Q, w), put(M, model(w))]
failed = [n for n, x in bad.items() if run(*x)[0] == 0]
ok = [run(C, Q, M), run(C, dict(reversed(Q.items())), M)]
if [r[0] for r in ok] != [0, 0]: failed.append('valid input refused')
for x in [(C, put(Q, e), M) for e in QE] + [(C, Q, put(M, e)) for e in ME]:
    e = run(*x)
    if e[0] != 0 or 'a\t1\t0\t1\t' not in e[1]: failed.append('valid error row refused or miscounted')
print(f'{len(bad)} damaged inputs, not noticed by compare.py: {failed or "none"}')
if len(sys.argv) > 1:
    # only the comparison of rows or files shows these
    other = ['row deleted', 'row twice', 'empty file', 'extra row', 'starts early', 'stops early', 'other code']
    def model_rc(c):
        with tempfile.TemporaryDirectory() as t:
            write(f'{t}/c', c)
            p = subprocess.run([sys.argv[1], '--run', f'{HERE}/Run.lean', f'{t}/c'], env={**os.environ, 'LEAN_PATH': sys.argv[2]}, capture_output=True, text=True)
            return p.returncode, p.stdout.count('\n'), p.stderr
    cs = {n: x[0] for n, x in bad.items() if x[0] is not C and not any(o in n for o in other)}
    res = {n: model_rc(x) for n, x in cs.items()}
    missed = [n for n, r in res.items() if r[0] == 0 or not ('malformed case' in r[2] or 'line is cut' in r[2])]
    v = model_rc(C)
    if v[:2] != (0, 3): missed.append(f'valid input refused: {v}')
    print(f'{len(cs)} damaged cases.txt, not refused by Run.lean: {missed or "none"}'); failed += missed
sys.exit(bool(failed))
