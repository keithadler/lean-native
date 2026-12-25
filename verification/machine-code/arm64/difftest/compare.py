"""usage: compare.py qemu.txt model.txt cases.txt REPORT.tsv : per snippet, cases equal / different / error.
Stops with an error unless the three files hold the same cases, each once, and every row is exactly what cases.py or
Run.lean would print: numbers without leading zeros, an error text as one complete Python literal, a line end.
This finds cut, lost and mixed-up rows. It cannot find a complete case that was replaced by another valid one: run.sh
makes the three files in one go.
Exit code 1 if a case differs; a case that the model does not support counts as a model error."""
import ast, collections, re, sys
FIELDS = [('x', 448), ('nzcv/fpsr', 32), ('p', 64), ('z', 1024), ('mem', 2048), ('other mem', 6144 * 2)]  # hex digits
HEX = lambda n: f'[0-9a-f]{{{n}}}'
NUM = '(?:0|[1-9][0-9]*)'  # not \d, which also accepts the digits of other scripts
NAME = re.compile(rf'([!-"$-{{}}~][ -"$-{{}}~]*)#{NUM}')  # printable ASCII without # and |
CASE = re.compile(rf'({NUM})\|({NUM})\|((?:{HEX(8)})+)\|({HEX(16384)})')
MODEL = re.compile(r'\|'.join(HEX(n) for _, n in FIELDS))
MODEL_ERROR = re.compile(rf'(?:UNDECODABLE|EXCEPTION (?:(?! at )[^|])+ at) ({HEX(8)})|fuel|halted')
QEMU_ERROR = re.compile(rf'qemu(?:-native)? rc=(?:0|-?[1-9][0-9]*) (.+)')
def check(ok, message):
    if not ok: sys.exit(message)
def bytes_literal(s):
    """s is what Python prints for one bytes object"""
    try: v = ast.literal_eval(s)
    except (SyntaxError, ValueError): return False
    return isinstance(v, bytes) and repr(v) == s
def qemu_error(v): e = QEMU_ERROR.fullmatch(v); return bool(e) and bytes_literal(e[1])
def rows(p):
    d = {}
    for l in open(p, encoding='utf-8', newline='\n'):
        k, bar, v = l[:-1].partition('|')
        check(l[-1] == '\n' and bar, f'{p}: cut line {l[:60]!r}')
        check(NAME.fullmatch(k), f'{p}: malformed name {k[:60]!r}')
        check(k not in d, f'{p}: {k} twice')
        d[k] = v
    return d
q, m, c = rows(sys.argv[1]), rows(sys.argv[2]), rows(sys.argv[3])
check(c and q.keys() == m.keys() == c.keys(), f'not the same cases: {len(q)} answers, {len(m)} model, {len(c)} cases')
R, code, frame = collections.OrderedDict(), {}, set()
for k, v in q.items():
    n = k.rsplit('#', 1)[0]; r = R.setdefault(n, [0, 0, 0, '']); w = m[k]
    case = CASE.fullmatch(c[k])
    check(case, f'{k}: malformed case')
    start, stop, end = int(case[1]), int(case[2]), 0x400000 + len(case[3]) // 2
    # at least one instruction; cases.py puts the same code before and after every snippet
    check(0x400000 <= start < stop <= end and start % 4 == stop % 4 == 0, f'{k}: malformed interval')
    frame.add((start, end - stop))
    check(len(frame) == 1, f'{k}: the snippet starts or stops at another place than in the other cases')
    check(code.setdefault(n, case[3]) == case[3], f'{k}: other code than in the other cases of the snippet')
    check(re.fullmatch(HEX(16384), v) or qemu_error(v), f'{k}: malformed answer, {len(v)} characters')
    e = MODEL_ERROR.fullmatch(w)
    check(MODEL.fullmatch(w) or e, f'{k}: malformed model row, {len(w)} characters')
    if e and e[1]:  # the instruction it names must be one of the snippet
        check(bytes.fromhex(e[1])[::-1].hex() in re.findall(HEX(8), case[3][2 * (start - 0x400000):2 * (stop - 0x400000)]),
              f'{k}: the model row names an instruction that is not in the snippet')
    if v.startswith('qemu'): r[2] += 1; r[3] = v; continue
    if '|' not in w: r[2] += 1; r[3] = w; continue
    # the program's data block: x0..x27 at 0, flags at 240, p at 256, z at 512, memory window at 4096
    exp = [v[:448], v[480:512], v[512:576], v[1024:2048], v[8192:10240], v[2048:8192] + v[10240:]]
    got = w.split('|')
    bad = [f for (f, _), a, b in zip(FIELDS, exp, got, strict=True) if a != b]
    # no snippet may write there, so both must also equal the memory before the run
    if not exp[5] == got[5] == case[4][2048:8192] + case[4][10240:]: bad.append('memory that must not change')
    if bad: r[1] += 1; r[3] = 'differs in ' + ','.join(bad) + ' e.g. ' + k
    else: r[0] += 1
with open(sys.argv[4], 'w') as f:
    f.write('snippet\tequal\tdifferent\terror\tnote\n')
    for n, r in R.items(): f.write('\t'.join([n] + list(map(str, r))) + '\n')
print('snippets', len(R), 'all-equal', sum(r[1] + r[2] == 0 for r in R.values()), 'cases equal', sum(r[0] for r in R.values()))
for n, r in R.items():
    if r[1] or r[2]: print(n, r)
sys.exit(any(r[1] for r in R.values()))
