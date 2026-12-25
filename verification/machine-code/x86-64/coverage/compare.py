"""compare.py NATIVE MODEL: exit 1 unless both files have exactly the rows that gen.py tests, in order, the states agree,
and every flag that the instruction defines agrees in every state. Also lists the rows whose undefined flags differ."""
import re
import sys
from gen import STATES, tests

CF, PF, AF, ZF, SF, OF = 0x1, 0x4, 0x10, 0x40, 0x80, 0x800
UNDEFINED = [  # Intel SDM volume 2, "Flags Affected"; the shifts and rotates of the list have a count above 1
    (r'bzhi ', AF | PF), (r'ro[lr][lq] ', OF), (r'div[lq] ', CF | PF | AF | ZF | SF | OF),
    (r'i?mul[lq] ', PF | AF | ZF | SF), (r'(xor|or|and|test)[lq] ', AF), (r'(sh[lr]|sar)[lq] ', AF | OF),
    (r'tzcntq ', PF | AF | SF | OF)]


def undefined(t):
    return next((m for p, m in UNDEFINED if re.match(p, t)), 0)


def read(path):
    rows = [l.split('\t') for l in open(path).read().splitlines()]
    if [r[0] for r in rows] != [t for _, _, t in tests]:
        sys.exit(f'{path}: not the rows of gen.py')
    for r in rows:
        if not (len(r) == 3 and re.fullmatch('[0-9a-f]{16}', r[1]) and re.fullmatch('[0-9a-f]{%d}' % (3 * STATES), r[2])):
            sys.exit(f'{path}: malformed row {r}')
    return rows


bad = loose = 0
for (t, h, f), (_, h2, f2) in zip(read(sys.argv[1]), read(sys.argv[2])):
    diff = 0
    for i in range(0, len(f), 3):
        diff |= int(f[i:i + 3], 16) ^ int(f2[i:i + 3], 16)
    if h != h2 or diff & ~undefined(t):
        bad += 1
        print(f'DIFFERENT\t{t}\tstate {"differs" if h != h2 else "equal"}\tdefined flags {diff & ~undefined(t):03x}')
    elif diff:
        loose += 1
        print(f'undefined flags only\t{t}\t{diff:03x}')
print(f'{len(tests)} instructions, {STATES} states each: {bad} different, {loose} differ in undefined flags only')
sys.exit(bad != 0)
