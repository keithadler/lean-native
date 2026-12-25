"""usage: compare.py qemu.txt model.txt REPORT.tsv : per snippet, cases equal / different / model error"""
import sys, collections
q = dict(l.rstrip('\n').split('|', 1) for l in open(sys.argv[1])); m = dict(l.rstrip('\n').split('|', 1) for l in open(sys.argv[2]))
R = collections.OrderedDict()
for k, v in q.items():
    n = k.rsplit('#', 1)[0]; r = R.setdefault(n, [0, 0, 0, '']); w = m.get(k, 'missing')
    if v.startswith('qemu'): r[2] += 1; r[3] = v; continue
    if '|' not in w: r[2] += 1; r[3] = w; continue
    exp = [v[:448], v[480:512], v[512:576], v[1024:2048], v[8192:10240]]
    bad = [f for f, a, b in zip(['x', 'nzcv/fpsr', 'p', 'z', 'mem'], exp, w.split('|')) if a != b]
    if bad: r[1] += 1; r[3] = 'differs in ' + ','.join(bad) + ' e.g. ' + k
    else: r[0] += 1
with open(sys.argv[3], 'w') as f:
    f.write('snippet\tequal\tdifferent\terror\tnote\n')
    for n, r in R.items(): f.write('\t'.join([n] + list(map(str, r))) + '\n')
print('snippets', len(R), 'all-equal', sum(r[1] + r[2] == 0 for r in R.values()), 'cases equal', sum(r[0] for r in R.values()))
for n, r in R.items():
    if r[1] or r[2]: print(n, r)
