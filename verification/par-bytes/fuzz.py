#!/usr/bin/env python3
"""Random folds over a byte array: whatever the compiler decides, the values are those of stock Lean, also with refused
starts. Usage: fuzz.py [count] [seed] [path of lean-native] [workdir]. Needs lean (elan), cc."""
import collections, concurrent.futures, json, os, random, shutil, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
COUNT = int(sys.argv[1]) if len(sys.argv) > 1 else 200
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
CC = Path(sys.argv[3] if len(sys.argv) > 3 else ROOT / ".lake/build/bin/lean-native").resolve()
WORK = Path(sys.argv[4] if len(sys.argv) > 4 else "/tmp/par-fuzz").resolve()
shutil.rmtree(WORK, ignore_errors=True); WORK.mkdir(parents=True)
shutil.copy(ROOT / "lean-toolchain", WORK)
ENV = dict(os.environ, LEAN_NATIVE_TELEMETRY="off")
def run(cmd, env={}):
    return subprocess.run([str(c) for c in cmd], cwd=WORK, env={**ENV, **env}, capture_output=True, text=True)
subprocess.run(["cc", "-O2", "-shared", "-fPIC", HERE / "refuse.c", "-o", WORK / "refuse.so", "-ldl"], check=True)
r0 = random.Random(SEED)
FILES = []
for n in (0, 1, 300, 65535, 65536, 65549, 131072 + 77, 262144 + 1001):
    for tag, b in (("ff", b"\xff" * n), ("rnd", r0.randbytes(n))):
        (WORK / f"{tag}{n}").write_bytes(b); FILES.append(f"{tag}{n}")

def lit(r, w):
    return r.choice([r.randrange(8), r.randrange(256), r.randrange(1 << min(w, 16)), r.randrange(1 << w), (1 << w) - 1])
def tree(r, w, leaves, depth):
    """A random word expression; `leaves` are texts of width w."""
    if depth == 0 or r.random() < 0.2:
        return r.choice(leaves) if r.random() < 0.7 else f"({lit(r, w)} : UInt{w})"
    op = r.choice("+ + - * / % &&& ||| ^^^ <<< >>>".split())
    a = tree(r, w, leaves, depth - 1)
    if op in ("<<<", ">>>"): return f"({a} {op} ({r.randrange(w)} : UInt{w}))"
    if op in "/%": return f"({a} {op} ({max(1, lit(r, w))} : UInt{w}))"
    return f"({a} {op} {tree(r, w, leaves, depth - 1)})"
def conv(v, a, b): return v if a == b else f"{v}.toUInt{b}"

def program(r):
    k = r.choice([1, 2, 2, 2, 3])
    ws = [r.choice([32, 32, 64])] * k if r.random() < 0.8 else [r.choice([32, 64]) for _ in range(k)]
    m = r.choice([65521, 65521, r.randrange(2, 300), r.randrange(2, 1 << 16), r.randrange(2, 1 << 21), 1 << r.randrange(1, 32),
                  r.randrange(1 << 31, 1 << 32), 4294967291])
    wrap = r.random() < 0.12 and set(ws) == {32}
    if wrap: m = 1 << 32
    small = m < (1 << 24)
    steps = []
    for i, w in enumerate(ws):
        s = [conv("abc"[j], ws[j], w) for j in range(k)]
        terms = [s[i]]
        if r.random() < 0.1: terms[0] = f"({r.randrange(2, 9)} : UInt{w}) * {s[i]}"          # mostly without a law
        for j in range(k):
            if j != i and (j < i and r.random() < (0.8 if k == 2 or i == 1 else 0.6) or r.random() < 0.05):
                c = r.choice([1, 1, 2, r.randrange(1, 40), m - 1])
                terms.append(s[j] if c == 1 else f"({c} : UInt{w}) * {s[j]}")
        x = r.choice([f"x.toUInt{w}", f"x.toUInt{w}", tree(r, w, [f"x.toUInt{w}"], 2),
                      f"({tree(r, 8, ['x'], 2)}).toUInt{w}", f"({tree(r, w, [f'x.toUInt{w}'], 3)}) % ({r.randrange(1, 1 << 16)} : UInt{w})"])
        if r.random() < 0.9: terms.append(x)
        if r.random() < 0.3: terms.append(f"({r.randrange(1 << (16 if small else 31))} : UInt{w})")
        r.shuffle(terms)
        e = " + ".join(terms)
        if r.random() < 0.04: e = tree(r, w, s + [f"x.toUInt{w}"], 3)            # anything
        steps.append(f"({e})" if wrap else f"({e}) % ({m} : UInt{w})")
    seeds = [str(r.randrange(min(m, 1 << w)) if r.random() < 0.97 else lit(r, w)) for w in ws]
    fw = r.choice(ws)
    fin = tree(r, fw, [conv("abc"[j], ws[j], fw) for j in range(k)], 3)
    if r.random() < 0.5: fin = " ^^^ ".join([fin] + [f"({conv('abc'[j], ws[j], fw)} <<< ({5 * j} : UInt{fw}))" for j in range(k)])
    if k == 1:
        body = f"  let a := d.foldl (fun (a : UInt{ws[0]}) x => {steps[0]}) {seeds[0]}\n"
    else:
        pat = ", ".join("abc"[:k]); ty = " × ".join(f"UInt{w}" for w in ws)
        body = f"  let ({pat}) := d.foldl (fun (({pat}) : {ty}) x => ({', '.join(steps)})) ({', '.join(seeds)})\n"
    return (f"@[noinline] def f (d : ByteArray) : UInt{fw} :=\n{body}  {fin}\n\n"
            "def main (args : List String) : IO Unit := do\n  for path in args do\n    IO.println (f (← IO.FS.readBinFile path))\n")

def one(i):
    r = random.Random(SEED * 1000003 + i)
    n = f"z{i}"; src = program(r); (WORK / f"{n}.lean").write_text(src)
    c = run(["lean", "-c", f"{n}.c", f"{n}.lean"])
    if c.returncode: return i, "invalid", c.stdout[:200]
    c = run(["leanc", "-O2", "-DNDEBUG", f"{n}.c", "-o", f"{n}.stock"])
    if c.returncode: return i, "invalid", c.stderr[:300]
    want = run([WORK / f"{n}.stock", *FILES])
    if want.returncode or len(want.stdout.split()) != len(FILES): return i, "invalid", want.stderr[:300]
    W = r.randrange(2, 17); exe = WORK / f"{n}.exe"
    c = run([CC, "build-exe", f"{n}.lean", "--backend=hybrid", "--enable-dataflow", "--lto=off", f"--dataflow-workers={W}",
             f"--backend-receipt={n}.json", "-o", exe], {"LEAN_NATIVE_CACHE_DIR": str(WORK / f"cache{i % 8}")})
    if c.returncode: return i, "BUILD", (c.stdout + c.stderr)[-600:]
    rec = json.loads((WORK / f"{n}.json").read_text())
    kind = "parallel" if rec["dataflow_parallel"] else str(rec.get("dataflow_parallel_refused"))
    for mask in (0, r.randrange(1 << W), (1 << W) - 1):
        got = run([exe, *FILES], {"LD_PRELOAD": str(WORK / "refuse.so"), "REFUSE": str(mask)})
        if got.stdout != want.stdout or got.returncode:
            return i, "WRONG", f"W={W} mask={mask:x} {kind} " + str([z for z in zip(FILES, got.stdout.split(), want.stdout.split()) if z[1] != z[2]][:3])
        if kind == "parallel" and "starts=0 " in got.stderr and mask != (1 << W) - 1: return i, "NOTHREAD", got.stderr[:200]
    for p in (exe, WORK / f"{n}.stock"): p.unlink()
    return i, kind, ""

tally = collections.Counter()
with concurrent.futures.ThreadPoolExecutor(8) as ex:
    for i, kind, info in ex.map(one, range(COUNT)):
        tally[kind] += 1
        if kind in ("WRONG", "BUILD", "NOTHREAD", "invalid"): print(f"z{i}: {kind} {info}", flush=True)
print(f"random folds, seed {SEED}:", dict(tally))
wrong = sum(tally[k] for k in ("WRONG", "BUILD", "NOTHREAD"))
print("par-fuzz:", "PASS" if not wrong else f"FAIL {wrong}")
sys.exit(bool(wrong))
