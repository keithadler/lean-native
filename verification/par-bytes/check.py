#!/usr/bin/env python3
"""Folds over a byte array on several threads: values against zlib, a Python oracle and stock Lean; refused starts;
variants that must become parallel; near misses and folds with effects that must stay sequential.
Usage: check.py [path of lean-native] [workdir]. Needs lean (elan), cc."""
import json, os, random, subprocess, sys, zlib, shutil
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CC = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / ".lake/build/bin/lean-native").resolve()
WORK = Path(sys.argv[2] if len(sys.argv) > 2 else "/tmp/par-bytes").resolve()
shutil.rmtree(WORK, ignore_errors=True); WORK.mkdir(parents=True)
shutil.copy(ROOT / "lean-toolchain", WORK)
ENV = dict(os.environ, LEAN_NATIVE_TELEMETRY="off", LEAN_NATIVE_CACHE_DIR=str(WORK / "cache"))
rnd = random.Random(20261225)
failures = []
def bad(s): failures.append(s); print("FAIL", s, flush=True)
def run(cmd, **k): return subprocess.run([str(c) for c in cmd], cwd=WORK, env={**ENV, **k.pop("env", {})}, capture_output=True, text=True, **k)

MAIN = """
def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (%s (← IO.FS.readBinFile path))
"""
def build(name, W, src=None):
    if src is not None: (WORK / f"{name}.lean").write_text(src)
    exe, rec = WORK / f"{name}.w{W}", WORK / f"{name}.w{W}.json"
    r = run([CC, "build-exe", f"{name}.lean", "--backend=hybrid", "--enable-dataflow", "--lto=off",
             f"--dataflow-workers={W}", f"--backend-receipt={rec}", "-o", exe])
    if r.returncode: sys.exit(f"build of {name} failed:\n{r.stdout}{r.stderr}")
    return exe, json.loads(rec.read_text())
def stock(name):
    c = WORK / f"{name}.c"
    r = run(["lean", "-c", c, f"{name}.lean"]); assert r.returncode == 0, r.stdout + r.stderr
    r = run(["leanc", "-O3", "-DNDEBUG", c, "-o", WORK / f"{name}.stock"]); assert r.returncode == 0, r.stderr
    return WORK / f"{name}.stock"
def out(exe, files, **env):
    r = run([exe, *files], env=env)
    return r.stdout.split() if r.returncode == 0 else [f"exit {r.returncode}"], r.stderr

run(["cc", "-O2", "-shared", "-fPIC", HERE / "refuse.c", "-o", WORK / "refuse.so", "-ldl"], check=True)
PRE = str(WORK / "refuse.so")
(WORK / "adler.lean").write_text((HERE / "adler.lean").read_text())

data = {}
def add(tag, b): p = WORK / tag; p.write_bytes(b); data[tag] = b
for n in [0, 1, 2, 3, 17, 5551, 5552, 5553, 65535, 65536, 65537, 65551, 99991, 1048575, 1 << 20, (1 << 20) + 13, (1 << 24) + 7]:
    add(f"zero{n}", bytes(n)); add(f"ff{n}", b"\xff" * n); add(f"rnd{n}", rnd.randbytes(n))
names = list(data)

# 1. the frozen program
want = [str(zlib.adler32(data[n])) for n in names]
got, _ = out(stock("adler"), names)
if got != want: bad("stock Lean differs from zlib")
for W in range(1, 17):
    exe, rec = build("adler", W)
    if W > 1 and (len(rec["dataflow_parallel"]) != 1 or rec["dataflow_parallel"][0]["workers"] != W): bad(f"W={W}: not parallel")
    got, _ = out(exe, names)
    for n, a, b in zip(names, got, want):
        if a != b: bad(f"W={W} {n}: {a}, zlib {b}")
    if len(got) != len(want): bad(f"W={W}: {got[:1]}")
    if W > 1:
        big = "rnd%d" % ((1 << 24) + 7)
        for mask in ([0, 1, 2, (1 << W) - 1, 1 << (W - 1)] + [rnd.randrange(1 << W) for _ in range(6)]):
            got, err = out(exe, [big], LD_PRELOAD=PRE, REFUSE=str(mask))
            k = bin(mask).count("1")
            if got != [str(zlib.adler32(data[big]))]: bad(f"W={W} refused mask {mask:x}: {got}")
            if f"starts={W - k} refused={k}" not in err: bad(f"W={W} refused mask {mask:x}: {err.strip()}")
        _, err = out(exe, ["rnd5553"], LD_PRELOAD=PRE)
        if "starts=0 " not in err: bad(f"W={W}: threads for 5553 bytes")
print(f"adler: {len(names)} files at W=1..16, refused starts at W=2..16", flush=True)

# 2. variants with a Python oracle
def fold(step, seed, fin):
    def f(b):
        s = seed
        for x in b: s = step(s, x)
        return str(fin(s))
    return f
M32 = 2 ** 32
P = 4294967291
VARIANTS = {
 "checks64": ("""def crunch (blob : ByteArray) : UInt64 :=
  let r := blob.foldl (fun (p : UInt64 × UInt64) c => ((p.1 + 3 * c.toUInt64 + 5) % 4294967291, (p.2 + 7 * p.1 + 1) % 4294967291)) (9, 11)
  r.2 ^^^ (r.1 * 4294967296)""", "crunch",
   fold(lambda s, x: ((s[0] + 3 * x + 5) % P, (s[1] + 7 * s[0] + 1) % P), (9, 11), lambda s: s[1] ^ (s[0] * M32 % 2 ** 64))),
 "squares": ("""def q (d : ByteArray) : UInt32 := d.foldl (fun acc b => (acc + b.toUInt32 * b.toUInt32) % 1000003) 17""", "q",
   fold(lambda s, x: (s + x * x) % 1000003, 17, lambda s: s)),
 "wrapping": ("""def fl (d : ByteArray) : UInt32 :=
  let (u, v) := d.foldl (init := ((0 : UInt32), (0 : UInt32))) fun (u, v) x => (u + x.toUInt32, v + (u + x.toUInt32))
  v ^^^ u""", "fl", fold(lambda s, x: ((s[0] + x) % M32, (s[1] + s[0] + x) % M32), (0, 0), lambda s: s[0] ^ s[1])),
 "three": ("""def base : UInt32 := 65521
def turn : UInt32 × UInt32 × UInt32 → UInt8 → UInt32 × UInt32 × UInt32
  | (a, b, c), x => ((a + x.toUInt32) % base, (b + a) % base, (c + 2 * a + (x &&& 15).toUInt32) % base)
def t3 (d : ByteArray) : UInt32 :=
  let (a, b, c) := d.foldl turn (1, 2, 3)
  a + 65536 * b - c""", "t3", fold(lambda s, x: ((s[0] + x) % 65521, (s[1] + s[0]) % 65521, (s[2] + 2 * s[0] + (x & 15)) % 65521),
   (1, 2, 3), lambda s: (s[0] + 65536 * s[1] - s[2]) % M32)),
 "xorfirst": ("""def h (d : ByteArray) : UInt32 :=
  let (a, b) := d.foldl (init := ((0 : UInt32), (5 : UInt32))) fun (a, b) x =>
    let y := (x ^^^ 0x5a).toUInt32 <<< 3
    ((a + (y ||| 1) / 3) % 8191, (y + a + b) % 8191)
  a <<< 13 ||| b""", "h", fold(lambda s, x: ((s[0] + ((((x ^ 0x5a) << 3) | 1) // 3)) % 8191, (((x ^ 0x5a) << 3) + s[0] + s[1]) % 8191), (0, 5),
   lambda s: (s[0] << 13 | s[1]) % M32)),
}
small = [n for n in names if len(data[n]) <= (1 << 20) + 13]
for name, (src, fn, oracle) in VARIANTS.items():
    text = "@[noinline] " + src if src.count("def ") == 1 else src
    want = [oracle(data[n]) for n in small]
    exes = [build(name, W, text + "\n" + MAIN % fn) for W in (2, 3, 7, 16)]
    got, _ = out(stock(name), small)
    if got != want: bad(f"{name}: stock and the oracle differ")
    for exe, rec in exes:
        if len(rec["dataflow_parallel"]) != 1: bad(f"{name}: not parallel ({rec.get('dataflow_parallel_refused')})")
        got, _ = out(exe, small)
        if got != want: bad(f"{name} {exe.name}: " + str([(n, a, b) for n, a, b in zip(small, got, want) if a != b][:3]))
        _, err = out(exe, ["rnd1048576"], LD_PRELOAD=PRE)
        if rec["dataflow_parallel"] and f"starts={rec['dataflow_parallel'][0]['workers']} " not in err: bad(f"{name}: {err}")
    print(f"variant {name}: {len(small)} files at W=2,3,7,16", flush=True)

# 3. near misses: sequential, with the reason named, and stock's value
def two(step, init="(1, 0)", ty="UInt32 × UInt32", use="d.foldl", fin="(b <<< 16) ||| a", attr=""):
    return f"@[noinline] {attr}def f (d : ByteArray) : UInt32 :=\n  let (a, b) := {use} (fun ((a, b) : {ty}) x => {step}) {init}\n  {fin}"
A = "((a + x.toUInt32) % 65521, (b + (a + x.toUInt32) % 65521) % 65521)"
MISSES = {
 "horner": ("join", "@[noinline] def f (d : ByteArray) : UInt32 := d.foldl (fun h x => (h * 31 + x.toUInt32) % 65521) 7"),
 "product": ("join", two("((a + x.toUInt32) % 65521, (b * a + 1) % 65521)")),
 "twomods": ("join", two("((a + x.toUInt32) % 65521, (b + a) % 65519)")),
 "bytecoef": ("join", two("((a + x.toUInt32) % 65521, (b + a * x.toUInt32) % 65521)")),
 "wraps": ("join", two("((a + x.toUInt32 * 33554432) % 65521, (b + a) % 65521)")),
 "xorstate": ("join", two("((a ^^^ x.toUInt32) % 65521, (b + a) % 65521)")),
 "seed": ("join", two(A, init="(70000, 0)")),
 "third": ("join", "@[noinline] def f (d : ByteArray) : UInt32 :=\n  let (a, _, c) := d.foldl (fun ((a, b, c) : UInt32 × UInt32 × UInt32) x => ((a + x.toUInt32) % 65521, (b + a) % 65521, (c + b) % 65521)) (1, 0, 0)\n  c <<< 16 ||| a"),
 "branch": ("join", two("(if x = 0 then (a, b) else ((a + x.toUInt32) % 65521, (b + a) % 65521))")),
 "start1": ("recognition", two(A, init="(1, 0) 1")),
 "short": ("recognition", two(A, init="(1, 0) 0 (d.size - 1)")),
 "usessize": ("recognition", two(A, fin="(b <<< 16) + a + d.size.toUInt32")),
 "twice": ("recognition", two(A, fin="(b <<< 16) + a + (d.get! 0).toUInt32")),
 "replaced": ("recognition", "@[noinline] def g (d : ByteArray) : UInt32 := d.foldl (fun a x => (a + 2 * x.toUInt32) % 65521) 1\n@[implemented_by g] def f (d : ByteArray) : UInt32 := d.foldl (fun a x => (a + x.toUInt32) % 65521) 1"),
}
files = [n for n in names if 1 <= len(data[n]) <= (1 << 20) + 13]
for name, (why, src) in MISSES.items():
    exe, rec = build("miss_" + name, 4, src + "\n" + MAIN % "f")
    par = [e["decl"] for e in rec["dataflow_parallel"]]
    if name == "replaced":
        # `g` is a fold by itself and may be parallel; `f` runs `g` and its own fold is not what runs
        if par != ["l_g"]: bad(f"near miss {name}: {rec['dataflow_parallel']}")
    elif par or rec.get("dataflow_parallel_refused") != why: bad(f"near miss {name}: {par} {rec.get('dataflow_parallel_refused')}")
    want, _ = out(stock("miss_" + name), files)
    got, _ = out(exe, files)
    if got != want or len(want) != len(files): bad(f"near miss {name}: value")
    print(f"near miss {name}: {rec.get('dataflow_parallel_refused')}, parallel {par}, stock's values", flush=True)
# 4. definitional equality does not see what a program prints on the way: such folds stay sequential and print it
def f1(step="x.toUInt32", rest="17"): return f"@[noinline] def f (d : ByteArray) : UInt32 := d.foldl (fun s x => s + {step}) {rest}"
NOISY = {
 "step": f1('(dbgTrace "seen" fun _ => x.toUInt32)'),
 "seed": f1(rest='(dbgTrace "seen" fun _ => 17)'),
 "seedval": f1(rest='(dbgTraceVal 17)'),
 "start": f1(rest='17 (dbgTrace "seen" fun _ => 0)'),
 "stop": f1(rest='17 0 (dbgTrace "seen" fun _ => d.size)'),
 "finish": f1().replace(":= d.", ':= dbgTrace "seen" fun _ => d.'),
 "helper": 'def noisy (x : UInt32) : UInt32 := dbgTrace "seen" fun _ => x\n' + f1("noisy x.toUInt32"),
 "implemented": 'def noisy (x : UInt32) : UInt32 := dbgTrace "seen" fun _ => x\n@[implemented_by noisy] def calm (x : UInt32) : UInt32 := x\n' + f1("calm x.toUInt32"),
 "shared": f1(rest='(dbgTraceIfShared "seen" 17)'),
 "sleep": f1(rest='(dbgSleep 1 fun _ => 17)'),
}
for name, src in NOISY.items():
    exe, rec = build("noisy_" + name, 4, src + "\n" + MAIN % "f")
    if rec["dataflow_parallel"] or rec.get("dataflow_parallel_refused") != "recognition": bad(f"noisy {name}: {rec['dataflow_parallel']} {rec.get('dataflow_parallel_refused')}")
    ref = stock("noisy_" + name)
    for n in ["rnd17", "rnd65536"]:
        want, got = out(ref, [n]), out(exe, [n])
        if got != want: bad(f"noisy {name} {n}: {got[0]} and {len(got[1].splitlines())} lines, stock {want[0]} and {len(want[1].splitlines())}")
        if name not in ("shared", "sleep") and not want[1]: bad(f"noisy {name}: stock prints nothing")
    print(f"noisy {name}: {rec.get('dataflow_parallel_refused')}", flush=True)
print("par-bytes:", "PASS" if not failures else f"FAIL {len(failures)}")
sys.exit(bool(failures))
