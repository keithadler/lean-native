#!/usr/bin/env python3
"""Times of the frozen Adler-32 on 1, 2, 4, 8 threads against the sequential build and stock Lean.
Usage: bench.py lean-native outdir [--small]. `--small`: lengths around the threshold; give it a compiler
whose `minBytes` is 1. Every round runs all programs once, in rotated order; the A/A rows are copies of one binary.
`call`: median time of the calls inside one process; `wall`: the frozen program as a whole, with start and file read."""
import json, os, random, shutil, statistics as st, subprocess, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
CC, OUT, SMALL = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), "--small" in sys.argv
OUT.mkdir(parents=True, exist_ok=True)
shutil.copy(HERE.parent.parent / "lean-toolchain", OUT)
ENV = dict(os.environ, LEAN_NATIVE_TELEMETRY="off", LEAN_NATIVE_CACHE_DIR=str(OUT / "cache"))
def run(*c): return subprocess.run([str(x) for x in c], cwd=OUT, env=ENV, check=True, capture_output=True, text=True).stdout
src = (HERE / "adler.lean").read_text()
(OUT / "adler.lean").write_text(src)
(OUT / "calls.lean").write_text(src[:src.index("def main")] + """def main (args : List String) : IO Unit := do
  let [path, reps] := args | return
  let d ← IO.FS.readBinFile path
  for _ in [0:reps.toNat!] do
    let t0 ← IO.monoNanosNow
    let r := adler32 d
    if r == 0 then IO.println "zero"
    let t1 ← IO.monoNanosNow
    IO.println s!"{t1 - t0} {r}"
""")
Ws = [2, 4, 8, 16] if SMALL else [2, 4, 8]
exes = {}
for p in ("adler", "calls"):
    run("lean", "-c", f"{p}.c", f"{p}.lean"); run("leanc", "-O3", "-DNDEBUG", f"{p}.c", "-o", f"{p}.stock")
    base = [CC, "build-exe", f"{p}.lean", "--backend=hybrid", "--enable-dataflow", "--lto=off"]
    run(*base, "-o", f"{p}.seq")
    for W in ([1] + Ws):
        run(*base, f"--dataflow-workers={W}", f"--backend-receipt={p}.w{W}.json", "-o", f"{p}.w{W}")
        assert W == 1 or json.loads((OUT / f"{p}.w{W}.json").read_text())["dataflow_parallel"]
    shutil.copy(OUT / f"{p}.seq", OUT / f"{p}.seqA"); shutil.copy(OUT / f"{p}.stock", OUT / f"{p}.stockA")
    shutil.copy(OUT / f"{p}.w{Ws[-2]}", OUT / f"{p}.w{Ws[-2]}A")
kinds = ["stock", "stockA", "seq", "seqA", "w1"] + [f"w{W}" for W in Ws] + [f"w{Ws[-2]}A"]
sizes = [1 << k for k in range(12, 21)] if SMALL else [1 << 20, 1 << 24, 1 << 26]
raw = {}
for n in sizes:
    (OUT / "in").write_bytes(random.Random(n).randbytes(n))
    reps = max(3, min(201, (1 << 25) // n))
    for r in range(11):
        for i in range(len(kinds)):
            k = kinds[(i + r) % len(kinds)]
            lines = [x.split() for x in run(OUT / f"calls.{k}", "in", reps).splitlines()]
            raw.setdefault(f"call {n} {k}", []).append(st.median(int(a) for a, _ in lines))
            if not SMALL:
                t = time.perf_counter_ns(); run(OUT / f"adler.{k}", "in")
                raw.setdefault(f"wall {n} {k}", []).append(time.perf_counter_ns() - t)
(OUT / "raw.json").write_text(json.dumps(raw))
for what in ("call",) if SMALL else ("call", "wall"):
    for n in sizes:
        m = {k: st.median(raw[f"{what} {n} {k}"]) for k in kinds}
        aa = max(abs(m[a] / m[a + "A"] - 1) for a in ("stock", "seq", f"w{Ws[-2]}")) * 100
        print(f"{what} {n} bytes, A/A {aa:.1f}%{'  UNDECIDED' if aa > 1 else ''}")
        for k in kinds:
            v = raw[f"{what} {n} {k}"]
            print(f"  {k:7} {m[k]/1e3:10.1f} us  [{min(v)/1e3:.1f}, {max(v)/1e3:.1f}]  x{m['seq']/m[k]:.2f} of seq  x{m['stock']/m[k]:.2f} of stock")
