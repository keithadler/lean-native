#!/usr/bin/env python3
"""Differential test of the automatic algorithm rewrites (LeanNative/Rewrite).

Builds LeanNative/Tests/RewritePrograms.lean with and without --enable-dataflow, checks that exactly
the expected programs were rewritten, and compares the results of the two binaries over sizes around
every block boundary, with one and several threads. With --gpu it also forces matrix products onto
the GPU. --mutate breaks a kernel in a copy of the runtime and expects the comparison to notice."""
import argparse, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
EXE = ROOT / ".lake/build/bin/lean-native"
SRC = ROOT / "LeanNative/Tests/RewritePrograms.lean"
WANT = {"divisorCount", "divisorCubesXor", "salsa8", "pad8", "peak", "bestRun", "best32", "gram", "cross"}
SIZES = [0, 1, 2, 7, 8, 31, 39, 63, 64, 65, 127, 128, 129, 200, 255, 1023, 1024, 1025, 1031, 2079, 4100, 8191, 8230]
MUTANTS = [("ln_kernel.h", "ab1 = __builtin_shufflevector(a, b, 1, 5, 3, 7)", "ab1 = __builtin_shufflevector(a, b, 1, 5, 7, 3)"),
           ("ln_divisors.h", "k < d + 16 &&", "k < d + 15 &&"),
           ("ln_max_subarray.h", "return ln_in_range(range);", "return true;"),
           ("ln_max_subarray.h", "a.suf + b.pre)", "a.suf + b.sum)"),
           ("ln_contract.h", "s->k0 * s->ca;", "s->k0;")]

# too large for the ordinary program; around the switch from double to integer division at 2^53
BIG = [2**53 - 1, 2**53 - 111, 2**53, 94906265**2, 94906249 * 94906247, 2**54, 2**54 - 33, 10**16]

def divisor_count(n):
    count, p = 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0: n //= p; e += 1
        count *= e + 1; p += 1 + (p > 2)
        if p > 3_000_000: return None  # give up: caller skips
    return count * (1 + (n > 1))

def best32(n):
    """Kadane over the same input as RewritePrograms.mixed."""
    M = 2**64 - 1; best = here = 0
    for i in range(1, n + 1):
        x = ((i ^ (i >> 30)) * 0xbf58476d1ce4e5b9) & M; x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & M; x ^= x >> 31
        v = ((x + 2**31) % 2**32 - 2**31) if x % 5000 == 0 else x % 2001 - 1000
        here = max(0, here + v); best = max(best, here)
    return best

def build(out, *flags, env=None):
    src = Path(f"{out}.lean"); src.write_text(SRC.read_text() + "\ndef main := RewritePrograms.entry\n")
    p = subprocess.run([EXE, "build-exe", src, "-o", out, "--backend=hybrid", "--lto=thin", *flags], cwd=ROOT, capture_output=True, text=True, env={**os.environ, **(env or {})})
    if p.returncode: sys.exit(f"build failed:\n{p.stdout[-2000:]}{p.stderr[-3000:]}")
    return set(re.findall(r"rewrite RewritePrograms\.(\w+):", p.stderr + p.stdout))

def run(exe, **env):
    p = subprocess.run([exe, *map(str, SIZES)], capture_output=True, text=True, env={**os.environ, **env})
    return p.stdout.splitlines() if p.returncode == 0 else [f"exit {p.returncode}: {p.stderr[-300:]}"]

def main():
    ap = argparse.ArgumentParser(description=__doc__); ap.add_argument("--gpu", action="store_true"); ap.add_argument("--mutate", action="store_true"); a = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        with ThreadPoolExecutor(2) as ex:
            plain, fast = ex.submit(build, d / "plain"), ex.submit(build, d / "fast", "--enable-dataflow")
            plain, fast = plain.result(), fast.result()
        if plain or fast != WANT: sys.exit(f"rewritten: {sorted(fast)}, expected {sorted(WANT)}")
        want = run(d / "plain")
        if len(want) != len(SIZES): sys.exit(f"plain build failed: {want}")
        modes = {"1 thread": dict(LEAN_NUM_THREADS="1", LEAN_NATIVE_GPU="off"), "4 threads": dict(LEAN_NUM_THREADS="4", LEAN_NATIVE_GPU="off")}
        if a.gpu: modes["GPU"] = dict(LEAN_NUM_THREADS="2", LEAN_NATIVE_GPU="require")
        for name, env in modes.items():
            got = run(d / "fast", **env)
            if got != want: sys.exit(f"{name}: results differ\n" + "\n".join(f"  {g}\n  {w}" for g, w in zip(got, want) if g != w)[:3000])
            print(f"ok {name}: {len(WANT)} rewritten programs agree on {len(SIZES)} sizes")
        big = [(n, c) for n in BIG if (c := divisor_count(n))]
        for n, c in big:
            got = subprocess.run([d / "fast", "divisors", str(n)], capture_output=True, text=True).stdout.strip()
            if got != str(c): sys.exit(f"divisorCount {n}: {got}, expected {c}")
        print(f"ok {len(big)} divisor counts around 2^53")
        for n in (65535, 65537, 200_003):
            want32 = str(best32(n))
            for t in ("1", "4"):
                got = subprocess.run([d / "fast", "best32", str(n)], capture_output=True, text=True, env={**os.environ, "LEAN_NUM_THREADS": t}).stdout.strip()
                if got != want32: sys.exit(f"best32 {n}, {t} threads: {got}, expected {want32}")
        print("ok maximum subarray of up to 200003 elements")
        def survives(i):
            f, old, new = MUTANTS[i]; rt = d / f"runtime{i}"; shutil.copytree(ROOT / "runtime", rt)
            s = (rt / f).read_text()
            if old not in s: sys.exit(f"mutant no longer applies: {f}: {old}")
            (rt / f).write_text(s.replace(old, new))
            build(d / f"mutant{i}", "--enable-dataflow", env={"LEAN_NATIVE_RUNTIME_DIR": str(rt)})
            return run(d / f"mutant{i}", **modes["1 thread"]) == want
        if a.mutate:
            with ThreadPoolExecutor(3) as ex:
                for (f, _, new), alive in zip(MUTANTS, ex.map(survives, range(len(MUTANTS)))):
                    if alive: sys.exit(f"mutant survived: {f}: {new}")
                    print(f"ok mutant caught: {f}")
if __name__ == "__main__": main()
