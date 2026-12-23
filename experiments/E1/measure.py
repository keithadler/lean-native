"""Alternating rounds on one pinned core, expert C twice per round (A/A). Nothing is discarded.
usage: measure.py BUILD_DIR OUT.json [--rounds N] [--cpu N] [--cells small,warm,large] [program ...]
small/large: the suite's sizes and iteration counts (8 and 3, first is warm-up); warm: small size, 2001 iterations."""
import argparse, json, os, statistics as st, subprocess
SIZES = {"max_subarray": (2000, 1 << 24), "divisor_sum": (10**6, 10**12), "histogram": (16384, 1 << 26), "lower_bound": (4096, 1 << 22)}
ap = argparse.ArgumentParser(); ap.add_argument("build"); ap.add_argument("out"); ap.add_argument("--rounds", type=int, default=41)
ap.add_argument("--cpu", type=int, default=3); ap.add_argument("--cells", default="small,warm,large"); ap.add_argument("programs", nargs="*"); a = ap.parse_args()
env = {**os.environ, "THREADS": "1", "LEAN_NUM_THREADS": "1", "GLIBC_TUNABLES": "glibc.malloc.mmap_threshold=1073741824:glibc.malloc.trim_threshold=2147483647:glibc.malloc.hugetlb=1"}
def run(p, impl, n, it):
    r = subprocess.run([f"{a.build}/{p}.{impl}", str(n), str(it)], env=env, capture_output=True, text=True, check=True, preexec_fn=lambda: os.sched_setaffinity(0, [a.cpu]))
    f = r.stdout.split(); return f[:3], int(f[3]) / (it - 1)
out = []
for cell in a.cells.split(","):
    for p in a.programs or SIZES:
        n = SIZES[p][cell == "large"]; it = {"small": 8, "warm": 2001 if p != "lower_bound" else 501, "large": 3}[cell]
        rounds = a.rounds if cell != "large" else max(11, a.rounds // 2)
        order = [("A", "c_expert"), ("N", "lean_native"), ("B", "c_expert")]; t = {k: [] for k, _ in order}; dig = set()
        for r in range(rounds):
            seq = order[r % 3:] + order[:r % 3]
            if r % 2: seq = seq[::-1]
            for k, impl in seq:
                d, ns = run(p, impl, n, it); dig.add(tuple(d)); t[k].append(ns)
        if len(dig) != 1: raise SystemExit(f"WRONG ANSWER {p} {n}: {dig}")
        m = {k: st.median(v) for k, v in t.items()}; q = {k: st.quantiles(v, n=4) for k, v in t.items()}
        e = st.median(t["A"] + t["B"]); aa = m["A"] / m["B"] - 1
        pr = st.median(x / ((y + z) / 2) for x, y, z in zip(t["N"], t["A"], t["B"]))  # ratio inside each round
        out.append({"program": p, "cell": cell, "n": n, "iterations": it, "rounds": rounds, "median_ns": {"expert": e, "lean_native": m["N"]}, "quartiles_ns": q, "ratio": m["N"] / e, "paired_ratio": pr, "aa": aa, "samples_ns": t})
        print(f"{p:13} {cell:5} n={n:<14} expert {e:12.0f} native {m['N']:12.0f} ratio {m['N']/e:.3f} paired {pr:.3f} A/A {100*aa:+.1f}% IQR expert {100*(q['A'][2]-q['A'][0])/m['A']:.0f}% native {100*(q['N'][2]-q['N'][0])/m['N']:.0f}%", flush=True)
json.dump({"cpu": next(l.split(":")[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "cells": out}, open(a.out, "w"), indent=0)
