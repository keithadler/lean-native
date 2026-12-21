#!/usr/bin/env python3
"""Clang 23 -O2 check for the countdown `llvm.loop.unroll.disable` latch.

Builds `benchmarks/HotPolySteadyStateBenchmark.lean` with `lean-native build-exe
--backend=hybrid --opt=-O2 --lto=off`, then:

- the emitted `.lnir.ll` attaches `!llvm.loop` / `llvm.loop.unroll.disable` on
  `l_runLoop`'s scalar backedge
- bundled toolchain `clang -O2` does not emit the LoopStrengthReduce induction
  add of `576460752303423487` (`2^59 - 1`)
- the linked binary prints digest `10211761356198449153`

This removes the 8.3% Zen 5 unroll regression (steady-state hybrid to parity
with lake-llvm's 3-cycle bound, while the unroll remains a win on narrower
cores). It does not create a passing v2 gate (`ab_gain_permille >= 14`).
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "benchmarks" / "HotPolySteadyStateBenchmark.lean"
DIGEST = "10211761356198449153"
BAD_IMM = "576460752303423487"
CLANG_REL = Path("toolchains/leanprover--lean4---v4.36.0/bin/clang")


def find_clang() -> Path:
    roots = []
    if os.environ.get("ELAN_HOME"):
        roots.append(Path(os.environ["ELAN_HOME"]))
    roots.extend(
        [
            Path("/var/lib/sandboxed-node/caches/elan"),
            Path("/var/lib/sandboxed-node/.elan"),
            Path.home() / ".elan",
        ]
    )
    for root in roots:
        cand = root / CLANG_REL
        if cand.is_file():
            return cand
    raise SystemExit("bundled clang 23 not found under ELAN_HOME")


def find_driver() -> Path:
    cand = ROOT / ".lake" / "build" / "bin" / "lean-native"
    if not cand.is_file():
        raise SystemExit(f"missing {cand}; run: turbo-lean build lean-native")
    return cand


def function_text(ll: str, name: str) -> str:
    key = f"@{name}("
    start = 0
    while True:
        start = ll.find(key, start)
        if start < 0:
            raise SystemExit(f"{name} not in .ll")
        line_start = ll.rfind("\n", 0, start) + 1
        line_end = ll.find("\n", start)
        header = ll[line_start:line_end]
        if header.startswith("define ") and key in header:
            nxt = ll.find("\ndefine ", start)
            end = len(ll) if nxt < 0 else nxt
            return ll[line_start:end]
        start += len(key)


def main() -> None:
    clang = find_clang()
    driver = find_driver()
    ver = subprocess.run([str(clang), "--version"], check=True, capture_output=True, text=True)
    first = ver.stdout.splitlines()[0]
    if "23.1.1" not in first:
        raise SystemExit(f"expected clang 23.1.1, got: {first}")
    with tempfile.TemporaryDirectory(prefix="countdown-nounroll-") as tmp:
        out = Path(tmp) / "hotpoly"
        subprocess.run(
            [
                str(driver),
                "build-exe",
                str(SOURCE),
                "-o",
                str(out),
                "--backend=hybrid",
                "--opt=-O2",
                "--lto=off",
            ],
            cwd=ROOT,
            check=True,
        )
        ll_path = Path(str(out) + ".lnir.ll")
        ll = ll_path.read_text(encoding="utf-8")
        body = function_text(ll, "l_runLoop")
        if body.count("!llvm.loop !0") != 1:
            raise SystemExit(
                f"l_runLoop must annotate exactly one latch, found {body.count('!llvm.loop !0')}"
            )
        if body.count("br label %jp0\n") != 1:
            raise SystemExit("l_runLoop entry edge to %jp0 must stay a single plain br")
        if 'llvm.loop.unroll.disable' not in ll:
            raise SystemExit("module is missing llvm.loop.unroll.disable")
        if "!0 = distinct !{!0, !1}" not in ll:
            raise SystemExit("module is missing the self-referential loop md node")
        # The entry edge stays a plain branch; the latch is the annotated one.
        if "br label %jp0\n" not in body and "br label %jp0," not in body:
            raise SystemExit("l_runLoop has no branch to %jp0")
        asm_path = Path(tmp) / "hotpoly.s"
        subprocess.run(
            [str(clang), "-O2", "-S", "-o", str(asm_path), str(ll_path)],
            cwd=ROOT,
            check=True,
        )
        asm = asm_path.read_text(encoding="utf-8")
        if BAD_IMM in asm:
            raise SystemExit(f"clang -O2 still emitted {BAD_IMM}")
        proc = subprocess.run([str(out)], cwd=ROOT, check=True, capture_output=True, text=True)
        fields = proc.stdout.strip().split()
        if len(fields) != 5 or fields[0] != "2000000" or fields[1] != "0" or fields[2] != DIGEST or fields[4] != "0" or not fields[3].isdigit():
            raise SystemExit(f"stdout is not the canonical record:\n{proc.stdout}")
        print(f"clang: {first}")
        print(f"ll: {ll_path.name} has llvm.loop.unroll.disable on l_runLoop")
        print(f"asm: no {BAD_IMM}")
        print(f"stdout: {proc.stdout.strip()}")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        sys.stderr.write(f"command failed ({exc.returncode}): {exc.cmd}\n")
        if exc.stdout:
            sys.stderr.write(exc.stdout[-2000:])
        if exc.stderr:
            sys.stderr.write(exc.stderr[-2000:])
        raise
