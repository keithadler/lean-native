#!/usr/bin/env python3
"""End-to-end checks of the made names in `build-exe`: a program that owns one must not go parallel."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

SUFFIXES = ("__seq", "__par_worker", "__par_start", "__par_spawn", "__par_join")
SIZES = (0, 5, 65536, 100000)
FN = "l_sumSquares"
SUM = """def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0
"""


def program(decl, other):
    shown = f' {{{other} (UInt64.ofNat n)}}' if other else ""
    return f"""{SUM}
{decl}

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!"{{sumSquares (UInt64.ofNat n)}}{shown}"
  return 0
"""


# name -> (source, prints `n + 1` too, goes parallel)
CASES = {}
for s in SUFFIXES:
    CASES[f"export{s}"] = (program(f"@[export {FN}{s}] def mine (x : UInt64) : UInt64 := x + 1", "mine"), True, False)
for s in ("__par_worker", "__seq"):
    CASES[f"extern{s}"] = (program(f"""@[export {FN}{s}] def mine (x : UInt64) : UInt64 := x + 1
@[extern "{FN}{s}"] opaque theirs : UInt64 → UInt64""", "theirs"), True, False)
# Lean writes `_` as `__` in C names: `sumSquares_seq` is `l_sumSquares__seq`, `sumSquares_par_worker` is
# `l_sumSquares__par__worker`, which meets nothing.
for s, parallel in (("_seq", False), ("_par_worker", True)):
    CASES[f"leanname{s}"] = (program(f"def sumSquares{s} (x : UInt64) : UInt64 := x + 1", f"sumSquares{s}"), True, parallel)
CASES["export-unrelated"] = (program("@[export l_other] def mine (x : UInt64) : UInt64 := x + 1", "mine"), True, True)
# Declared elsewhere and defined nowhere: our definition must not satisfy the reference.
UNDEFINED = {f"undefined{s}": program(f'@[extern "{FN}{s}"] opaque theirs : UInt64 → UInt64', "theirs")
             for s in ("__par_worker", "__seq")}


def require(cond, what):
    if not cond:
        raise AssertionError(what)


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=600, **kw)


def build(repo, d, source, out, *flags):
    (d / "sq.lean").write_text(source)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_NATIVE_", "TURBO_LEAN_", "XDG_CACHE"))}
    env.update(LEAN_NATIVE_CACHE_DIR=str(d / f"cas-{out}"), LEAN_NATIVE_TELEMETRY="off")
    return run([str(repo / ".lake/build/bin/lean-native"), "build-exe", str(d / "sq.lean"), "-o", str(d / out),
                f"--backend-receipt={d / (out + '.json')}", *flags], cwd=repo, env=env)


PARALLEL = ("--backend=hybrid", "--enable-dataflow", "--dataflow-workers=4")


def check(repo, d, name):
    source, shows, parallel = CASES[name]
    stock = build(repo, d, source, "stock", "--backend=lake-llvm")
    require(stock.returncode == 0, f"stock build failed: {stock.stderr[-1500:]}")
    par = build(repo, d, source, "par", *PARALLEL)
    require(par.returncode == 0, f"build failed: {par.stderr[-1500:]}")
    receipt = json.loads((d / "par.json").read_text())
    got, reason = receipt.get("dataflow_parallel"), receipt.get("dataflow_parallel_refused")
    for n in SIZES:
        a, b = run([str(d / "stock"), str(n)]), run([str(d / "par"), str(n)])
        want = str((n - 1) * n * (2 * n - 1) // 6 % 2**64 if n else 0) + (f" {n + 1}" if shows else "") + "\n"
        require(a.returncode == 0 and a.stdout == want, f"stock: n={n}: rc={a.returncode} {a.stdout!r}")
        require(b.returncode == 0 and b.stdout == a.stdout,
                f"n={n}: rc={b.returncode} {b.stdout!r}, stock {a.stdout!r}; receipt {got}")
    if parallel:
        require(got and got[0]["decl"] == FN and reason is None, f"not parallel: {got} {reason}")
        return "parallel; output equal to stock"
    require(got == [] and reason == "install", f"receipt {got}, reason {reason!r}, expected [] and 'install'")
    require("built sequentially (install)" in par.stderr, "no message")
    return "refused as `install`; output equal to stock; receipt list empty"


def check_undefined(repo, d, name):
    for out, flags in (("stock", ("--backend=lake-llvm",)), ("par", PARALLEL)):
        p = build(repo, d, UNDEFINED[name], out, *flags)
        require(p.returncode != 0 and not (d / out).exists(), f"{out}: a binary was published")
        if out == "par":
            require("built sequentially (install)" in p.stderr, f"not refused as install: {p.stderr[:300]}")
    return "refused as `install`; stock and flag builds both fail to link; nothing published"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2], help="built repository")
    ap.add_argument("--only", action="append", help="case name")
    args = ap.parse_args()
    repo = args.repo.resolve()
    failed = 0
    with tempfile.TemporaryDirectory(prefix="threads-names-") as tmp:
        for name in args.only or [*CASES, *UNDEFINED]:
            d = Path(tmp) / name
            d.mkdir()
            try:
                print(f"PASS {name}: {(check if name in CASES else check_undefined)(repo, d, name)}", flush=True)
            except AssertionError as ex:
                failed += 1
                print(f"FAIL {name}: {str(ex)[:600]}", flush=True)
    print(f"threads-names e2e: {'FAIL' if failed else 'PASS'} ({failed} failed)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
