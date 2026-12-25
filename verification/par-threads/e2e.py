#!/usr/bin/env python3
"""End-to-end checks of `threadsOk` in `build-exe`: run on a built repository; only a copy of it is damaged."""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SOURCE = """def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!"{sumSquares (UInt64.ofNat n)}"
  return 0
"""
SIZES = (0, 1, 65535, 65536, 65537, 2000003)
FN = "l_sumSquares"
RT = "lean_native_rt_ctor_get_uint64"

PAR = "LeanNative/Driver/Par.lean"
CHECK = "LeanNative/Backend/ParLLVMCheck.lean"
CALL = "  if !ThreadRules.threadsOk m ll f e W minN then"
BEFORE = "def buildParallel "
DAMAGE = {
    "wrong-extern-type": f"""{{ ll with externs := ll.externs.map fun x =>
    if x.name = "{RT}" then {{ x with retTy := ThreadRules.w32 }} else x }}""",
    "runtime-fn-defined": f"""{{ ll with
    externs := ll.externs.filter (·.name ≠ "{RT}"),
    fns := ll.fns ++ [zeroGetter] }}""",
}
GETTER = f"""def zeroGetter : LLVMFn :=
  {{ name := "{RT}", retTy := ThreadRules.w64,
    params := [{{ name := "p", ty := ThreadRules.ptrTy }}, {{ name := "n", ty := ThreadRules.w32 }}],
    blocks := [{{ label := "entry", term := .ret (some (ThreadRules.w64, .constInt .i64 0)) }}] }}
"""


def require(cond, what):
    if not cond:
        raise AssertionError(what)


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=1800, **kw)


def edit(path, old, new):
    text = path.read_text()
    require(text.count(old) == 1, f"anchor {old!r} found {text.count(old)} times in {path.name}")
    path.write_text(text.replace(old, new))


def rebuild(tree):
    p = run(["lake", "build", "lean-native"], cwd=tree)
    require(p.returncode == 0, "rebuild failed: " + (p.stdout + p.stderr)[-2000:])


def compile_(tree, work, name, workers):
    d = work / name
    d.mkdir()
    (d / "sq.lean").write_text(SOURCE)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_NATIVE_", "TURBO_LEAN_", "XDG_CACHE"))}
    env.update(LEAN_NATIVE_CACHE_DIR=str(d / "cas"), LEAN_NATIVE_TELEMETRY="off")
    flags = [f"--dataflow-workers={workers}"] if workers else []
    p = run([str(tree / ".lake/build/bin/lean-native"), "build-exe", str(d / "sq.lean"), "-o", str(d / "sq"),
             "--backend=hybrid", "--enable-dataflow", f"--backend-receipt={d / 'r.json'}", *flags], cwd=tree, env=env)
    require(p.returncode == 0, f"{name}: build failed: {p.stderr[-2000:]}")
    nm = run(["nm", str(d / "sq")])
    require(nm.returncode == 0, f"{name}: nm failed")
    for n in SIZES:
        r = run([str(d / "sq"), str(n)])
        want = (n - 1) * n * (2 * n - 1) // 6 % 2**64 if n else 0
        require(r.returncode == 0 and r.stdout == f"{want}\n", f"{name}: n={n}: rc={r.returncode} {r.stdout!r}")
    require(not list(d.glob("sq.stage-*")), f"{name}: staging directory left behind")
    return {"receipt": json.loads((d / "r.json").read_text()), "stderr": p.stderr, "symbols": nm.stdout,
            "ll": (d / "sq.lnir.ll").read_text()}


def is_parallel(b, workers, name):
    got = b["receipt"].get("dataflow_parallel")
    require(got and got[0]["decl"] == FN and got[0]["workers"] == workers, f"{name}: not parallel: {got}")
    require("dataflow_parallel_refused" not in b["receipt"], f"{name}: refusal in a parallel receipt")
    require(f"{FN}__par_worker" in b["symbols"] and "@pthread_create" in b["ll"], f"{name}: no thread code")


def is_refused(b, plain, name, reason="threadsOk"):
    rec = b["receipt"]
    require(rec.get("dataflow_parallel_refused") == reason,
            f"{name}: reason {rec.get('dataflow_parallel_refused')!r}, expected {reason!r}")
    require(not rec.get("dataflow_parallel"), f"{name}: parallel entry in a refused receipt")
    require(f"built sequentially ({reason})" in b["stderr"], f"{name}: no message")
    require("__par_" not in b["symbols"] and "pthread_create" not in b["ll"], f"{name}: thread code published")
    require(b["ll"] == plain["ll"], f"{name}: LLVM text differs from the build without the flag")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2], help="built repository")
    repo = ap.parse_args().repo.resolve()
    with tempfile.TemporaryDirectory(prefix="threads-check-") as tmp:
        work = Path(tmp)
        tree = work / "tree"
        shutil.copytree(repo, tree, symlinks=True, ignore=lambda d, names: {
            n for n in names if n == "lean-native-cas" or (n == ".git" and d == str(repo))})
        rebuild(tree)

        plain = compile_(tree, work, "no-flag", None)
        for w in (4, 8):
            is_parallel(compile_(tree, work, f"parallel-{w}", w), w, f"parallel-{w}")
        print("PASS parallel: W=4 and W=8 go parallel; values right")

        for name, ll in DAMAGE.items():
            saved = {p: (tree / p).read_text() for p in (PAR, CHECK)}
            edit(tree / PAR, BEFORE, "open LeanNative.Backend.LLVMAst in\n"
                 f"{GETTER}\nopen LeanNative.Backend.LLVMAst in\n"
                 f"def damage (ll : LLVMModule) : LLVMModule :=\n  {ll}\n\n{BEFORE}")
            edit(tree / PAR, CALL, "  let ll := damage ll\n" + CALL)
            rebuild(tree)
            is_refused(compile_(tree, work, name, 4), plain, name)
            print(f"PASS {name}: refused as `threadsOk`; sequential code kept; values right")
            # Control: without the new clause the same damage is not refused by `threadsOk`.
            edit(tree / CHECK, " && rtOk ll f\n", "\n")
            rebuild(tree)
            d = work / f"{name}-control"
            try:
                b = compile_(tree, work, d.name, 4)
                reason = b["receipt"].get("dataflow_parallel_refused")
                outcome = f"refused as {reason}" if reason else "published parallel"
            except AssertionError as ex:
                reason, outcome = None, str(ex).splitlines()[0][:300]
            require(reason != "threadsOk", f"{name}: control still refused by threadsOk")
            print(f"PASS {name} control (clause removed): {outcome}")
            for p, text in saved.items():
                (tree / p).write_text(text)
    print("threads-check e2e: PASS")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as ex:
        print(f"threads-check e2e: FAIL: {ex}", file=sys.stderr)
        sys.exit(1)
