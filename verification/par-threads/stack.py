#!/usr/bin/env python3
"""End-to-end check of the stack check in `build-exe`: run on a built repository; only a copy of it is damaged.

The worker's body is made by the compiler, so no source program gives it a big frame. The copy gives the
worker a local array after `threadsOk` has accepted the module."""
import argparse
import shutil
import sys
import tempfile
from pathlib import Path

from e2e import BEFORE, FN, PAR, compile_, edit, is_parallel, rebuild, require

STACK = '    if !(← stackOk staged (ThreadRules.startName f) (ThreadRules.workerName f)) then return refuse "stack"\n'
PRINT = "  let text := PP.ppModule ll\n"


def damage(words):
    """The address is stored too, so LLVM has to keep the whole array."""
    return f"""open LeanNative.Backend.LLVMAst in
def damage (ll : LLVMModule) : LLVMModule :=
  {{ ll with fns := ll.fns.map fun g =>
      if g.name != "{FN}__par_worker" then g else
      let big : List LLVMInstr := [.alloca "big" (.array {words} (.int .i64)) 8,
        .store true ThreadRules.ptrTy (.reg "big") (.reg "big") 8]
      {{ g with blocks := g.blocks.modifyHead fun b => {{ b with body := big ++ b.body }} }} }}

"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2], help="built repository")
    repo = ap.parse_args().repo.resolve()
    with tempfile.TemporaryDirectory(prefix="stack-check-") as tmp:
        work = Path(tmp)
        tree = work / "tree"
        shutil.copytree(repo, tree, symlinks=True, ignore=lambda d, names: {
            n for n in names if n == "lean-native-cas" or (n == ".git" and d == str(repo))})
        par = tree / PAR
        clean = par.read_text()

        def build(words, checked):
            par.write_text(clean)
            edit(par, BEFORE, damage(words) + BEFORE)
            edit(par, PRINT, "  let ll := damage ll\n" + PRINT)
            if not checked:
                edit(par, STACK, "")
            rebuild(tree)

        build(16, True)
        plain = compile_(tree, work, "no-flag", None)
        is_parallel(compile_(tree, work, "small", 4), 4, "small")
        print("PASS 16-word array in the worker: goes parallel; values right")

        build(200, True)
        b = compile_(tree, work, "big", 4)
        rec = b["receipt"]
        require(rec.get("dataflow_parallel_refused") == "stack",
                f"big: reason {rec.get('dataflow_parallel_refused')!r}, expected 'stack'")
        require(not rec.get("dataflow_parallel"), "big: parallel entry in a refused receipt")
        require("built sequentially (stack)" in b["stderr"], "big: no message")
        require("__par_" not in b["symbols"] and "pthread_create" not in b["ll"], "big: thread code published")
        require(b["ll"] == plain["ll"], "big: LLVM text differs from the build without the flag")
        print("PASS 200-word array in the worker: refused as `stack`; sequential code kept; values right")

        build(200, False)
        is_parallel(compile_(tree, work, "big-control", 4), 4, "big-control")
        print("PASS control (stack check removed): the 200-word array goes parallel")
    print("stack-check e2e: PASS")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as ex:
        print(f"stack-check e2e: FAIL: {ex}", file=sys.stderr)
        sys.exit(1)
