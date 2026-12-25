#!/usr/bin/env python3
"""End-to-end check of the comparison of cached with fresh assembly in `build-exe`: run on a built
repository; only a copy of it is damaged.

A cache entry is parsed and compared with its declaration when it is read, so no file in the cache gets a
wrong module this far. The copy adds a function to the module after it was assembled from the cache."""
import argparse
import shutil
import sys
import tempfile
from pathlib import Path

from e2e import BEFORE, PAR, compile_, edit, is_parallel, is_refused, rebuild, require

COMPARE = ("  if LeanNative.Backend.LLVMLower.assembleModule withOps arch != some base then "
           "return refuse \"lowerPar\"\n")
EXTRA = "spoiled_cache"
DAMAGE = f"""open LeanNative.Backend.LLVMAst in
def damage (ll : LLVMModule) : LLVMModule :=
  let entry := {{ label := "entry", term := .ret (some (ThreadRules.w64, .constInt .i64 0)) }}
  {{ ll with fns := ll.fns ++ [{{ name := "{EXTRA}", retTy := ThreadRules.w64, params := [], blocks := [entry] }}] }}

"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2], help="built repository")
    repo = ap.parse_args().repo.resolve()
    with tempfile.TemporaryDirectory(prefix="cache-check-") as tmp:
        work = Path(tmp)
        tree = work / "tree"
        shutil.copytree(repo, tree, symlinks=True, ignore=lambda d, names: {
            n for n in names if n == "lean-native-cas" or (n == ".git" and d == str(repo))})
        par = tree / PAR
        edit(par, BEFORE, DAMAGE + BEFORE)
        rebuild(tree)
        plain = compile_(tree, work, "no-flag", None)
        is_parallel(compile_(tree, work, "undamaged", 4), 4, "undamaged")
        print("PASS undamaged: goes parallel; values right")

        edit(par, COMPARE, "  let base := damage base\n" + COMPARE)
        rebuild(tree)
        is_refused(compile_(tree, work, "damaged", 4), plain, "damaged", "lowerPar")
        print("PASS module from the cache differs: refused as `lowerPar`; sequential code kept; values right")

        # Control: without the comparison the same module is published.
        edit(par, COMPARE, "")
        rebuild(tree)
        b = compile_(tree, work, "damaged-control", 4)
        is_parallel(b, 4, "damaged-control")
        require(f"@{EXTRA}(" in b["ll"], "damaged-control: the damage is not in the published module")
        print("PASS control (comparison removed): the damaged module is published")
    print("cache-check: PASS")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as ex:
        print(f"cache-check: FAIL: {ex}", file=sys.stderr)
        sys.exit(1)
