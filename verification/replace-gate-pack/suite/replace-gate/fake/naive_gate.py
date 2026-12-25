"""A gate-like script for single rules: real `leanchecker`, chosen way of reading the files.

usage: naive_gate.py <mode> <gate arguments>
  reopen      hashes each path, then opens it again          (the fault A3.1 is about)
  peek        reads a header, then hashes, then opens again
  load-first  reads each file for use, then hashes the path
  link        hashes and loads a hard link to each file
  copy        copies each file, hashes the copy, loads the copy   (the right way)
  copy-noenv  as copy, but ignores LEAN_ABORT_ON_PANIC          (the fault A3.6 is about)
  recheck     as copy, then hashes each path again               (a late change counts: against A4.4)
  pre-hash    as copy, but hashes each base path first           (allowed by A3.1)
  probe       as copy, but reads a header of each base path first (allowed by A3.1)
  probe-pre-hash  both, in this order
  child-copy  as copy, but each path is read by a child process (cp), never by this one
  child-reopen  as reopen, both reads by child processes (sha256sum, cp)
  rules       as copy, plus the rules A4.1, A4.2, A4.3 and A5
  rules-X     as rules with one of them broken:
              no-recursors, no-nested, short-of-last, first-type-only, reached-only  (A4.1)
              abs-L-ok, abs-T-ok, empty-ok                                          (A4.2)
              parts-olean-only                                                      (A4.3)
              block-anywhere                                                        (A6.1)
              parts-follow                                                          (A6.6)
              names-ok, name-prefix, name-nocase, parts-by-module                   (A5)
A mode that reads a path a second time waits SETTLE seconds before it, so that the suite has swapped the file
by then. copy and link read a path once, also if two rows name it (A6.7).
Every mode but copy-noenv exits 2 unless that variable is 1.
It knows nothing of the other rules and accepts much that a gate must refuse.
"""
import os, pathlib, re, shutil, subprocess, sys, tempfile, time

KREL = "LeanNative/Roadmap/Replace/Kernel.olean"
PROBE = """import Lean
{imports}open Lean Meta Elab LeanNative.Replace
unsafe def show_ : TermElabM Unit := do
  let some c := (<- getEnv).find? `t | throwError "no t"
  let k <- evalExpr K (mkConst ``K) c.type.appArg!.appArg!
  IO.println s!"DESC {(toString (repr k)).replace "\\n" " "}"
run_cmd Lean.Elab.Command.liftTermElabM (unsafe show_)
"""


SETTLE = 0.3


def cp(src, dst):
    subprocess.run(["/bin/cp", "--", str(src), str(dst)], env={}, check=True)


def refuse(code, detail):
    print(f"REFUSED {code} {detail}")
    sys.exit(1)


def sha(p):
    """A process of its own, as the contract allows the gate (A1.8): the hash takes about a millisecond."""
    r = subprocess.run(["/usr/bin/sha256sum", str(p)], env={}, capture_output=True, text=True, check=True)
    return r.stdout.split()[0].lstrip("\\")  # coreutils marks an escaped file name so


PARTS = (".olean.server", ".olean.private", ".ir.sig", ".olean", ".ir")


def table_lines(path):
    return [l for l in pathlib.Path(path).read_bytes().decode().split("\n") if l]


def check_paths(manifest, fault):
    for line in manifest:
        _, where, rel = line.split("\t")
        if (rel == "" and fault != "empty-ok") or (rel.startswith("/") and fault != f"abs-{where}-ok"):
            print(f"malformed manifest line: {line!r}", file=sys.stderr)
            sys.exit(2)


def components(mod):
    return [a or b for a, b in re.findall(r"«([^»]*)»|([^.«»]+)", mod)]


def check_name(mod, path, fault):
    last = components(mod)[-1]
    if fault == "names-ok":
        return
    if fault == "parts-by-module":  # no name rule; looks beside under the module's own name
        if any((path.parent / (last + s)).exists() and path.name != last + s for s in PARTS):
            refuse("PARTS", path.name)
        return
    name, allowed = path.name, [last + s for s in PARTS]
    if fault == "name-nocase":
        name, allowed = name.lower(), [a.lower() for a in allowed]
    if fault == "name-prefix" and name.startswith(last) and name.endswith(PARTS):
        return
    if name not in allowed:
        refuse("PARTS", path.name)


def check_parts(path, fault):
    suffix = next((s for s in PARTS if path.name.endswith(s)), None)
    if suffix is None or (fault == "parts-olean-only" and suffix != ".olean"):
        return
    stem = path.name[:-len(suffix)]
    there = os.path.exists if fault == "parts-follow" else os.path.lexists  # A6.6: an entry is enough
    if any(there(path.parent / (stem + other)) for other in PARTS if other != suffix):
        refuse("PARTS", path.name)


def main():
    mode, args = sys.argv[1], sys.argv[2:]
    fault = None  # None: the rules A4.1 to A4.3 are not looked at
    if mode == "rules" or mode.startswith("rules-"):
        mode, fault = "copy", mode[len("rules-"):]
    fetch = shutil.copyfile
    if mode.startswith("child-"):
        fetch, mode = cp, mode[len("child-"):]
    recheck = mode == "recheck"
    if recheck:
        mode = "copy"
    early = ()
    if mode in ("pre-hash", "probe", "probe-pre-hash"):
        early, mode = mode, "copy"
    if mode == "copy-noenv":
        mode = "copy"
    elif os.environ.get("LEAN_ABORT_ON_PANIC") != "1":
        print("LEAN_ABORT_ON_PANIC is not 1", file=sys.stderr)
        sys.exit(2)
    a = dict(zip(args[::2], args[1::2]))
    lib, tc = pathlib.Path(a["--lib"]), pathlib.Path(a["--toolchain"])
    files = {}  # relative path -> (original, digest, code)
    manifest = pathlib.Path(a["--manifest"]).read_text().splitlines()
    if fault is not None:
        check_paths(manifest, fault)
    for line in manifest:
        digest, where, rel = line.split("\t")
        if where == "L" and rel == KREL:
            files[rel] = (lib / rel, digest, "BASE")
    mods = []
    for line in table_lines(a["--table"]):
        mod, path, digest = line.split("\t")
        mods.append(mod)
        files["/".join(components(mod)) + ".olean"] = (pathlib.Path(path), digest, "DIGEST")
    top = ["Thm"] if "Thm" in mods else mods  # the modules that are checked and probed
    stage = pathlib.Path(tempfile.mkdtemp(prefix="naive-"))
    for rel in files:
        (stage / rel).parent.mkdir(parents=True, exist_ok=True)

    def check(paths):
        for rel, p in paths.items():
            if sha(p) != files[rel][1]:
                refuse(files[rel][2], rel)

    originals = {rel: f[0] for rel, f in files.items()}
    staged = {rel: stage / rel for rel in files}
    if mode in ("reopen", "peek"):
        if mode == "peek":
            for p in originals.values():
                with open(p, "rb") as f:
                    f.read(8)
            time.sleep(SETTLE)
        check(originals)
        time.sleep(SETTLE)
        for rel, p in originals.items():
            fetch(p, staged[rel])  # the second open of the path
    elif mode == "load-first":
        for rel, p in originals.items():
            shutil.copyfile(p, staged[rel])
        time.sleep(SETTLE)
        check(originals)
    elif mode in ("link", "copy"):
        base = {rel: p for rel, p in originals.items() if files[rel][2] == "BASE"}
        if "probe" in early:
            for p in base.values():
                with open(p, "rb") as f:
                    f.read(8)
            time.sleep(SETTLE)
        if "pre-hash" in early:
            check(base)
            time.sleep(SETTLE)
        read = {}  # path -> its staged copy
        for rel, p in originals.items():
            if p in read:
                fetch(read[p], staged[rel])
            else:
                (os.link if mode == "link" else fetch)(p, staged[rel])
                read[p] = staged[rel]
        check(staged)
        if recheck:
            time.sleep(SETTLE)
            check(originals)
    else:
        sys.exit(3)
    if fault is not None:
        for line in table_lines(a["--table"]):
            mod, path = line.split("\t")[:2]
            check_name(mod, pathlib.Path(path), fault)
            check_parts(pathlib.Path(path), fault)

    env = {"LEAN_PATH": str(stage), "LEAN_SYSROOT": str(tc), "PATH": f"{tc}/bin"}

    def lean(*cmd):
        for _ in range(4):  # leanchecker 4.36.0 sometimes dies on a signal under load
            r = subprocess.run([str(c) for c in cmd], cwd=stage, env=env, capture_output=True, text=True)
            if r.returncode >= 0:
                break
        return r

    r = lean(tc / "bin/leanchecker", *top)
    if r.returncode:
        refuse("KERNEL", "leanchecker")
    if fault not in (None, "no-recursors"):
        r = lean(tc / "bin/lean", "--run", pathlib.Path(__file__).parent / "recursors.lean", fault or "none",
                 ",".join(top), *mods)
        if r.returncode:
            print(r.stdout + r.stderr, file=sys.stderr)
            sys.exit(3)
        if "LACKING " in r.stdout:
            refuse("KERNEL", " ".join(r.stdout.split()))
    (stage / "Probe.lean").write_text(PROBE.replace("{imports}", "".join(f"import {m}\n" for m in top)))
    r = lean(tc / "bin/lean", "Probe.lean")
    desc = [l for l in r.stdout.splitlines() if l.startswith("DESC ")]
    if r.returncode or not desc:
        print(r.stdout + r.stderr, file=sys.stderr)
        sys.exit(3)
    shutil.rmtree(stage)
    print(f"ACCEPTED {a['--fn']} {' '.join(desc[0][5:].split())}")


main()
