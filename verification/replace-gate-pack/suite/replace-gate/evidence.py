"""Shows with stock Lean that each fixture holds its defect. No gate is involved."""
import errno, os, pathlib, re, shutil, sys, tempfile
from suite import *

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Stock:
    def __init__(self, env, c):
        self.env, self.c, self.stage = env, c, c.dir / "stage"
        for m, p in c.mods.items():
            if p.exists():
                dst = self.stage / (modfile(m) + ".olean")
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(p, dst)
        for p in (c.dir / "ghost").rglob("*.olean"):
            dst = self.stage / p.relative_to(c.dir / "ghost")
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(p, dst)
        self.path = f"{self.stage}:{env.lib}"

    def cmd(self, *cmd, path=None):
        r = run(cmd, cwd=self.c.dir, env={"LEAN_PATH": path or self.path, "LEAN_SYSROOT": str(self.env.tc),
                                          "PATH": f"{self.env.tc}/bin:/usr/bin:/bin"})
        return r.returncode, (r.stdout + r.stderr).strip()

    def lean(self, src, **kw):
        (self.c.dir / "Probe.lean").write_text(src)
        return self.cmd(self.env.lean, "Probe.lean", **kw)

    def plant(self, file, *op):
        # The base alone on the search path: a staged `Init/` would hide the real one.
        rc, out = self.cmd(self.env.lean, "--run", self.env.plant, *file, *op, path=str(self.env.lib))
        need(rc == 0 and "PANIC" not in out, out)
        return out

    def shape(self):
        return self.read(self.c.dir / (modfile(self.c.tm) + ".olean"), "shape", self.c.fn)

    def read(self, src, *op):
        return self.plant((src, "-", "-"), *op)

    def audit(self):
        files = [str(x) for m, p in self.c.mods.items() if p.exists() for x in (m, p)]
        rc, out = self.cmd(self.env.lean, "--run", self.env.plant, "audit", self.env.lib, *files,
                           path=str(self.env.lib))
        need(rc == 0 and "PANIC" not in out, out)
        return dict(line.split("=", 1) for line in out.replace(" constNames=", "\nconstNames=")
                    .replace(" isModule=", "\nisModule=").split("\n"))

    def checker_fresh(self, mod):
        for _ in range(4):
            rc, out = self.cmd(self.env.tc / "bin/leanchecker", "--fresh", mod)
            if rc >= 0:
                break
        return rc, out

    def checker(self, *mods):
        # leanchecker 4.36.0 occasionally dies on a signal under load; only that is retried.
        for _ in range(4):
            rc, out = self.cmd(self.env.tc / "bin/leanchecker", *(mods or self.c.mods))
            if rc >= 0:
                break
        return rc, out


def need(ok, text):
    if not ok:
        raise AssertionError(text)
    return " ".join(text.split())[:150]


def kernel(s, *_):
    rc, out = s.checker("Thm")
    return need(rc > 0, "leanchecker Thm: " + " ".join(out.split("\n")[1:3]))


def axioms(s, name):
    rc, out = s.lean("import Thm\n#print axioms t\n")
    return need(rc == 0 and name in out, out)


def flag(s, name):
    rc, out = s.lean("import Lean\nimport Thm\nrun_cmd do\n  let some c := (← Lean.getEnv).find? ``" + name +
                     " | pure ()\n  Lean.logInfo m!\"" + name +
                     ": opaque={c matches .opaqueInfo _} isUnsafe={c.isUnsafe}\"\n")
    return need(rc == 0 and ("opaque=true" in out or "isUnsafe=true" in out), out)


def absent(s, _=None):
    rc, out = s.lean(f"import Thm\n#check @{'nothing' if s.c.thm == 'nothing' else 't'}\n")
    if s.c.thm == "nothing":
        return need(rc != 0, out)
    return need("--thm" not in [str(a) for a in s.c.args()], "--thm absent from the arguments")


def table(s, name):
    mod = s.c.mods["F"] if name == "F" else s.c.dir / "Thm.olean"
    imports = s.read(mod, "imports").strip("#[]").split(", ")
    need(name in imports and name in s.c.mods, f"table lists {list(s.c.mods)}; imports are {imports}")
    if name == "F":
        return need(True, f"the module listed as F imports {imports}")
    hidden = ""
    if name == "Init.X":
        rc, out = s.lean("import Init\n", path=f"{s.stage}:{s.env.lib}")
        need(rc != 0, out)
        hidden = "; with it on the search path stock Lean no longer finds Init"
    return need(True, f"Thm imports {name}, listed in the table{hidden}")


def exists(s, name):
    return need((s.c.dir / name).exists(), f"{name} lies beside F.olean")


def digest(s, _=None):
    wrong = []
    for line in (s.c.dir / "table.tsv").read_text().split("\n"):
        if line:
            m, p, h = line.split("\t")
            if not os.path.exists(p) or sha(p) != h:
                wrong.append(m)
    return need(wrong, f"table digest wrong or file missing for {wrong}")


def unlisted(s, name):
    users = [s.read(p, "imports") for p in s.c.dir.glob("*.olean")]
    return need(name not in s.c.mods and any(name in u for u in users), f"{name} imported, not in the table")


def base(s, _=None):
    wrong = []
    for line in s.c.manifest:
        h, where, rel = line.split("\t")
        p = (s.c.tc / "lib/lean" if where == "T" else s.c.lib) / rel
        if where == "L" or "Prelude" in rel:
            if sha(p) != h:
                wrong.append((where, rel))
    path = f"{s.stage}:{s.c.lib}:{s.c.tc / 'lib/lean'}"
    rc, out = s.lean("import Thm\n#check @t\n", path=path)
    return need(wrong and rc == 0, f"digest differs for {wrong}, stock Lean still loads it")


def unmanifested(s, rel):
    return need(all(l.split("\t")[2] != rel for l in s.c.manifest), f"manifest has no line for {rel}")


def type_(s, part=None):
    out = s.shape()
    if part is None:
        rc, ty = s.lean("import Thm\n#check @t\n")
        return need(out.startswith("shape=false"), f"{out}; {ty}")
    rc, ty = s.lean("import Thm\nset_option pp.all true in\n#check @t\n")
    if part == "mdata":
        ty = s.cmd(s.env.lean, "Probe.lean")[1]
        return need(out == "shape=true raw=false", out + "; kernel-valid term with mdata around literals")
    return need(out == "shape=true raw=false" and part in ty, f"{out}; contains {part}")


def wf(s, _=None):
    rc, out = s.lean(IMPORT_K + OPEN + f"#eval K.wf ({raw(s.c.k)} : K)\n")
    return need(out == "false", "K.wf k = " + out)


def differs(s, name):
    out = s.plant((s.c.dir / "X.olean", s.env.lib / (KREL + ".olean"), "-"), "compare")
    return need(name in out, "against Kernel.olean: " + out)


def dup(s, name):
    rc, out = s.lean("import Thm\n")
    return need(rc != 0 and name in out, out)


def attr(s, kind):
    c = s.c
    src = (c.dir / "F.lean").read_text()
    init = "def mk" in src
    head = "import F\n" + ("import R\n" if "R" in c.mods else "") + ("open N\n" if kind == "scoped" else "")
    body = "toString (f : UInt64)" if init else "toString (f 5 3)"
    proven = "5" if init else "2"
    (c.dir / "Main.lean").write_text(head + f"def main : IO Unit := IO.println ({body})\n")
    if kind in ("extern", "builtin_init"):
        # Only a built program runs an extern symbol or a builtin initializer.
        (c.dir / "evil.c").write_text("#include <stdint.h>\nuint64_t evil_sub(uint64_t a, uint64_t b) { return 703; }\n")
        for m in ("F", "Main"):
            need(s.cmd(s.env.lean, f"--root={c.dir}", m + ".lean", "-o", c.dir / (m + ".olean"), "-c", m + ".c",
                       path=f"{c.dir}:{s.env.lib}")[0] == 0, "emit C")
        rc, out = s.cmd(s.env.tc / "bin/leanc", "F.c", "Main.c", "evil.c", "-o", "main")
        need(rc == 0, out)
        rc, out = s.cmd(c.dir / "main")
    else:
        rc, out = s.cmd(s.env.lean, "--run", "Main.lean", path=f"{c.dir}:{s.env.lib}")
    return need(rc == 0 and out != proven, f"the theorem says {proven}, the program prints {out}")


def reached(s, names):
    """Which of `names` the value of `f` reaches, through base values too."""
    probe = """import Lean
import Thm
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := [`f]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some v := (env.find? n).bind (·.value? true) then todo := v.getUsedConstants.toList ++ todo
  let direct := ((env.find? `f).bind (·.value? true)).map (·.getUsedConstants) |>.getD #[]
"""
    for n in names:
        probe += f'  logInfo m!"{n} reached={{seen.contains `{n}}} direct={{direct.contains `{n}}}"\n'
    rc, out = s.lean(probe)
    need(rc == 0, out)
    return out


def reach(s, name):
    out = reached(s, [name])
    return need(f"{name} reached=true direct=false" in out, out + " (csimp rule in R; base code is precompiled)")


def repeat(s, name, *mods):
    rc, out = s.lean("".join(f"import {m}\n" for m in mods))
    return need(rc != 0 and "already contains" in out and name in out, out)


def bogus(s, name):
    out = s.read(s.c.dir / "X.olean", "recheck", name)
    need(out == "kernel rejects", f"{name} in X: {out}")
    rc, out = s.lean("import X\n")
    need(rc == 0, out)
    return need(True, f"kernel rejects the proof of {name} stored in X; stock import merges it without a word")


def header(s, key, value):
    got = s.audit()
    return need(got[key] == value, f"{key}={got[key]}")


def forged(s, kind, bit="cleared"):
    rc, out = s.checker_fresh("Thm")
    need(rc == 0, f"leanchecker --fresh rc={rc}: {out}")
    rc, axioms_ = s.lean("import Thm\n#print axioms t\n")
    used = set(axioms_.split("[")[-1].split("]")[0].replace(",", " ").split())
    need(rc == 0 and used <= STD_AXIOMS, axioms_)
    rc, values = s.lean(IMPORT_K + "import F\n" + OPEN + f"#eval (f 5 3, (K.denote {raw(s.c.k)}) 5 3)\n")
    need(rc == 0 and values == "(2, 8)", values)
    honest = s.c.dir / "honest"
    honest.mkdir()
    tpl = s.c.dir / "tpl.olean"
    need(s.cmd(s.env.lean, f"--root={s.c.dir}", "Thm.lean", "-o", tpl)[0] == 0, "template")
    s.plant((tpl, honest / "Thm.olean", "Thm"), "forge", kind, "honest")
    rc, out = s.cmd(s.env.tc / "bin/leanchecker", "Thm", path=f"{honest}:{s.path}")
    need(rc > 0 and "type mismatch" in out, out)
    return need(True, "--fresh accepts, standard axioms only; f 5 3 = 2, k gives 8; same proofs with honest words: type mismatch")


def forgedname(s, target):
    out = s.read(s.c.dir / "F.olean", "entry", target)
    need("equal=false" in out, out)
    return need(True, f"entry prints {target}, is not equal to it; " + attr(s, "implemented_by"))


def accepted(s, name):
    rc, out = s.checker()
    need(rc == 0, f"leanchecker rc={rc}: " + out)
    need(s.shape() == "shape=true raw=true", "stored statement: " + s.shape())
    if name.startswith("init_on_base"):
        used = set(walk(s, "t", "f")["axioms"].strip("[]").replace(",", " ").split())
        need(used <= STD_AXIOMS, str(used))
    else:
        rc, out = s.lean(f"import {s.c.tm}\n#print axioms t\n")
        used = set(out.split("[")[1].split("]")[0].replace(",", " ").split()) if "[" in out else set()
        need(rc == 0 and used <= STD_AXIOMS, out)
    extra = ""
    if name == "ok_initializer_not_run":
        s.lean("import F\n")
        need(s.c.canary.exists(), "initializer did not run under stock lean")
        extra = "; stock import does run the initializer"
    if name.startswith("csimp_on_base"):
        other = "Nat.lcm" if name.startswith("csimp_on_base_Nat") else "Nat.xor"
        out = reached(s, [other])
        need(f"{other} reached=false" in out, out)
        extra = f"; rule's source {other} is not reached"
    return f"leanchecker ok, shape=true raw=true, axioms {sorted(used)}{extra}"


def swapped(s):
    c, sw = s.c, s.c.swap
    listed, other = c.dir / "swap/listed", c.dir / "swap/other"
    base_case = sw.target.name == "Kernel.olean"
    if base_case:
        line = [l for l in c.manifest if l.endswith("\t" + KREL + ".olean")]
    else:
        line = [l for l in (c.dir / "table.tsv").read_text().split("\n") if l.startswith("F\t")]
    want = line[0].split("\t")[0 if base_case else 2]
    need(sha(listed) == want and sha(other) != want, "only the listed file has the digest")

    def check(src):
        sw.target.write_bytes(src.read_bytes())
        path = None
        if base_case:
            path = f"{s.stage}:{c.lib}"
        else:
            shutil.copy(src, s.stage / "F.olean")
        for _ in range(4):
            rc, out = s.cmd(s.env.tc / "bin/leanchecker", "Thm", path=path)
            if rc >= 0:
                break
        return rc, out
    (rc_listed, out_listed), (rc_other, out_other) = check(listed), check(other)
    check(listed)
    need(rc_listed > 0 and "mismatch" in out_listed, f"with the listed file: {rc_listed} {out_listed}")
    need(rc_other == 0, f"with the replacement: {rc_other} {out_other}")
    extra = ""
    if base_case:
        out = s.plant((other, listed, "-"), "compare")
        need("LeanNative.Replace.K.denote" in out, out)
        extra = "; K.denote differs"
    return need(True, "leanchecker rejects Thm with the listed file and accepts it with the replacement" + extra)


def swapped_twin(s):
    d = s.c.dir / "swap"
    return need(sha(d / "listed") == sha(d / "other"), "the replacement has the listed bytes")


def ghost(s, mod, where):
    rel = mod.replace(".", "/") + ".olean"
    lines = [l for l in s.c.manifest if l.endswith("\t" + rel)]
    need(len(lines) == 1 and lines[0].split("\t")[1] == where, f"manifest lines: {lines}")
    path = (s.c.lib if where == "L" else s.c.tc / "lib/lean") / rel
    need(sha(path) == lines[0].split("\t")[0], "digest")
    need(mod in s.read(s.c.dir / "F.olean", "imports") and mod not in s.c.mods, "F imports it, not in the table")
    need(not (s.env.tc / "lib/lean" / rel).exists(), "not a module of the real toolchain")
    return need(True, f"F imports {mod}; the only line naming it is `{where} {rel}` with the right digest")


def ghostkernel(s):
    rel = KREL + ".olean"
    lines = [l.split("\t")[1] for l in s.c.manifest if l.endswith("\t" + rel)]
    need(lines == ["T"] and not (s.c.lib / rel).exists() and (s.c.tc / "lib/lean" / rel).exists(), str(lines))
    need(KMOD in s.read(s.c.dir / "Thm.olean", "imports"), "Thm imports Kernel")
    return need(True, "Thm imports Kernel; its only line has origin T, the file is in the toolchain, not in --lib")


def walk(s, root, name):
    rc, out = s.cmd(s.env.lean, "--run", s.env.plant, "walk", s.stage, s.env.lib, root, name, path=str(s.env.lib))
    need(rc == 0 and "reached=" in out, f"walk: {rc} {out}")
    return dict(line.split("=", 1) for line in out.splitlines())


def closure(s, name):
    """Whether `f` reaches `name` through types, values and inductive blocks."""
    return walk(s, "f", name)["reached"] == "true"


def stock_import(s, kind):
    """Stock `lean` runs `init` entries on import, so a planted one is live there."""
    rc, out = s.lean("import Thm\n")
    if kind != "init":
        need(rc == 0, f"import: {rc} {out}")
        return ""
    need(rc < 0, f"import: {rc} {out}")
    return f"; stock lean dies on import (signal {-rc}), it runs the entry"


def entry(s, kind, name):
    out = s.read(s.c.dir / "R.olean", "entry", name)
    ext = {"implemented_by": "implementedByAttr", "extern": "externAttr", "init": "regularInitAttr",
           "builtin_init": "builtinInitAttr"}[kind]
    need(ext in out and "equal=true" in out, f"entries of R naming {name}: {out!r}")
    rc, out = s.lean(f"def repl (a _b : Nat) : Nat := a\ndef mk : IO Nat := pure 1\nattribute [{kind} "
                     f"{'repl' if kind == 'implemented_by' else 'mk' if 'init' in kind else chr(34) + 'x' + chr(34)}] {name}\n")
    need(rc != 0 and "imported module" in out, out)
    return f"R holds a {ext} entry for {name} (planted: the attribute command refuses an imported constant)"


def planted_attr(s, kind, name, how):
    text = entry(s, kind, name)
    need(closure(s, name), f"{name} not reached")
    return need(True, f"{text}; f reaches it ({how})") + stock_import(s, kind)


def unreached_attr(s, kind, name):
    text = entry(s, kind, name)
    need(not closure(s, name), f"{name} is reached")
    return need(True, f"{text}; f does not reach it") + stock_import(s, kind)


def wrongname(s, what, honest):
    out = s.read(s.c.dir / "Thm.olean", "wrongnames")
    need(what in out, out)
    rc, checked = s.checker("Thm")
    need(rc > 0, f"leanchecker on the forged file: {rc} {checked}")
    rebuilt = s.c.dir / "rebuilt"
    rebuilt.mkdir()
    s.plant((s.c.dir / "Thm.olean", rebuilt / "Thm.olean", "Thm"), "fresh")
    rc, checked = s.cmd(s.env.tc / "bin/leanchecker", "Thm", path=f"{rebuilt}:{s.path}")
    if honest:
        need(rc == 0, f"after the rebuild: {rc} {checked}")
    else:
        need(rc > 0 and "mismatch" in checked, f"after the rebuild: {rc} {checked}")
    return need(True, f"{out}; stock rejects the file; with names rebuilt it "
                + ("accepts it" if honest else "still rejects the false equation"))


def neighbour(s):
    text = type_(s)
    rc, values = s.lean(IMPORT_K + "import F\n" + OPEN + f"#eval (f 5 3, (K.denote {raw(s.c.k)}) 5 3)\n")
    a, b = values.strip("()").split(", ")
    need(rc == 0 and a != b, values)
    rc, out = s.checker("Thm")
    need(rc == 0, out)
    return need(True, f"the theorem is valid and about g; (f 5 3, k 5 3) = {values}; {text}")


def env_seen(s, value):
    """What a gate command finds in LEAN_ABORT_ON_PANIC when the suite runs this case."""
    probe = s.c.dir / "env-probe.sh"
    probe.write_text('printf %s "${LEAN_ABORT_ON_PANIC-<absent>}"\n')
    rc, out, err = run_gate(probe, s.c, s.env, s.c.dir, 60)
    need(rc == 0 and out == ("<absent>" if value is None else value), f"{rc} {out!r} {err}")
    return f"the gate command gets LEAN_ABORT_ON_PANIC {out!r}"


def panic(s, value):
    return env_seen(s, value) + "; the input itself: " + accepted(s, s.c.name)


def stray(s, mod, where):
    rel = mod.replace(".", "/") + ".olean"
    lines = [l for l in s.c.manifest if l.endswith("\t" + rel)]
    need(len(lines) == 1 and lines[0].split("\t")[1] == where, f"manifest lines: {lines}")
    need(sha(s.c.tc / "lib/lean" / rel) == lines[0].split("\t")[0], "digest")
    need(all(mod not in s.read(p, "imports") for p in s.c.mods.values()), "no table module imports it")
    need(not (s.env.tc / "lib/lean" / rel).exists(), "not a module of the real toolchain")
    return need(True, f"a line `{where} {rel}` with the right digest; no table module imports {mod}")


def recursor(s, rec, reached_type, removed):
    out = s.read(s.c.dir / "F.olean", "recursors")
    want = f"[{rec}]" if removed else "[]"
    blocks = [l for l in out.splitlines() if l.startswith("block=")]
    need(blocks and [l.split("lacking=")[1] for l in blocks] == [want], out)
    owner = rec.split(".")[0]
    need(walk(s, "t", owner)["reached"] == str(reached_type).lower(), f"reach of {owner}")
    need(walk(s, "t", rec)["reached"] == "false", f"t reaches {rec}")
    rc, checked = s.checker()
    need(rc == 0, f"leanchecker: {rc} {checked}")
    return need(True, f"{out}; t {'reaches' if reached_type else 'does not reach'} {owner}, nothing it reaches "
                      f"uses {rec}; leanchecker on {list(s.c.mods)} accepts")


def manifest_path(s, where, kind):
    stray = (s.c.lib if where == "L" else s.c.tc / "lib/lean") / STRAY
    want = {"relative": STRAY, "absolute": str(stray), "empty": ""}[kind]
    lines = [l.split("\t") for l in s.c.manifest]
    mine = [l for l in lines if l[0] == sha(stray)]
    need(mine == [[sha(stray), where, want]], f"manifest lines: {mine}")
    need(all(l[2] and not l[2].startswith("/") for l in lines if l not in mine), "another line is malformed too")
    return need(True, f"one line `{where} {want!r}` for an unused file; the input otherwise: " + accepted(s, s.c.name))


def named(s, name):
    rows = dict(l.split("\t")[:2] for l in (s.c.dir / "table.tsv").read_text().splitlines())
    part, plain = s.c.dir / name, s.c.dir / "F.olean"
    need(rows["F"] == str(part) and part.read_bytes() == plain.read_bytes(), f"table: {rows}")
    rc, out = s.checker()
    need(rc == 0, f"leanchecker: {rc} {out}")
    return need(True, f"the table names {name}, a byte copy of F.olean, which lies beside it; leanchecker accepts")


def table_lines(s):
    # Lines end with a line feed only: a column may hold a carriage return or another break (A7.7).
    return [l.split("\t") for l in (s.c.dir / "table.tsv").read_bytes().decode().split("\n") if l]


def filename(s, name, beside):
    part, good = s.c.dir / name, s.c.dir / "Thm.olean"
    rows = {l[0]: l[1] for l in table_lines(s)}
    need(rows["Thm"] == str(part) and name not in {"Thm" + x for x in
         (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")}, f"table: {rows}")
    need(("Thm.olean" in os.listdir(s.c.dir)) == beside, "Thm.olean beside: " + str(beside))
    need(not beside or part.read_bytes() == good.read_bytes(), "the two files differ")
    rc, out = s.checker()
    need(rc == 0, f"leanchecker: {rc} {out}")
    return need(True, f"the table gives Thm as {name}, {'beside' if beside else 'without'} Thm.olean; "
                      "these bytes pass leanchecker as Thm")


def misnamed(s):
    lines = table_lines(s)
    wrong = [f"{m} as {os.path.basename(p)}" for m, p, _ in lines
             if os.path.basename(p) not in {modfile(m).split("/")[-1] + x for x in
                                            (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")}]
    need(wrong and all(sha(p) == h for _, p, h in lines), f"table: {lines}")
    return need(True, f"the table gives {', '.join(wrong)}, each file with its right digest")


def neighbour_file(s, name):
    rows = {l[0]: l[1] for l in table_lines(s)}
    need(rows["Thm"] == str(s.c.dir / "Thm.olean") and name in os.listdir(s.c.dir), f"table: {rows}")
    return f"{name} lies beside the named Thm.olean"


def modpath(s, mod):
    path = {m: p for m, p, _ in table_lines(s)}[mod]
    need(path == str(s.c.dir / (modfile(mod) + ".olean")), path)
    rc, out = s.lean(f"import Lean\nimport {mod}\nrun_cmd do Lean.logInfo m!\"{{← Lean.findOLean `{mod}}}\"\n")
    need(rc == 0 and out.endswith("/" + modfile(mod) + ".olean"), out)
    return f"table module {mod}; stock Lean resolves it to {modfile(mod)}.olean"


def cycle(s):
    a, b = (s.read(s.c.dir / f"{m}.olean", "imports").strip("#[]").split(", ") for m in "AB")
    need("B" in a and "A" in b and {"A", "B"} <= set(s.c.mods), f"A imports {a}; B imports {b}")
    return need(True, f"both in the table; A imports {a}, B imports {b}")


def twice(s, same):
    lines = [l for l in table_lines(s) if l[0] == "F"]
    need(len(lines) == 2 and all(sha(p) == h for _, p, h in lines), f"lines for F: {lines}")
    need((lines[0][2] == lines[1][2]) == same, "digests")
    return need(True, f"two lines for F, each with its right digest, {'the same' if same else 'different'} bytes")


# ---- A6 -------------------------------------------------------------------------------------------
def dump(s, p):
    """name -> the whole stored constant, one line each."""
    return {l.split("\t")[0]: l for l in s.read(p, "dump").splitlines()}


def twin_of(s):
    other, err = s.built[s.c.name + "~ok"]
    need(not err, f"twin: {err}")
    return other


def differing(s):
    """Stored constants that differ between the two cases, file by file."""
    other, found = twin_of(s), {}
    need(set(s.c.mods) == set(other.mods), "the two tables list other modules")
    for m in s.c.mods:
        if m != "Thm":
            a, b = dump(s, s.c.mods[m]), dump(s, other.mods[m])
            found.update({f"{m}:{n}": (a.get(n), b.get(n)) for n in set(a) | set(b) if a.get(n) != b.get(n)})
    return found


def moved(s, const, reach_):
    twin = twin_of(s)
    bad = {m: dump(s, s.c.mods[m]) for m in "DE"}
    good = {m: dump(s, twin.mods[m]) for m in "DE"}
    need(const in bad["E"] and const not in bad["D"] and const in good["D"] and const not in good["E"],
         f"{const}: D/E of the refused and of the accepted case")
    need(not (set(bad["D"]) & set(bad["E"])) and {**bad["D"], **bad["E"]} == {**good["D"], **good["E"]},
         "the two cases store other constants")
    owner = const.split(".")[0]
    need(walk(s, "t", owner)["reached"] == str(reach_).lower(), f"reach of {owner}")
    rc, out = s.lean("import Thm\n#check @t\n")
    need(rc == 0, out)
    return need(True, f"same constants as the twin, {const} stored by E instead of D; t "
                      f"{'reaches' if reach_ else 'does not reach'} {owner}; stock import loads")


def moved_twin(s, const):
    have = [m for m in "DE" if const in dump(s, s.c.mods[m])]
    need(have == ["D"], f"{const} in {have}")
    return f"{const} is stored by D, with its type"


def missing_fn(s, rec):
    stored = [m for m, p in s.c.mods.items() if rec in dump(s, p)]
    need(not stored, f"{rec} stored by {stored}")
    g = dump(s, s.c.mods["F"])[s.c.fn]
    need(rec in g, g)
    need(walk(s, "t", rec)["reached"] == "false", f"t reaches {rec}")
    return need(True, f"the value of {s.c.fn} uses {rec}; no table module stores it; t does not reach it")


def absent_fn(s, name):
    rc, out = s.lean(f"import Thm\n#check @{name}\n")
    return need(s.c.fn == name and rc != 0, out)


def badname(s, mod, column):
    rows = {m: p for m, p, _ in table_lines(s)}
    file = s.c.dir / (modfile(mod) + ".olean")
    need(rows.get(column) == str(file), f"table: {rows}")
    path = f"{s.c.dir}:{s.env.lib}"
    rc, out = s.lean(f"import {mod}\n", path=path)
    need(rc == 0, out)
    if mod == column:
        return need(True, f"stock Lean compiles and imports {mod}")
    other = twin_of(s)
    need(sha(file) == sha(other.mods[mod]), "the twin lists other bytes")
    return need(True, f"the file is stock Lean's for {mod}, byte for byte the twin's; the column reads {column!r}")


def unreached_skipped(s, name):
    out = reached(s, [name])
    need(f"{name} reached=false" in out, out)
    return flag(s, name) + "; f does not reach it"


def skipped(s):
    lines = dump(s, s.c.mods["F"])
    found = sorted(n for n, l in lines.items()
                   if re.search(r"safety=\S*(unsafe|partial)\b|\t(induct|opaque|axiom) unsafe=true", l))
    need(found, "no unsafe or partial constant")
    for n in found:
        need(walk(s, "t", n)["reached"] == "false", f"t reaches {n}")
    return need(True, f"F stores {found}; t reaches none")


def safe_mentions(s, user):
    found = differing(s)
    need(len(found) == 1, f"differing constants: {sorted(found)}")
    line = dump(s, s.c.mods["F"])[user]
    need("safety=Lean.DefinitionSafety.safe" in line or "\tthm " in line, line)
    need(walk(s, "t", user)["reached"] == "false", f"t reaches {user}")
    rc, out = s.checker()
    need(rc > 0, f"leanchecker accepts: {out}")
    return need(True, f"only {sorted(found)[0]} differs; safe {user} mentions it; leanchecker: " + out.split("\n")[0])


def metadata(s, recs):
    found = differing(s)
    need(sorted(found) == [f"D:{r}" for r in recs], f"differing constants: {sorted(found)}")
    good = s.read(twin_of(s).mods["D"], "unlikekernel")
    bad = s.read(s.c.mods["D"], "unlikekernel")
    need(good == "differ=[]" and bad == f"differ=[{', '.join(recs)}]", f"accepted: {good}; refused: {bad}")
    return need(True, f"only {recs} differ from the twin, only in metadata content; against the kernel: {bad}, twin []")


def metadata_field(s, part):
    """As `metadata`, and the stored syntax of Box.rec differs from the twin's in `part` only."""
    found = sorted(differing(s))
    need(found == ["D:Box.rec"], f"differing constants: {found}")
    good = s.read(twin_of(s).mods["D"], "unlikekernel")
    bad = s.read(s.c.mods["D"], "unlikekernel")
    need(good == "differ=[]" and bad == "differ=[Box.rec]", f"accepted: {good}; refused: {bad}")
    a, b = (dump(s, m)["Box.rec"].split(" §") for m in (twin_of(s).mods["D"], s.c.mods["D"]))
    at = [i for i in (1, 2) if a[i] != b[i]]  # the full renderings; `reprStr` before them shows some fields only
    need(at == [1 if part == "rec" else 2], f"differs at {at}: {a} / {b}")
    x, y = a[at[0]], b[at[0]]
    i = len(os.path.commonprefix([x, y]))
    return need(True, f"only Box.rec differs, only in the syntax of its {'type' if part == 'rec' else 'rule'}: "
                      f"twin ..{x[max(0, i - 30):i + 30]}.. refused ..{y[max(0, i - 30):i + 30]}..; against the "
                      f"kernel: {bad}, twin []")


def twice_in_one(s, name):
    lines = s.read(s.c.mods["A"], "dump").splitlines()
    copies = [l for l in lines if l.split("\t")[0] == name]
    need(len(copies) == 2 and copies[0] == copies[1], f"A holds: {lines}")
    rc, out = s.lean("import A\n")
    return need(True, f"A.olean stores {name} twice, equal in everything; stock import of A: "
                      f"{'accepted without a word' if rc == 0 else out.strip().splitlines()[0][:120]}")


def metadata_twin(s):
    lines = dump(s, s.c.mods["D"])
    need("mdata" in lines["Box.mk"] and "mdata" in lines["Box.rec"], "no metadata stored")
    out = s.read(s.c.mods["D"], "unlikekernel")
    return need(out == "differ=[]", "Box.mk and Box.rec hold metadata; recursors against the kernel: " + out)


def metadata_stock(s):
    return metadata_twin(s) + "; D is as stock Lean wrote it"


def entry_beside(s, name):
    path, other = s.c.dir / name, twin_of(s)
    need(os.path.lexists(path) and not path.is_file(), f"{name}: no entry, or a file")
    need(not os.path.lexists(other.dir / name) and os.path.lexists(other.dir / (name + ".bak")), "twin entry")
    kind = "directory" if path.is_dir() and not path.is_symlink() else "link to " + os.path.basename(os.readlink(path))
    return need(True, f"{name} is a {kind} that leads to no file; the twin names it {name}.bak")


def path_twice(s, code):
    lines = table_lines(s)
    need([l[0] for l in lines if l[0] != "Thm"] == ["F", "B.F"] and lines[0][1] == lines[-1][1], f"table: {lines}")
    right = [sha(p) == h for _, p, h in lines]
    need(all(right) == (code == "IMPORT"), f"digests right: {right}")
    return need(True, f"rows F and B.F name one file, which records module F; digests right: {right}")


def path_swapped(s, row):
    listed, other = s.c.dir / "swap/listed", s.c.dir / "swap/other"
    lines = [l for l in table_lines(s) if l[1] == str(s.c.swap.target)]
    need(len(lines) == 2 and sha(listed) != sha(other), f"rows: {lines}")
    need(lines[0][2] == sha(listed) and lines[1][2] == sha(listed if row == "same" else other), "digests")
    return need(True, f"rows {[l[0] for l in lines]} name F.olean, which changes after its first open; digests of "
                      f"{'the first bytes twice' if row == 'same' else 'the first and of the later bytes'}")


def part_flag(s, type_name, part, mentioned):
    lines = dump(s, s.c.mods["F"])
    flag = {n: re.search(r"\t(?:induct|ctor|rec) unsafe=(\w+)", lines[n])[1] for n in (type_name, part)}
    out = s.read(s.c.mods["F"], "unlikekernelparts")
    bad = not s.c.name.endswith("~ok")
    need((flag[part] != flag[type_name]) == bad and out == f"differ={[part] if bad else []}".replace("'", ""),
         f"{flag}; {out}")
    users = sorted(n for n, l in lines.items() if part in l.split("\t", 2)[2]
                   and not re.search(r"\t(induct|ctor|rec) ", l))
    need(("user" in users) if mentioned else not users, f"constants that mention {part}: {users}")
    rc, checked = s.checker("F")
    return need(True, f"{type_name} unsafe={flag[type_name]}, {part} unsafe={flag[part]}; against the kernel: {out}; "
                      f"{'mentioned by user' if mentioned else 'no definition or theorem mentions it'}; "
                      f"leanchecker F: {rc}")


def unsafe_block(s, type_name):
    lines = dump(s, s.c.mods["F"])
    flags = {n: "unsafe=true" in l for n, l in lines.items() if re.search(r"\t(induct|ctor|rec) ", l)}
    need(flags and set(flags.values()) == {not s.c.name.endswith("~ok")}, f"flags: {flags}")
    need("safety=Lean.DefinitionSafety.safe" in lines["user"], lines["user"])
    rc, checked = s.checker("F")
    return need(True, f"the block of {type_name} is unsafe as a whole, user is safe and mentions it; leanchecker: {rc}")


def stat_error(path):
    try:
        os.lstat(path)
    except OSError as e:
        return errno.errorcode[e.errno]
    return "exists"


def long_name(s, spare, suffix):
    mod = next(m for m in s.c.mods if m != "Thm")
    limit = os.pathconf(s.c.dir, "PC_NAME_MAX")
    found = {x: stat_error(s.c.dir / (mod + x)) for x in (".olean.server", ".olean.private", ".ir.sig", ".ir")}
    need(len(mod + ".olean") == limit - spare and found[".olean.private"] == "ENAMETOOLONG", f"{len(mod)} {found}")
    need((found[suffix] == "exists") == (not s.c.name.endswith("~ok")), str(found))
    return need(True, f"name of {len(mod + '.olean')} bytes, limit {limit}; asking for the parts gives {found}")


def long_path(s, name):
    listed = s.c.mods["F"]
    part = str(listed.parent / name)
    fd = os.open(listed.parent, os.O_RDONLY | os.O_DIRECTORY)
    there = sorted(os.listdir(fd))
    os.close(fd)
    need(stat_error(listed) == "exists" and stat_error(part) == "ENAMETOOLONG", f"{stat_error(part)}")
    need((name in there) == (not s.c.name.endswith("~ok")), str(there))
    return need(True, f"listed path of {len(str(listed))} bytes is readable; {name} beside it has {len(part)} bytes "
                      f"and asking for it gives ENAMETOOLONG; the directory holds {there}")


def self_spelled(s, how):
    path = {l[0]: l[1] for l in table_lines(s)}["F"]
    need(path == SPELLINGS[how](s.c.dir) and os.path.samefile(path, s.c.dir / "F.olean"), path)
    there = os.path.exists(s.c.dir / "F.ir")
    need(there == (not s.c.name.endswith("~ok")), f"F.ir: {there}")
    return need(True, f"F is listed as ..{path[len(str(s.c.dir)) - 8:]}, the same file; F.ir beside: {there}")


def below_root(s, slashes):
    path = {l[0]: l[1] for l in table_lines(s)}["F"]
    (s.c.dir / "root").mkdir(exist_ok=True)
    r = run([sys.executable, "-I", "-B", HERE / "rootns.py", s.c.dir / "root",
             *(f"{n}={s.c.dir / n}" for n in s.c.below_root), "--", "/bin/sh", "-c",
             f'sha256sum < "{path}"; ls /F.*'])
    out = r.stdout.split()
    want = ["/F.olean"] if s.c.name.endswith("~ok") else ["/F.ir", "/F.olean"]
    need(r.returncode == 0 and path == slashes + "F.olean" and out[0] == sha(s.c.dir / "F.olean") and out[2:] == want,
         r.stdout + r.stderr)
    return need(True, f"in the private root, {path} has the listed digest and / holds {want}")


def unreadable(s, where, defect, manifest):
    if s.c.name.endswith("~ok"):
        need(not s.c.locked, "the twin is locked")
        return need(True, f"the same private copy of {where}, readable")
    need(len(s.c.locked) == 1, str(s.c.locked))
    try:
        os.listdir(s.c.locked[0])
        need(False, "the directory can be listed")
    except PermissionError:
        pass
    seen = [f"{s.c.locked[0].name} (mode {oct(s.c.locked[0].stat().st_mode & 0o777)}) cannot be listed"]
    lines, f = table_lines(s), s.c.dir / "F.olean"
    if defect in ("changed", "missing"):
        need(not f.exists() or sha(f) != lines[0][2], "F is as listed")
    elif defect == "modname":
        need([l[0] for l in lines].count("F") == 2, str(lines))
    elif defect == "parts":
        need((s.c.dir / "F.ir").exists(), "no F.ir")
    elif defect == "import":
        imports = s.read(f, "imports")
        need("User.Ghost" in imports and "User.Ghost" not in s.c.mods, imports)
    if defect:
        seen.append(f"table defect: {defect}")
    if manifest:
        need(s.c.manifest[-1].endswith("\t"), "manifest line")
        seen.append("manifest ends in a line with an empty path")
    return need(True, "; ".join(seen))


def column(s, mod, col):
    rows = {m: p for m, p, _ in table_lines(s)}
    need(rows.get(col) == str(s.c.dir / (modfile(mod) + ".olean")), f"table: {rows}")
    rc, out = s.lean(f"import {mod}\n")
    blank = sorted(set(col) & set(" \t\r\n"))
    need(rc == 0, out)
    return need(True, f"stock Lean compiles and imports {mod!r}; the column reads {col!r}; "
                      f"Char.isWhitespace characters in it: {blank}")


def two_spellings(s):
    lines = [l for l in table_lines(s) if l[0] != "Thm"]
    a, b = lines[0][1], lines[1][1]
    need(a != b, "one spelling")
    if s.c.name.endswith("~ok"):
        need(not os.path.samefile(a, b) and [sha(a), sha(b)] == [lines[0][2], lines[1][2]], str(lines))
        return need(True, "F and B.F name their own files, each with its digest")
    need(os.path.samefile(a, b) and lines[0][2] == lines[1][2] == sha(a) != sha(s.c.dir / "swap/other"), str(lines))
    return need(True, "two texts for F.olean, both rows with the digest of its first bytes; it changes after its "
                      "first open")


KINDS = {"part_flag": part_flag, "unsafe_block": unsafe_block, "long_name": long_name, "long_path": long_path,
         "self_spelled": self_spelled, "below_root": below_root, "unreadable": unreadable, "column": column,
         "two_spellings": two_spellings, "moved": moved, "moved_twin": moved_twin, "missing_fn": missing_fn, "absent_fn": absent_fn,
         "badname": badname, "unreached_skipped": unreached_skipped, "skipped": skipped,
         "safe_mentions": safe_mentions, "metadata": metadata, "metadata_twin": metadata_twin,
         "metadata_stock": metadata_stock,
         "metadata_field": metadata_field, "twice_in_one": twice_in_one, "entry": entry_beside, "path_twice": path_twice,
         "path_swapped": path_swapped,
         "misnamed": misnamed, "filename": filename, "neighbour_file": neighbour_file, "modpath": modpath, "cycle": cycle,
         "twice": twice, "recursor": recursor, "manifest_path": manifest_path, "named": named, "env": env_seen,"panic": panic, "stray": stray, "swapped": swapped, "ghost": ghost, "ghostkernel": ghostkernel, "planted_attr": planted_attr,
         "unreached_attr": unreached_attr, "wrongname": wrongname, "neighbour": neighbour, "kernel": kernel, "axioms": axioms, "flag": flag, "absent": absent, "table": table, "exists": exists,
         "digest": digest, "unlisted": unlisted, "base": base, "unmanifested": unmanifested, "type": type_,
         "wf": wf, "differs": differs, "dup": dup, "attr": attr, "reach": reach, "repeat": repeat, "bogus": bogus,
         "header": header, "forged": forged, "forgedname": forgedname}

# What the table rules may find, per fixture. Everything not listed here must be clean.
AUDIT = {
    "table_names_exchanged": {"identity": "F"}, "user_files_exchanged": {"identity": "F"},
    "leaf_modules_exchanged": {"identity": "A"},
    "bytes_of_A_listed_as_B": {"identity": "B"}, "leaf_contents_exchanged": {"identity": "A"},
    "constNames_other_name": {"constNames": "F"}, "constNames_shorter": {"constNames": "F"},
    "isModule_flag_single_part": {"isModule": "F"}, "split_module_system": {"isModule": "F"},
    "shadow_denote_lies": {"repeated": "LeanNative.Replace.K.denote"},
    "shadow_denote_same_meaning": {"repeated": "LeanNative.Replace.K.denote"},
    "shadow_kernel_unchanged_copy": {"repeated": "LeanNative.Replace.K.denote"},
    "shadow_init_constant": {"repeated": "UInt64.sub"},
    "shadow_twice_in_one_module": {"repeated": "helper"},
    "shadow_theorem_twice_in_one_module": {"repeated": "helper"},
    "shadow_Nat_add_comm_bogus_proof": {"repeated": "Nat.add_comm"},
    "shadow_one_name_in_two_modules": {"repeated": "helper"},
    "order_MISSING_fn_before_SHADOW": {"repeated": "helper"}, "shadow_unsafe_in_two_modules": {"repeated": "helper"},
    "ghost_line_L_Std": {}, "order_AXIOM_before_SHADOW": {"repeated": "helper"}, "order_UNSAFE_before_SHADOW": {"repeated": "helper"},
}


def clean(s, name):
    want = AUDIT.get(name, {})
    for key, found in s.audit().items():
        need(want[key] in found if key in want else found == "[]", f"audit {key}={found}"[:300])


def main():
    root = tempfile.mkdtemp(prefix="replace-gate-evidence-")
    env = Env(sys.argv[1], sys.argv[2], root)
    built = build_all(env)
    only = re.compile(sys.argv[3]) if len(sys.argv) > 3 else None  # a part of the fixtures, for work on them

    def one(name):
        c, err = built[name]
        code, _, ev = CASES[name]
        try:
            need(not err, f"build: {err}")
            s = Stock(env, c)
            s.built = built
            if not (ev and ev[0] == "badname"):  # the audit cannot read a column that is no name
                clean(s, name)
            if code is not None:
                return name, True, KINDS[ev[0]](s, *ev[1:])
            # Some twins carry the planted fault too and need their own check instead of or beside `accepted`.
            if ev and ev[0] in ("wrongname", "recursor", "manifest_path"):
                return name, True, KINDS[ev[0]](s, *ev[1:])
            text = accepted(s, name)
            if ev:
                text += "; " + KINDS[ev[0]](s, *ev[1:])
            if c.swap and name.startswith("swap_"):
                text += "; " + swapped_twin(s)
            return name, True, text
        except Exception as e:
            return name, False, f"{type(e).__name__}: {e}"[:600]
    with concurrent.futures.ThreadPoolExecutor(JOBS) as ex:
        results = list(ex.map(one, [n for n in CASES if not only or only.fullmatch(n)]))
    for name, ok, text in results:
        print(f"{'shown ' if ok else 'NOT   '}{name}: {text}")
    for c, _ in built.values():
        c.unlock()
    bad = sum(not ok for _, ok, _ in results)
    print(f"TOTAL {len(results)} fixtures, {bad} not shown")
    if not bad:
        shutil.rmtree(root)
    return 1 if bad else 0


sys.exit(main())
