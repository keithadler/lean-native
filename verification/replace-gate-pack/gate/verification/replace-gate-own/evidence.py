"""Shows with stock Lean that each fixture holds its defect. No gate is involved."""
import os, pathlib, shutil, sys, tempfile
from suite import *

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Stock:
    def __init__(self, env, c):
        self.env, self.c, self.stage = env, c, c.dir / "stage"
        for m, p in c.mods.items():
            if p.exists():
                dst = self.stage / (m.replace(".", "/") + ".olean")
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
        src, dst, mod = file
        rc, out = self.cmd(self.env.lean, "--run", self.env.plant, src, dst, mod, *op, path=str(self.env.lib))
        need(rc == 0 and "PANIC" not in out, out)
        return out

    def shape(self):
        return self.plant((self.c.dir / "Thm.olean", "-", "-"), "shape", self.c.fn)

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
    imports = s.plant((mod, "-", "-"), "imports").strip("#[]").split(", ")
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
    users = [s.plant((p, "-", "-"), "imports") for p in s.c.dir.glob("*.olean")]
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


def clash(s, *mods):
    rc, out = s.lean("".join(f"import {m}\n" for m in mods))
    return need(rc != 0 and "already contains" in out, out)


def unnoticed(s, mod):
    names = s.plant((s.c.mods[mod], "-", "-"), "names")
    rc, out = s.checker(mod)
    return need(rc == 0 and "Nat.add_comm" in names, f"proof of Nat.add_comm is True.intro, leanchecker {mod}: rc={rc} {out}")


def forged_(s, _=None):
    rc, out = s.checker("--fresh", "Thm")
    need(rc == 0, "leanchecker --fresh Thm: " + out)
    # `#print axioms` reads a list stored when the module was compiled, before the planting: walk instead.
    rc, ax = s.lean("""import Lean
import Thm
open Lean
partial def walk (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  let some c := env.find? n | return
  if c matches .axiomInfo _ then modify fun (s, a) => (s, a.push n)
  for m in c.getUsedConstantsAsSet do walk env m
run_cmd do
  let env ← getEnv
  let some c := env.find? `boom | throwError "no boom"
  let (_, _, axs) := (do walk env `boom; walk env `t : StateM _ Unit).run ({}, #[])
  logInfo m!"False: {c.type.isConstOf ``False}; axioms {axs}"
""")
    need(rc == 0 and "False: true; axioms" in ax, ax)
    used = set(re.findall(r"[\w.]+", ax.split("axioms")[1]))
    need(used <= STD_AXIOMS, ax)
    rc, out = s.lean(f"import Thm\n{OPEN}#eval (f 5 3, K.denote {raw(s.c.k)} 5 3)\n")
    return need(rc == 0 and out == "(2, 8)",
                f"leanchecker --fresh accepts boom : False and t, axioms {sorted(used)}; f 5 3 and K.denote k 5 3 are {out}")


def header(s, op, want):
    out = s.plant((s.c.mods["F"], "-", "F"), op)
    return need(want in out, out)


def attr(s, kind):
    c = s.c
    init = "def mk" in (c.dir / "F.lean").read_text()
    head = "import F\n" + ("import R\n" if "R" in c.mods else "") + ("open N\n" if kind == "scoped" else "")
    body = "toString (f : UInt64)" if init else "toString (f 5 3)"
    proven = "5" if init else "2"
    (c.dir / "Main.lean").write_text(head + f"def main : IO Unit := IO.println ({body})\n")
    if kind in ("extern", "builtin_init"):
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


def accepted(s, name):
    rc, out = s.checker()
    need(rc == 0, f"leanchecker rc={rc}: " + out)
    need(s.shape() == "shape=true raw=true", "stored statement: " + s.shape())
    rc, out = s.lean("import Thm\n#print axioms t\n")
    used = set(out.split("[")[1].split("]")[0].replace(",", " ").split()) if "[" in out else set()
    need(rc == 0 and used <= STD_AXIOMS, out)
    extra = ""
    if name == "ok_initializer_not_run":
        s.lean("import F\n")
        need(s.c.canary.exists(), "initializer did not run under stock lean")
        extra = "; stock import does run the initializer"
    if name.startswith(("shadow_denote", "shadow_unchanged")) and name.endswith("~ok"):
        out = s.plant((s.c.dir / "X.olean", "-", "-"), "names")
        need("My.Copy.K.denote" in out and "LeanNative" not in out, out)
        extra = "; every name in X lies under My.Copy"
    return f"leanchecker ok, shape=true raw=true, axioms {sorted(used)}{extra}"


KINDS = {"kernel": kernel, "axioms": axioms, "flag": flag, "absent": absent, "table": table, "exists": exists,
         "digest": digest, "unlisted": unlisted, "base": base, "unmanifested": unmanifested, "type": type_,
         "clash": clash, "unnoticed": unnoticed, "forged": forged_, "header": header, "wf": wf, "differs": differs, "dup": dup, "attr": attr}


def main():
    root = tempfile.mkdtemp(prefix="replace-gate-evidence-")
    env = Env(sys.argv[1], sys.argv[2], root)
    built = build_all(env)

    def one(name):
        c, err = built[name]
        code, _, ev = CASES[name]
        try:
            need(not err, f"build: {err}")
            s = Stock(env, c)
            if code is None:
                return name, True, accepted(s, name)
            return name, True, KINDS[ev[0]](s, *ev[1:])
        except Exception as e:
            return name, False, f"{type(e).__name__}: {e}"[:600]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 2) as ex:
        results = list(ex.map(one, CASES))
    for name, ok, text in results:
        print(f"{'shown ' if ok else 'NOT   '}{name}: {text}")
    bad = sum(not ok for _, ok, _ in results)
    print(f"TOTAL {len(results)} fixtures, {bad} not shown")
    if not bad:
        shutil.rmtree(root)
    return 1 if bad else 0


sys.exit(main())
