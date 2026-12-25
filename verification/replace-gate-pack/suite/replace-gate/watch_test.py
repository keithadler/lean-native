"""Tests of the trigger alone (swap.py, A7.3): no Lean and no gate.

Each program runs under `swap.py` while another process reads the file all the time. It prints what it reads at
each step; `old` turns into `new` exactly at the point where the trigger must fire.
`watch_test.py --under-tracer <absolute path> <argument>...` only runs that command under a tracer.
"""
import json, os, pathlib, signal, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.append(str(HERE))
from swap import CannotWatch, Swap, _ptrace  # noqa: E402

PRELUDE = """import ctypes, os, subprocess, sys, threading, time
T = sys.argv[1]
libc = ctypes.CDLL(None, use_errno=True)
libc.fopen.restype = ctypes.c_void_p
libc.fclose.argtypes = [ctypes.c_void_p]
libc.fileno.argtypes = [ctypes.c_void_p]

def take(fd):
    print(os.pread(fd, 3, 0).decode(), flush=True)

def plain():
    fd = os.open(T, os.O_RDONLY)
    take(fd)
    os.close(fd)
"""
# name -> (nth, in_place, program, expected output)
TESTS = {}


def test(name, nth, in_place, expect, program):
    TESTS[name] = (nth, in_place, PRELUDE + program, expect.split())


# The descriptor that fires keeps the old bytes (rename); the next open sees the new ones.
for _name, _open in (
        ("open", "libc.syscall(2, T.encode(), 0) if os.uname().machine == 'x86_64' else libc.open(T.encode(), 0)"),
        ("openat", "libc.syscall(257 if os.uname().machine == 'x86_64' else 56, -100, T.encode(), 0)"),
        ("openat2", "libc.syscall(437, -100, T.encode(), (ctypes.c_uint64 * 3)(0, 0, 0), 24)"),
        ("fopen", "libc.fileno(libc.fopen(T.encode(), b'r'))")):
    test(_name, 1, False, "old new", f"fd = {_open}\ntake(fd)\nplain()\n")
    test(_name + "_second", 2, False, "old old new", f"plain()\nfd = {_open}\ntake(fd)\nplain()\n")

test("thread", 1, False, "old new", "t = threading.Thread(target=plain)\nt.start()\nt.join()\nplain()\n")
for _tool in ("cp", "sha256sum"):
    test("child_" + _tool, 1, False, "new",
         f"subprocess.run(['/bin/{_tool}' if '{_tool}' == 'cp' else '/usr/bin/{_tool}', T]"
         f" + (['copy'] if '{_tool}' == 'cp' else []), env={{}}, stdout=subprocess.DEVNULL, check=True)\nplain()\n")
test("grandchild", 1, False, "old new", "subprocess.run(['/bin/sh', '-c', 'head -c3 \"$0\"; echo', T], check=True)\nplain()\n")
test("o_path_does_not_count", 1, False, "old new", "os.close(os.open(T, os.O_PATH))\nplain()\nplain()\n")

test("close", 1, True, "old new", "plain()\nplain()\n")
test("second_close", 2, True, "old old new", "plain()\nplain()\nplain()\n")
test("dup_keeps_it_open", 1, True, "old old new",
     "a = os.open(T, os.O_RDONLY)\nb = os.dup(a)\ntake(a)\nos.close(a)\ntake(b)\nos.close(b)\nplain()\n")
test("mapping_keeps_it_open", 1, True, "old same changed new",
     "libc.mmap.restype = ctypes.c_void_p\n"
     "libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_long]\n"
     "libc.munmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t]\n"
     "def mark():\n    s = os.stat(T)\n    return s.st_ino, s.st_mtime_ns, s.st_ctime_ns\n"
     "before = mark()\na = os.open(T, os.O_RDONLY)\nm = libc.mmap(None, 3, 1, 2, a, 0)\nos.close(a)\n"
     "print(ctypes.string_at(m, 3).decode())\nprint('same' if mark() == before else 'changed')\n"
     "libc.munmap(m, 3)\nprint('same' if mark() == before else 'changed')\nplain()\n")
test("exit_releases", 1, True, "new",
     "subprocess.run([sys.executable, '-I', '-c', 'import os,sys; os.open(sys.argv[1], 0); os._exit(0)', T], check=True)\n"
     "plain()\n")
test("exec_releases", 1, True, "new",
     "subprocess.run([sys.executable, '-I', '-c', 'import os,sys; os.open(sys.argv[1], 0); "
     "os.execv(\"/bin/true\", [\"true\"])', T], check=True)\nplain()\n")
test("writer_is_no_release", 2, True, "old old new",
     "os.close(os.open(T, os.O_WRONLY))\nplain()\nplain()\nplain()\n")
# The file stays open while many processes with many threads end, which is when /proc refuses to show them.
test("exiting_processes", 1, True, "old new",
     "die = 'import os, threading, time\\n[threading.Thread(target=time.sleep, args=(60,)).start() for i in range(24)]\\n"
     "os._exit(0)'\na = os.open(T, os.O_RDONLY)\nfor i in range(60):\n"
     "    subprocess.run([sys.executable, '-I', '-S', '-c', die], check=True)\ntake(a)\nos.close(a)\nplain()\n")
test("io_uring_refused", 1, False, "38 old",
     "r = libc.syscall(425, 4, (ctypes.c_uint32 * 30)())\nprint(ctypes.get_errno() if r == -1 else 'made')\nplain()\n")


def run(d, nth, in_place, program, env=None, outer=None):
    for name, text in (("old", "old"), ("new", "new")):
        (d / name).write_text(text)
    swap = Swap(d / "target", d / "old", d / "new", nth, in_place)
    swap.arm()
    stranger = subprocess.Popen([sys.executable, "-I", "-B", str(HERE / "stranger.py"), str(d / "target")],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    stranger.stdout.readline()
    env = dict(os.environ) if env is None else env
    argv = swap.wrap([sys.executable, "-I", "-c", program, str(d / "target")], env)
    r = (outer or (lambda a: subprocess.run(a, capture_output=True, text=True, timeout=120, env=env, cwd=d)))(argv)
    reads = int(stranger.communicate()[0].split()[-1])
    return swap, r, reads


def under_a_tracer(argv):
    """Runs `argv` with a tracer above it, so that it cannot trace: the machine where the method does not work."""
    helper = os.fork()  # its own process, so that waiting for any child sees the traced ones only
    if helper:
        os.waitpid(helper, 0)
        return
    go_r, go_w = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(go_w)
        os.read(go_r, 1)
        os.execv(argv[0], argv)
    _ptrace(0x4206, pid, 0, 0x2 | 0x4 | 0x8 | 0x100000)  # SEIZE, following every child
    os.write(go_w, b"g")
    while True:
        try:
            tid, status = os.waitpid(-1, 0x40000000)
        except ChildProcessError:
            break
        if os.WIFSTOPPED(status):
            sig, event = os.WSTOPSIG(status), status >> 16
            try:
                _ptrace(7, tid, 0, 0 if event or sig in (signal.SIGTRAP, signal.SIGSTOP) else sig)
            except ProcessLookupError:
                pass
    os._exit(0)


def main():
    if sys.argv[1:2] == ["--under-tracer"]:  # for swapcheck.sh: a run of the suite on such a machine
        under_a_tracer(sys.argv[2:])
        return 0
    bad = 0

    def show(name, ok, text):
        nonlocal bad
        bad += not ok
        print(f"{'ok  ' if ok else 'FAIL'}  {name}: {text}", flush=True)

    with tempfile.TemporaryDirectory(prefix="watch-test-") as tmp:
        d = pathlib.Path(tmp)
        for name, (nth, in_place, program, expect) in TESTS.items():
            swap, r, reads = run(d, nth, in_place, program)
            try:
                fired = swap.disarm()
            except CannotWatch as e:
                show(name, False, str(e))
                continue
            got = r.stdout.split()
            show(name, got == expect and fired and r.returncode == 0 and reads >= 100,
                 f"read {got}, want {expect}; fired {fired}; stranger read {'often' if reads >= 100 else reads}"
                 + (f"; {r.stderr[-300:]}" if r.stderr else ""))

        env = {"PATH": "/nonexistent", "LANG": "C.UTF-8", "ONLY": "this"}
        swap, r, _ = run(d, 1, False, "import json, os\nprint(json.dumps(dict(os.environ)))\n"
                         "print(os.getsid(0) == os.getpid(), os.getcwd())\nopen(__import__('sys').argv[1]).close()\n", env)
        lines = r.stdout.splitlines()
        show("environment_unchanged", swap.disarm() and json.loads(lines[0]) == env and lines[1] == f"True {d.resolve()}",
             r.stdout.strip())

        swap, r, _ = run(d, 1, False, "import os, signal\nos.kill(os.getpid(), signal.SIGSEGV)\n")
        swap.disarm()
        show("death_by_signal_is_passed_on", r.returncode == -signal.SIGSEGV, f"exit {r.returncode}")

        swap, _, _ = run(d, 1, False, PRELUDE + "plain()\n", outer=under_a_tracer)
        try:
            show("cannot_trace_is_an_error", False, f"fired {swap.disarm()}")
        except CannotWatch as e:
            show("cannot_trace_is_an_error", "cannot trace" in str(e) and (d / "target").read_text() == "old", str(e))

        swap, r, _ = run(d, 1, False, PRELUDE + "libc.ptrace(0, 0, 0, 0)\nplain()\n")
        try:
            show("gate_that_traces_is_an_error", False, f"fired {swap.disarm()}")
        except CannotWatch as e:
            show("gate_that_traces_is_an_error", "traces" in str(e), str(e))
    print(f"WATCH {len(TESTS) + 4} tests, {bad} failed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
