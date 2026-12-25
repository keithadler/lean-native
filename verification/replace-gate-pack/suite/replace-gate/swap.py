"""Replaces one file while the gate runs, triggered by opens and closes of the gate's own processes (A7.3).

The suite starts `swap.py <spec> -- <gate command>`. This process is the parent of the gate and traces it and all
its descendants with ptrace (no root, no environment variable, nothing preloaded). A seccomp filter makes them
stop only at the system calls that matter. A thread stays stopped at the end of an open or close until the file
has been replaced. No other process on the machine is looked at.

What a traced gate can notice: its parent is this process; /proc/*/status names a tracer, a seccomp filter and
NoNewPrivs (so a set-id program would not get its rights: that ends the run with an error); it cannot trace
processes itself; io_uring_setup fails with ENOSYS (an open made through a ring would not be seen); it runs
slower. Where whose open it was cannot be told, the run ends with an error (`CannotWatch`), never with a result.
"""
import ctypes, json, os, pathlib, platform, shutil, signal, stat, struct, sys

_libc = ctypes.CDLL(None, use_errno=True)
_libc.ptrace.restype = ctypes.c_long
_libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
_libc.syscall.restype = ctypes.c_long

CONT, SYSCALL = 7, 24
SEIZE, INTERRUPT, LISTEN, GETEVENTMSG, GET_SYSCALL_INFO = 0x4206, 0x4207, 0x4208, 0x4201, 0x420e
# TRACESYSGOOD | TRACEFORK | TRACEVFORK | TRACECLONE | TRACEEXEC | TRACESECCOMP | EXITKILL
OPTIONS = 0x1 | 0x2 | 0x4 | 0x8 | 0x10 | 0x80 | 0x100000
EVENT_FORK, EVENT_VFORK, EVENT_CLONE, EVENT_EXEC, EVENT_SECCOMP, EVENT_STOP = 1, 2, 3, 4, 7, 128
WALL, O_PATH, CLONE_UNTRACED, ENOSYS = 0x40000000, 0o10000000, 0x00800000, 38
PIDFD_OPEN, PIDFD_GETFD, KCMP_FILE = 434, 438, 0

_COMMON = {425: "io_uring_setup", 435: "clone3", 436: "close_range", 437: "openat2"}
PR_SET_SECCOMP, PR_SET_NO_NEW_PRIVS, SECCOMP_MODE_FILTER = 22, 38, 2
RET_TRACE, RET_ERRNO, RET_ALLOW = 0x7ff00000, 0x00050000, 0x7fff0000
ARCHES = {  # machine -> (AUDIT_ARCH, number of kcmp, numbers of the system calls that matter)
    "x86_64": (0xc000003e, 312, {2: "open", 3: "close", 9: "mmap", 11: "munmap", 25: "mremap", 32: "dup",
                                 33: "dup2", 56: "clone", 59: "execve", 72: "fcntl", 85: "creat", 101: "ptrace",
                                 257: "openat", 292: "dup3", 304: "open_by_handle_at", 322: "execveat", **_COMMON}),
    "aarch64": (0xc00000b7, 272, {23: "dup", 24: "dup3", 25: "fcntl", 56: "openat", 57: "close", 117: "ptrace",
                                  215: "munmap", 216: "mremap", 220: "clone", 221: "execve", 222: "mmap",
                                  265: "open_by_handle_at", 281: "execveat", **_COMMON}),
}
OPENS = {"open", "openat", "openat2", "creat", "open_by_handle_at"}
# After one of these a descriptor or a mapping of the file may be gone or new.
MOVES = OPENS | {"close", "close_range", "dup", "dup2", "dup3", "fcntl", "mmap", "munmap", "mremap",
                 "execve", "execveat"}


class CannotWatch(Exception):
    """The trigger cannot be tied to the gate's processes here."""


def _ptrace(request, pid, addr=0, data=0):
    ctypes.set_errno(0)
    r = _libc.ptrace(request, pid, addr, data)
    if r == -1 and ctypes.get_errno():
        raise OSError(ctypes.get_errno(), f"ptrace request {request:#x}: {os.strerror(ctypes.get_errno())}")
    return r


def _syscall(*args):
    ctypes.set_errno(0)
    r = _libc.syscall(*map(ctypes.c_long, args))
    if r == -1:
        raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()))
    return r


class _Filter(ctypes.Structure):
    _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]


def _filter(arch, names, wanted):
    """Classic BPF: stop for the calls in `wanted` and for foreign ones, refuse io_uring_setup, allow the rest."""
    load, jeq, jge, ret = 0x20, 0x15, 0x35, 0x06
    code = [(load, 0, 0, 4), (jeq, 1, 0, arch), (ret, 0, 0, RET_TRACE), (load, 0, 0, 0),
            (jge, 0, 1, 0x40000000), (ret, 0, 0, RET_TRACE)]
    for nr, name in names.items():
        action = RET_ERRNO | ENOSYS if name == "io_uring_setup" else RET_TRACE if name in wanted else None
        if action is not None:
            code += [(jeq, 0, 1, nr), (ret, 0, 0, action)]
    code.append((ret, 0, 0, RET_ALLOW))
    raw = ctypes.create_string_buffer(b"".join(struct.pack("HBBI", *i) for i in code))
    return raw, _Filter(len(code), ctypes.addressof(raw))


class Watch:
    """Runs one command and calls `hit` at the `nth` open, or the `nth` release after reading, of `target`.

    A release is what inotify calls IN_CLOSE_NOWRITE: an open made without write access has no descriptor and no
    mapping left in any process of the tree, however it lost the last one (close, dup2, exec, exit, munmap).
    """

    def __init__(self, target, nth, on_close, hit):
        machine = platform.machine()
        if machine not in ARCHES or sys.maxsize < 2 ** 32:
            raise CannotWatch(f"no system call table for {machine}")
        self.arch, self.kcmp, self.names = ARCHES[machine]
        self.nth, self.on_close, self.hit = nth, on_close, hit
        # Only a release after reading needs to see how a descriptor or a mapping goes away.
        self.after = MOVES if on_close else OPENS
        self.pin = os.open(target, O_PATH)  # keeps the inode, so that its number cannot be used again
        st = os.fstat(self.pin)
        self.ident, self.path = (st.st_dev, st.st_ino), os.path.realpath(target)
        self.tids, self.calls = set(), {}  # traced threads; tid -> (name, args) of the call it is in
        self.held = []  # [our own descriptor of one open of the gate, was it mapped]
        self.seen, self.fired, self.seccomp_seen = 0, False, False

    def run(self, argv, env):
        """Returns the wait status of the command once every process of its tree has ended."""
        go_r, go_w = os.pipe()
        _, program = _filter(self.arch, self.names, self.after | {"ptrace", "clone", "clone3"})
        root = os.fork()
        if root == 0:
            try:
                os.close(go_w)
                os.setsid()  # as the suite starts every gate
                for sig in (signal.SIGPIPE, signal.SIGXFSZ, signal.SIGINT):
                    signal.signal(sig, signal.SIG_DFL)
                if os.read(go_r, 1) == b"g":
                    for option, a, b in ((PR_SET_NO_NEW_PRIVS, 1, 0),
                                         (PR_SET_SECCOMP, SECCOMP_MODE_FILTER, ctypes.addressof(program))):
                        if _libc.prctl(option, ctypes.c_ulong(a), ctypes.c_void_p(b), 0, 0):
                            os._exit(126)
                    os.execve(argv[0], argv, env)
            finally:
                os._exit(127)
        os.close(go_r)
        try:
            try:
                _ptrace(SEIZE, root, 0, OPTIONS)
                _ptrace(INTERRUPT, root)
                _, status = os.waitpid(root, WALL)
                self.tids.add(root)
                _ptrace(CONT, root)
            except OSError as e:
                raise CannotWatch(f"cannot trace the gate ({e.strerror}); a tracer above the suite, "
                                  "kernel.yama.ptrace_scope or a seccomp filter may forbid it") from None
            os.write(go_w, b"g")
            return self._loop(root)
        except BaseException:
            for tid in self.tids | {root}:
                try:
                    os.kill(tid, signal.SIGKILL)
                except OSError:
                    pass
            raise
        finally:
            os.close(go_w)

    def _loop(self, root):
        result = None
        while True:
            try:
                tid, status = os.waitpid(-1, WALL)
            except ChildProcessError:
                if result is None:
                    raise CannotWatch("lost the gate's process") from None
                return result
            if not os.WIFSTOPPED(status):
                if tid == root and os.WIFEXITED(status) and os.WEXITSTATUS(status) == 126 and not self.seccomp_seen:
                    raise CannotWatch("cannot install the seccomp filter")
                self.tids.discard(tid)
                self.calls.pop(tid, None)
                if tid == root:
                    result = status
                self._released()
                continue
            self.tids.add(tid)
            try:
                self._stop(tid, os.WSTOPSIG(status), status >> 16)
            except (ProcessLookupError, FileNotFoundError):
                pass  # killed while stopped; its end is reported by a later wait
            except PermissionError as e:
                raise CannotWatch(f"cannot look into a process of the gate ({e})") from None

    def _stop(self, tid, sig, event):
        deliver = 0
        if sig == signal.SIGTRAP | 0x80:
            self._syscall_exit(tid)
        elif event == EVENT_SECCOMP:
            self._syscall_entry(tid)
        elif event == EVENT_STOP:
            if sig in (signal.SIGSTOP, signal.SIGTSTP, signal.SIGTTIN, signal.SIGTTOU):
                _ptrace(LISTEN, tid)  # a real stop of the group: stays stopped until SIGCONT
                return
        elif event in (EVENT_FORK, EVENT_VFORK, EVENT_CLONE, EVENT_EXEC):
            msg = ctypes.c_ulong()
            _ptrace(GETEVENTMSG, tid, 0, ctypes.byref(msg))
            if event == EVENT_EXEC:
                if msg.value != tid:  # a thread other than the first one called exec and took its number
                    self.tids.discard(msg.value)
                    call = self.calls.pop(msg.value, None)
                    if call:
                        self.calls[tid] = call
                if os.stat(f"/proc/{tid}/exe").st_mode & (stat.S_ISUID | stat.S_ISGID):
                    raise CannotWatch("the gate starts a set-id program, which a traced process runs without its rights")
            else:
                self.tids.add(msg.value)
            self._released()
        else:
            deliver = sig
        # A thread inside a watched call runs to the end of that call, any other one to the next watched call.
        _ptrace(SYSCALL if tid in self.calls else CONT, tid, 0, deliver)

    def _info(self, tid):
        buf = ctypes.create_string_buffer(88)
        try:
            _ptrace(GET_SYSCALL_INFO, tid, len(buf), buf)
        except ProcessLookupError:
            raise
        except OSError as e:
            raise CannotWatch(f"the kernel does not tell which system call it is ({e.strerror})") from None
        return buf.raw

    def _syscall_entry(self, tid):
        self.seccomp_seen = True
        info = self._info(tid)
        arch = struct.unpack_from("I", info, 4)[0]
        nr, *args = struct.unpack_from("7Q", info, 24)
        if info[0] != 3 or arch != self.arch or nr & 0x40000000:
            raise CannotWatch("a process of the gate makes system calls of another architecture")
        name = self.names.get(nr)
        if name == "ptrace":
            raise CannotWatch("a process of the gate traces processes itself")
        if name == "clone" and args[0] & CLONE_UNTRACED or name == "clone3" and self._word(tid, args[0]) & CLONE_UNTRACED:
            raise CannotWatch("a process of the gate starts an untraceable child")
        if name in self.after:
            self.calls[tid] = (name, args)

    def _syscall_exit(self, tid):
        call = self.calls.pop(tid, None)
        if not call:
            return
        info = self._info(tid)
        rval, failed = struct.unpack_from("qB", info, 24)
        name, args = call
        if info[0] == 2 and not failed:
            if name in OPENS:
                self._opened(tid, rval)
            elif name == "mmap" and self.held:
                self._mapped(tid, args[4] & 0xffffffff)
        self._released()

    def _word(self, tid, addr):
        try:
            with open(f"/proc/{tid}/mem", "rb", buffering=0) as f:
                return struct.unpack("Q", os.pread(f.fileno(), 8, addr))[0]
        except (OSError, struct.error, OverflowError):
            return 0  # the call fails on such an address too

    def _is_target(self, tid, fd):
        try:
            st = os.stat(f"/proc/{tid}/fd/{fd}")
        except FileNotFoundError:
            return False  # closed again by another thread
        return (st.st_dev, st.st_ino) == self.ident

    def _exiting(self, tid):
        """A task on its way out runs no more code of its own, and the kernel stops showing it (no memory left)."""
        try:
            fields = pathlib.Path(f"/proc/{tid}/stat").read_text(errors="surrogateescape").rsplit(")", 1)[1].split()
        except (FileNotFoundError, ProcessLookupError):
            return True
        return fields[0] in "ZX" or bool(int(fields[6]) & 0x4)  # PF_EXITING

    def _count(self):
        self.seen += 1
        if self.seen == self.nth and not self.fired:
            self.hit()
            self.fired = True

    def _opened(self, tid, fd):
        if not self._is_target(tid, fd):
            return
        flags = int(pathlib.Path(f"/proc/{tid}/fdinfo/{fd}").read_text().split("flags:")[1].split()[0], 8)
        if flags & O_PATH:
            return
        if not self.on_close:
            self._count()
        elif not flags & os.O_ACCMODE:
            tgid = int(pathlib.Path(f"/proc/{tid}/status").read_text().split("Tgid:")[1].split()[0])
            try:
                pidfd = _syscall(PIDFD_OPEN, tgid, 0)
                try:
                    self.held.append([_syscall(PIDFD_GETFD, pidfd, fd, 0), False])
                finally:
                    os.close(pidfd)
            except OSError as e:
                raise CannotWatch(f"cannot follow an open file of the gate ({e.strerror})") from None

    def _same(self, ours, tid, fd):
        try:
            return _syscall(self.kcmp, os.getpid(), tid, KCMP_FILE, ours, fd) == 0
        except ProcessLookupError:
            return False
        except OSError as e:
            if e.errno == 9 or e.errno in (1, 13) and self._exiting(tid):  # EBADF: closed meanwhile
                return False
            raise CannotWatch(f"kcmp: {e.strerror}") from None

    def _mapped(self, tid, fd):
        for entry in self.held:
            if self._same(entry[0], tid, fd):
                entry[1] = True

    def _maps_target(self, tid):
        try:
            lines = pathlib.Path(f"/proc/{tid}/maps").read_text(errors="surrogateescape").splitlines()
        except (FileNotFoundError, ProcessLookupError):
            return False
        except PermissionError:
            if self._exiting(tid):
                return False
            raise
        for line in lines:
            _, _, _, dev, ino, *path = line.split(None, 5)
            if int(ino) == self.ident[1]:
                major, minor = (int(x, 16) for x in dev.split(":"))
                if os.makedev(major, minor) == self.ident[0] or path and path[0].removesuffix(" (deleted)") == self.path:
                    return True
        return False

    def _released(self):
        if not self.held:
            return
        fds = []
        for tid in self.tids:
            try:
                names = os.listdir(f"/proc/{tid}/fd")
                fds += [(tid, int(n)) for n in names if self._is_target(tid, n)]
            except (FileNotFoundError, ProcessLookupError):
                continue
            except PermissionError:
                if not self._exiting(tid):  # whatever it shares with a living task is seen there
                    raise
        mapped = any(m for _, m in self.held) and any(map(self._maps_target, self.tids))
        for entry in list(self.held):
            ours, was_mapped = entry
            if was_mapped and mapped or any(self._same(ours, t, fd) for t, fd in fds):
                continue
            self.held.remove(entry)
            os.close(ours)
            self._count()


class Swap:
    """Each `arm` puts the bytes of `start` at `target`; the `nth` event of the gate then puts those of `then` there.

    By default the event is an open and the new file is renamed over the path: whoever opened keeps the
    old bytes, every later open gets the new ones. With `in_place` the event is a release after reading and
    the same inode is overwritten, which also reaches hard links, symbolic links and kept descriptors.
    """

    def __init__(self, target, start, then, nth=1, in_place=False):
        self.target, self.start, self.then = target, start, then
        self.nth, self.in_place = nth, in_place

    def arm(self):
        self.next = self.start.parent / "next"
        self.report = self.start.parent / "report"
        # A new inode each time: links left by an earlier run must not see this one.
        shutil.copyfile(self.start, self.next)
        os.replace(self.next, self.target)
        shutil.copyfile(self.then, self.next)
        self.report.unlink(missing_ok=True)

    def wrap(self, argv, env):
        """The command that runs `argv` with the environment `env` and replaces the file meanwhile."""
        spec = {"target": str(self.target), "then": str(self.then), "next": str(self.next), "nth": self.nth,
                "in_place": self.in_place, "report": str(self.report), "env": env}
        path = self.start.parent / "spec.json"
        path.write_text(json.dumps(spec))
        return [sys.executable, "-I", "-B", __file__, str(path), "--", *argv]

    def disarm(self):
        """Tells whether the file was replaced."""
        try:
            report = json.loads(self.report.read_text())
        except (OSError, ValueError):
            raise CannotWatch("the watching process ended without a report") from None
        if report["error"]:
            raise CannotWatch(report["error"])
        return report["fired"]


def main():
    spec = json.loads(pathlib.Path(sys.argv[1]).read_text())
    argv = sys.argv[sys.argv.index("--") + 1:]

    def hit():
        if not spec["in_place"]:
            os.replace(spec["next"], spec["target"])
            return
        data = pathlib.Path(spec["then"]).read_bytes()
        # No truncation first: identical bytes must never look different to a reader.
        fd = os.open(spec["target"], os.O_WRONLY)
        try:
            os.pwrite(fd, data, 0)
            os.ftruncate(fd, len(data))
        finally:
            os.close(fd)

    watch, status, error = None, None, None
    try:
        watch = Watch(spec["target"], spec["nth"], spec["in_place"], hit)
        status = watch.run(argv, spec["env"])
    except CannotWatch as e:
        error = str(e)
    except Exception as e:
        error = f"watching failed: {type(e).__name__}: {e}"
    pathlib.Path(spec["report"]).write_text(json.dumps({"error": error, "fired": bool(watch and watch.fired)}))
    if status is None:
        sys.exit(125)
    if os.WIFSIGNALED(status):  # end the same way as the gate did
        sig = os.WTERMSIG(status)
        if sig not in (signal.SIGKILL, signal.SIGSTOP):
            signal.signal(sig, signal.SIG_DFL)
        os.kill(os.getpid(), sig)
    sys.exit(os.waitstatus_to_exitcode(status) & 0xff)


if __name__ == "__main__":
    main()
