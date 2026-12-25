"""Runs a command whose root directory holds some extra files, as an ordinary user (A7.5, "directly below /").

usage: rootns.py <empty directory> <name>=<source file>... -- <absolute command> <argument>...
In a user and mount namespace of its own: a new root with every directory and link of the real one plus the named
files, then chroot. The user and group ids stay as they are. Exit 97 if the machine does not allow this.
"""
import ctypes, os, shutil, sys

libc = ctypes.CDLL(None, use_errno=True)
libc.mount.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_ulong, ctypes.c_char_p]
NEWNS, NEWUSER, BIND, REC, PRIVATE = 0x20000, 0x10000000, 0x1000, 0x4000, 0x40000


def check(result, what):
    if result:
        raise OSError(ctypes.get_errno(), f"{what}: {os.strerror(ctypes.get_errno())}")


def mount(source, target, kind, flags):
    check(libc.mount(source and os.fsencode(source), os.fsencode(target), kind, flags, None), f"mount {target}")


def main():
    split = sys.argv.index("--")
    root, files, argv = sys.argv[1], sys.argv[2:split], sys.argv[split + 1:]
    try:
        uid, gid, cwd = os.getuid(), os.getgid(), os.getcwd()
        check(libc.unshare(NEWUSER | NEWNS), "unshare")
        for name, text in (("setgroups", "deny"), ("uid_map", f"{uid} {uid} 1"), ("gid_map", f"{gid} {gid} 1")):
            with open("/proc/self/" + name, "w") as f:
                f.write(text)
        mount(None, "/", None, REC | PRIVATE)
        mount("none", root, b"tmpfs", 0)
        for entry in list(os.scandir("/")):
            new = os.path.join(root, entry.name)
            if entry.is_symlink():
                os.symlink(os.readlink(entry.path), new)
            elif entry.is_dir():
                os.mkdir(new)
                mount(entry.path, new, None, BIND | REC)
        for item in files:
            name, source = item.split("=", 1)
            shutil.copyfile(source, os.path.join(root, name))
        os.chroot(root)
        os.chdir(cwd)
    except OSError as e:
        print(f"rootns: cannot build a private root here: {e}", file=sys.stderr)
        sys.exit(97)
    os.execv(argv[0], argv)


main()
