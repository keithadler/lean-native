import tempfile, pathlib, os, subprocess
with tempfile.TemporaryDirectory() as t:
    p=pathlib.Path(t)
    d=p/'lib/lean/Init'; d.mkdir(parents=True)
    (p/'manifest').touch()
    (p/'table').write_text(f"F\t{p}/missing/F.olean\t{'0'*64}\n")
    for mode in [0o700,0]:
        d.chmod(mode)
        try:
            r=subprocess.run(['/bin/bash','build/gate-command.sh','--toolchain',p,'--lib',p,'--manifest',p/'manifest','--table',p/'table','--fn','f','--thm','t'],env=dict(os.environ,LEAN_ABORT_ON_PANIC='1'),capture_output=True,text=True)
            print(oct(mode),r.returncode,repr(r.stdout),repr(r.stderr))
        finally: d.chmod(0o700)
