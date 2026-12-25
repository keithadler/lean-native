#!/bin/sh
# usage: evidence.sh <toolchain root> <dir with LeanNative/...>
dir=$(dirname -- "$(readlink -f -- "$0")")
exec /usr/bin/python3 -I -B -c 'import sys,runpy; d=sys.argv.pop(1); sys.path.insert(0,d); runpy.run_path(d+"/evidence.py", run_name="__main__")' "$dir" "$@"
