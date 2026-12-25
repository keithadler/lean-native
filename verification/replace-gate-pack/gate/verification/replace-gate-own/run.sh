#!/bin/sh
# usage: run.sh <toolchain root> <dir with LeanNative/...> <gate command file>
# The command file is run by /bin/bash with the gate's arguments, for example:
#   LEAN_PATH=/abs/build exec /abs/toolchain/bin/lean --run /abs/Gate.lean -- "$@"
# It must use absolute paths: PATH, LEAN_PATH, HOME and the current directory hold decoys.
# REPLACE_GATE_TIMEOUT is the limit per case in seconds (default 600).
exec /usr/bin/python3 -I -B "$(dirname -- "$(readlink -f -- "$0")")/suite.py" "$@"
