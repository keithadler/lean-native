#!/bin/bash
# build.sh <toolchain root> <source dir> <new build dir>: compiles Kernel and Decode and writes gate-command.sh there.
set -eu
T=$(readlink -f "$1"); S=$(readlink -f "$2"); mkdir -p "$3"; B=$(readlink -f "$3"); R=LeanNative/Roadmap/Replace
mkdir -p "$B/$R"; cd "$S"
for m in Kernel Decode; do
  env -i LEAN_PATH="$B" "$T/bin/lean" -DautoImplicit=false -DwarningAsError=true -R "$S" -o "$B/$R/$m.olean" "$R/$m.lean"
done
printf 'LEAN_PATH=%q exec %q --run %q -- "$@"\n' "$B" "$T/bin/lean" "$S/$R/Gate.lean" > "$B/gate-command.sh"
