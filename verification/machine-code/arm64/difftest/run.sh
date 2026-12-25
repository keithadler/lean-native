#!/bin/bash
# usage: run.sh QEMU LEAN OLEANS WORKDIR NSEEDS
set -e; D=$(dirname "$0"); mkdir -p "$4"
python3 -I "$D/cases.py" "$1" "$4" "$5"
LEAN_PATH="$3" "$2" --run "$D/Run.lean" "$4/cases.txt" > "$4/model.txt"
python3 -I "$D/compare.py" "$4/qemu.txt" "$4/model.txt" "$4/cases.txt" "$4/report.tsv"
