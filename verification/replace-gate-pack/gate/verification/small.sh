#!/bin/bash
# small.sh <toolchain> <build dir> <new output dir>: every small case set of the authors against one gate; about 8 minutes.
# Exit 1 if a set reports a deviation.
set -u; H=$(dirname "$(readlink -f "$0")") P=$(readlink -f "$(dirname "$(readlink -f "$0")")/../..") T=$(readlink -f "$1") B=$(readlink -f "$2")
mkdir "$3" || exit 2; O=$(readlink -f "$3"); export PATH=$T/bin:$PATH; bad=0
one() { n=$1; shift; "$@" > "$O/$n.log" 2>&1; rc=$?; [ $rc = 0 ] && ! grep -q '^BAD\|Traceback' "$O/$n.log" || { rc="$rc BAD"; bad=1; }
  echo "$n: exit $rc, $(tail -n 1 "$O/$n.log" | cut -c1-140)"; }
sed 's/^LEAN_PATH=/LEAN_ABORT_ON_PANIC=1 LEAN_PATH=/' "$B/gate-command.sh" > "$O/gate-abort.sh"
one own bash "$H/replace-gate-own/run.sh" "$T" "$P/gate/src" "$O/gate-abort.sh"
cp -r "$H/r4-cases" "$O/r4c"; one r4 python3 -I -B "$O/r4c/run.py" "$T" "$O/r4c" "$O/r4c" "$B"
one a7 python3 -B "$H/a7-cases/a7.py" "$T" "$P" "$B/gate-command.sh" "$H/a7-cases/Flag.lean"
one index python3 -B "$H/index-cases/index.py" "$T" "$P" "$B/gate-command.sh" "$H/index-cases/Index.lean"
mkdir -p "$O/md/olean" "$O/md/run/review" "$O/md/run/build"; ln -s "$P" "$O/md/run/review/step1-exit4"; ln -s "$B/gate-command.sh" "$O/md/run/build/gate-command.sh"
one metadata-files lean --run "$H/metadata/mk.lean" "$O/md/olean"
cd "$O/md/run"; one metadata python3 -B "$H/metadata/run.py" "$T" "$O/md/olean"
[ "$(grep -c ' 0 ACCEPTED' "$O/metadata.log")" = "$(ls "$O/md/olean" | grep -c 'olean$')" ] || { echo "metadata: BAD"; bad=1; }
cd "$O"; one same-expr env LEAN_PATH="$B" lean --run "$H/same-expr/unit.lean"
exit $bad
