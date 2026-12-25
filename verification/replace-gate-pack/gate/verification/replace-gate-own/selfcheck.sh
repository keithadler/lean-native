#!/bin/sh
# usage: selfcheck.sh <toolchain root> <dir with LeanNative/...>
# Succeeds only if the suite fails with every fake gate and with no gate.
dir=$(dirname -- "$(readlink -f -- "$0")")
bad=0
for gate in "$dir/fake/accept-all.sh" "$dir/fake/refuse-all.sh" "$dir/fake/refuse-fixed.sh" "$dir/no-such-gate"; do
  log=$(mktemp)
  "$dir/run.sh" "$1" "$2" "$gate" > "$log" 2>&1
  rc=$?
  total=$(grep '^TOTAL' "$log")
  echo "${gate##*/}: exit $rc; ${total:-no TOTAL line}"
  # A run that never reached its total failed for another reason and proves nothing.
  { [ "$rc" = 1 ] && [ -n "$total" ]; } || bad=1
  rm -f "$log"
done
exit $bad
