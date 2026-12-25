#!/bin/sh
# usage: selfcheck.sh <toolchain root> <dir with LeanNative/...>
# Succeeds only if the judge tests pass, the suite fails with every fake gate and with no gate,
# the swap cases fail each faulty naive gate (swapcheck.sh),
# a gate that ignores LEAN_ABORT_ON_PANIC fails the panic_env_* cases (envcheck.sh),
# each broken rule of A4.1 to A4.3 and A5 fails its rows (rulecheck.sh), and --only without a match fails.
dir=$(dirname -- "$(readlink -f -- "$0")")
bad=0
/usr/bin/python3 -I -B "$dir/judge_test.py" || bad=1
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
# A pattern that matches no case is an error, not an empty success.
msg=$("$dir/run.sh" "$1" "$2" "$dir/fake/accept-all.sh" --only no_such_case 2>&1)
rc=$?
echo "--only without a match: exit $rc; $msg"
{ [ "$rc" = 2 ] && printf '%s' "$msg" | grep -q 'matches no case'; } || bad=1
"$dir/swapcheck.sh" "$1" "$2" || bad=1
"$dir/envcheck.sh" "$1" "$2" || bad=1
"$dir/rulecheck.sh" "$1" "$2" || bad=1
exit $bad
