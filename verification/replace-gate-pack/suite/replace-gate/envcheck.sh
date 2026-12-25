#!/bin/sh
# usage: envcheck.sh <toolchain root> <dir with LeanNative/...>
# Runs the whole suite with the copying gate and with its copy that ignores LEAN_ABORT_ON_PANIC.
# Among the cases the first one passes, the second must fail the panic_env_* refusals and no other.
dir=$(dirname -- "$(readlink -f -- "$0")")
export LC_ALL=C
tmp=$(mktemp -d)
bad=0
for mode in copy copy-noenv; do
  "$dir/run.sh" "$1" "$2" "$dir/fake/naive-$mode.sh" > "$tmp/$mode.log" 2>&1
  sed -n 's/^FAIL  \([^ ]*\).*/\1/p' "$tmp/$mode.log" | sort > "$tmp/$mode.failed"
  total=$(grep '^TOTAL' "$tmp/$mode.log")
  echo "naive $mode, all cases: ${total:-no TOTAL line}"
  [ -n "$total" ] || { bad=1; tail -n 5 "$tmp/$mode.log"; }
  if grep -q '^ERROR' "$tmp/$mode.log"; then grep '^ERROR' "$tmp/$mode.log"; bad=1; fi
done
new=$(comm -13 "$tmp/copy.failed" "$tmp/copy-noenv.failed")
lost=$(comm -23 "$tmp/copy.failed" "$tmp/copy-noenv.failed")
want=$(printf 'panic_env_%s\n' 0 absent empty true | sort)
echo "failed only when the variable is ignored: $(echo $new)"
if [ "$new" != "$want" ] || [ -n "$lost" ] || grep -q '^panic_env_' "$tmp/copy.failed"; then
  echo "  expected: $(echo $want); failed only by copy: $(echo $lost)"
  grep '^FAIL.*panic_env_' "$tmp/copy.log" "$tmp/copy-noenv.log"
  bad=1
fi
rm -rf "$tmp"
exit $bad
