#!/bin/sh
# usage: swapcheck.sh <toolchain root> <dir with LeanNative/...>
# Runs the trigger tests (watch_test.py), then the swap cases against naive_gate.py. Each way of reading must fail
# the cases listed and no other, and no case may end as an error of the run. `stranger-*` are the same gates while
# another process reads the swapped file all the time. Last, a run that cannot trace the gate must end as an error.
# `may` lists cases that depend on timing: allowed to fail or to pass.
dir=$(dirname -- "$(readlink -f -- "$0")")
bad=0
both() { for c in "$@"; do printf 'swap_base_%s\nswap_user_%s\n' "$c" "$c"; done; }
user() { for c in "$@"; do printf 'swap_user_%s\n' "$c"; done; }
base() { for c in "$@"; do printf 'swap_base_%s\n' "$c"; done; }
/usr/bin/python3 -I -B "$dir/watch_test.py" || bad=1
for mode in copy child-copy stranger-copy stranger-child-copy pre-hash probe probe-pre-hash reopen child-reopen \
    stranger-child-reopen peek load-first link recheck; do
  may=
  stranger=0
  gate=$mode
  case $mode in stranger-*) stranger=1; gate=${mode#stranger-} ;; esac
  case $gate in
    copy|child-copy) want= ;;
    # A4.5: each of these reads a base file twice.
    pre-hash) want=$(base after_first_open in_place) ;;
    probe) want=$(base after_first_open before_first_open in_place) ;;
    probe-pre-hash) want=$(base after_first_open after_second_open before_first_open in_place in_place_second_close) ;;
    reopen|child-reopen) want=$(both after_first_open in_place) ;;
    peek) want=$(both after_first_open after_second_open before_first_open in_place in_place_second_close) ;;
    load-first) want=$(both before_first_open after_first_open in_place) ;;
    link) want=$(both in_place); may=$(both in_place_second_close) ;;
    recheck) want=$(both after_first_open in_place) ;;
  esac
  log=$(mktemp)
  REPLACE_GATE_STRANGER=$stranger "$dir/run.sh" "$1" "$2" "$dir/fake/naive-$gate.sh" --only 'swap_.*' > "$log" 2>&1
  failed=$(sed -n 's/^FAIL  \([^ ]*\).*/\1/p' "$log" | sort)
  got=$(for c in $failed; do printf '%s\n' "$may" | grep -qxF "$c" || echo "$c"; done)
  want=$(printf '%s' "$want" | sort)
  total=$(grep '^TOTAL' "$log")
  echo "naive $mode: ${total:-no TOTAL line}; failed: $(echo $failed)"
  if [ -z "$total" ] || [ "$got" != "$want" ] || grep -q '^ERROR' "$log"; then
    echo "  expected to fail: $(echo $want)"; grep -E '^(FAIL|ERROR)' "$log"; bad=1
  fi
  rm -f "$log"
done
log=$(mktemp)
/usr/bin/python3 -I -B "$dir/watch_test.py" --under-tracer "$dir/run.sh" "$(readlink -f -- "$1")" "$(readlink -f -- "$2")" \
  "$dir/fake/naive-copy.sh" --only swap_user_in_place > "$log" 2>&1
echo "cannot trace: $(grep '^TOTAL' "$log")"
{ grep -q '^ERROR swap_user_in_place' "$log" && grep -q "cannot tell whose open it was" "$log" \
  && ! grep -q '^ok ' "$log"; } || { cat "$log"; bad=1; }
rm -f "$log"
exit $bad
