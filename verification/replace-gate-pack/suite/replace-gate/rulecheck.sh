#!/bin/sh
# usage: rulecheck.sh <toolchain root> <dir with LeanNative/...>
# Runs the rows of A4.1 to A4.3, A5, A6.1 and A6.6 against naive_gate.py with these rules (nothing may fail) and with one
# rule broken at a time (exactly the rows listed must fail; every twin must pass).
dir=$(dirname -- "$(readlink -f -- "$0")")
export LC_ALL=C
rows='(moved_|part_dangling|part_entry|incomplete_|manifest_path_|part_named|file_name_|ok_file_name_).*'
moved='moved_ctor moved_ctor_unreached moved_mutual_type moved_mutual_type_unreached moved_rec moved_rec_1
  moved_rec_1_unreached moved_rec_unreached moved_rec_used_by_f'
tmp=$(mktemp -d)
bad=0
for fault in none no-recursors no-nested short-of-last first-type-only reached-only block-anywhere parts-follow abs-L-ok abs-T-ok empty-ok parts-olean-only names-ok parts-by-module name-prefix name-nocase; do
  case $fault in
    none) mode=rules; want= ;;
    no-recursors) want="incomplete_mutual_second_rec incomplete_nested_rec incomplete_nested_rec_1
      incomplete_nested_rec_last incomplete_plain incomplete_unreached $moved" ;;
    no-nested) want='incomplete_nested_rec_1 incomplete_nested_rec_last moved_rec_1 moved_rec_1_unreached' ;;
    short-of-last) want=incomplete_nested_rec_last ;;
    first-type-only) want='incomplete_mutual_second_rec moved_mutual_type moved_mutual_type_unreached' ;;
    reached-only) want='incomplete_unreached moved_ctor_unreached moved_mutual_type_unreached moved_rec_1_unreached
      moved_rec_unreached' ;;
    block-anywhere) want=$moved ;;
    parts-follow) want='part_dangling.ir part_dangling.ir.sig part_dangling.olean.private part_dangling.olean.server
      part_dangling_beside_quoted part_entry_link_loop' ;;
    abs-L-ok) want=manifest_path_absolute_L ;;
    abs-T-ok) want=manifest_path_absolute_T ;;
    empty-ok) want=manifest_path_empty ;;
    parts-olean-only) want='part_named.ir part_named.ir.sig part_named.olean.private part_named.olean.server' ;;
    names-ok) want=$(for n in other doubled suffixed trailing_dot wrong_case; do
      echo "file_name_${n}_alone file_name_${n}_beside"; done) ;;
    parts-by-module) want=$(printf 'file_name_%s_alone ' other doubled suffixed trailing_dot wrong_case) ;;
    name-prefix) want='file_name_doubled_alone file_name_doubled_beside file_name_suffixed_alone
      file_name_suffixed_beside' ;;
    name-nocase) want='file_name_wrong_case_alone file_name_wrong_case_beside' ;;
  esac
  [ "$fault" = none ] || mode=rules-$fault
  printf 'exec /usr/bin/python3 -I -B "%s" %s "$@"\n' "$dir/fake/naive_gate.py" "$mode" > "$tmp/gate.sh"
  "$dir/run.sh" "$1" "$2" "$tmp/gate.sh" --only "$rows" > "$tmp/log" 2>&1
  failed=$(sed -n 's/^FAIL  \([^ ]*\).*/\1/p' "$tmp/log" | sort)
  want=$(printf '%s\n' $want | sort)
  total=$(grep '^TOTAL' "$tmp/log")
  echo "rules, broken: $fault: ${total:-no TOTAL line}; failed: $(echo $failed)"
  if [ -z "$total" ] || [ "$(echo $failed)" != "$(echo $want)" ]; then
    echo "  expected to fail: $(echo $want)"; grep '^FAIL' "$tmp/log"; tail -n 3 "$tmp/log"; bad=1
  fi
done
rm -rf "$tmp"
exit $bad
