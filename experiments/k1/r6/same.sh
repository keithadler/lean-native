#!/bin/bash
# same.sh <stock> <native> <iters> <size>...: compare count and digest
s=$1; k=$2; it=$3; shift 3; bad=0
for n in "$@"; do a=$($s $n $it | cut -d' ' -f1-3); b=$($k $n $it | cut -d' ' -f1-3)
 if [ "$a" = "$b" ]; then echo "same n=$n iters=$it $a"; else echo "DIFF n=$n: $a / $b"; bad=1; fi; done; exit $bad
