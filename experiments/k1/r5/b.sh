#!/bin/bash
# b.sh <file.lean> <out>: build with the switch; prints messages only
. $(dirname $0)/env.sh
LEAN_NATIVE_E2=1 $LN build-exe $1 --backend=hybrid -o $2 2>&1 | grep -v '^{"backend"' | cut -c1-600
exit ${PIPESTATUS[0]}
