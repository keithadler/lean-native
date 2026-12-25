#!/bin/bash
# Check each module alone from its sources: seconds and peak memory (KiB), errors and the axioms. Fails if a module does.
set -o pipefail
export SANDBOXED_ALLOW_RAW_LAKE=1
status=0
for m in Reaches Rules Fold Sum CrcSpec Crc32c Example Par Locate Access Wide Scalar State Lanes VecRules MemRules Arrays AddConst \
    WideHost VecExample Compress CompressRules Compact CompactExample Audit; do
  /usr/bin/time -f "$m %e s %M KiB" lake env lean -DautoImplicit=false -DmaxRecDepth=2048 Kernels/$m.lean 2>&1 \
    | { grep -E "error|sorry|propext|KiB$" || true; } || status=1
done
exit $status
