#!/bin/bash
# check each module alone from its sources; seconds and peak memory
export SANDBOXED_ALLOW_RAW_LAKE=1
for m in Reaches Rules Fold Sum CrcSpec Crc32c Example Audit; do
  /usr/bin/time -f "$m %e s %M kB" lake env lean -DautoImplicit=false -DmaxRecDepth=2048 Kernels/$m.lean 2>&1 | grep -E "error|sorry| kB$"
done
