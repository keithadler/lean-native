#!/bin/bash
# usage: build1.sh src out   (rules on)
. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh
cd $M/lean-native
LEAN_NATIVE_E1=${E1:-1} LEAN_NATIVE_TARGET_CPU=${CPU-znver5} .lake/build/bin/lean-native build-exe --backend=hybrid --lto=thin --enable-dataflow "$1" -o "$2"
