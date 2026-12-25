#!/bin/sh
# Compiled bytes under qemu against `K.denote`; needs clang, ld.lld and qemu-aarch64.
# The CPU is a Cortex-A72: ARMv8.0 with NEON, no extension.
# test/run.sh [SEED [PROGRAMS]]; QEMU and CC can be set. Run after `lake build`.
set -eu
cd "$(dirname "$0")/.."
qemu=${QEMU:-qemu-aarch64}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CC:-clang} --target=aarch64-linux-gnu -ffreestanding -nostdlib -static -O1 -fno-stack-protector \
  -fuse-ld=lld -Wall test/harness.c -o "$tmp/harness"
lake env lean --run test/Cases.lean "$tmp/cases" "${1:-1}" "${2:-300}"
"$qemu" -cpu cortex-a72 "$tmp/harness" "$tmp/cases"
echo "wrong code, 3 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 wrong
if "$qemu" -cpu cortex-a72 "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
[ "$code" = 1 ] && grep -q "^3 cases, 3 failures" "$tmp/log"
echo passed
