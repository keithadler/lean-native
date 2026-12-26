#!/bin/sh
# Compiled bytes under qemu against `K.denote`; needs clang, ld.lld and qemu-aarch64 with SVE.
# test/run.sh [SEED [PROGRAMS]]; QEMU and CC can be set. Run after `lake build`.
set -eu
cd "$(dirname "$0")/.."
qemu=${QEMU:-qemu-aarch64}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CC:-clang} --target=aarch64-linux-gnu -ffreestanding -nostdlib -static -O1 -fno-stack-protector \
  -fuse-ld=lld -Wall test/harness.c -o "$tmp/harness"
lake env lean --run test/Cases.lean "$tmp/cases" "${1:-1}" "${2:-300}"
for bytes in 16 32 64 256; do
  echo "SVE vectors of $bytes bytes:"
  "$qemu" -cpu max,sve-default-vector-length=$bytes "$tmp/harness" "$tmp/cases"
done
echo "wrong code, 3 failures expected:"
lake env lean --run test/Cases.lean "$tmp/wrong" 1 wrong
if "$qemu" "$tmp/harness" "$tmp/wrong" > "$tmp/log"; then code=0; else code=$?; fi
cat "$tmp/log"
[ "$code" = 1 ] && grep -q "^3 cases, 3 failures" "$tmp/log"
echo passed
