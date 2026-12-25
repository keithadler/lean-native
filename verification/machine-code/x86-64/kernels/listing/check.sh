#!/bin/bash
# Compare the bytes in the theorems with what GNU as makes of the listings, then run them on this processor.
# Needs `lake build` in the folder above. The two vector programs need a processor with AVX-512.
set -euo pipefail
export SANDBOXED_ALLOW_RAW_LAKE=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/bytes.lean" <<'E'
import Kernels.Sum
import Kernels.Crc32c
import Kernels.AddConst
import Kernels.Compact
def main : IO Unit := do
  for (name, code) in [("sum", Kernels.Sum.code), ("crc32c", Kernels.Crc32c.code), ("addc", Kernels.AddConst.code),
      ("compact", Kernels.Compact.code)] do
    IO.println s!"{name} {" ".intercalate (code.map fun b => toString b.toNat)}"
E
(cd "$here/.." && lake env lean --run "$tmp/bytes.lean") > "$tmp/proved"
for p in sum crc32c addc compact; do
  as "$here/$p.s" -o "$tmp/$p.o"
  objcopy -O binary -j .text "$tmp/$p.o" "$tmp/$p.bin"
  bytes=$(od -An -v -tu1 "$tmp/$p.bin" | xargs); echo "$p $bytes"
done > "$tmp/assembled"
diff "$tmp/proved" "$tmp/assembled"
echo "bytes: $(wc -l < "$tmp/proved") programs equal"
for t in try try_addc try_compact; do
  (cd "$tmp" && gcc -O1 -static "$here/$t.c" -o "$t")
  if [ $t = try ] || grep -qw avx512f /proc/cpuinfo; then
    # An assignment of its own: inside `echo` the exit code of the program would be lost.
    out=$("$tmp/$t") || { echo "$t: FAILED"; echo "$out"; exit 1; }; echo "$t: $out"
  else
    echo "$t: NOT RUN, no AVX-512 here"
  fi
done
