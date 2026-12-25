# How the evidence was made
OUT is the directory of the bundles; Lean 4.37.1 through elan. On the VM lake also needs SANDBOXED_ALLOW_RAW_LAKE=1.

Proofs (`kernels/`, times in `logs/kernels.time`, clean build in `logs/kernels_clean.log`):

    git clone https://github.com/anthropics/rattle port
    (cd port && git checkout 3237c14 && git apply $OUT/port.patch)
    (cd port/x86-model/x86/lean && lake build)
    (cd port/x86-model/x86-user/lean && lake build)
    (cd port/x86-model/x86-demo && lake build)
    (cd port/x86-model/x86-run && lake build)
    git clone $OUT/kernels.bundle kernels && cd kernels && lake build && ./measure.sh

Port build times (`logs/clean437_*`, `logs/base_*`): `/usr/bin/time -v lake build` in each package after
removing its own `.lake/build`.

Specimen bytes: `as listing/sum.s -o sum.o && objcopy -O binary -j .text sum.o sum.bin`, the same for crc32c;
then `gcc -O1 -static listing/try.c -o try` beside the two .bin files, run natively and as `x86-run ./try`.

Coverage (`coverage/`): `list.txt` is the instruction list; `dec.lean` decodes it (run with `lake env lean`
in x86-model/x86/lean), output `dec.txt`. `gen.py` writes the differential test; `native.txt` is its output on
the EPYC 9575F and `model.txt` under x86-run. `genm.py`/`mask.py` are the same with architecturally undefined
flags masked: `nativem.txt`, `modelm.txt`, comparison in `diffm.log`.
