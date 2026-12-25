# How the evidence was made
Run from the folder above this one. Lean 4.37.1 through elan.

Proofs (`kernels/`, time and memory of each module in `kernels.time`):

    ./fetch.sh
    (cd port/x86-model/x86/lean && lake build)
    (cd port/x86-model/x86-user/lean && lake build)
    (cd port/x86-model/x86-demo && lake build)
    (cd port/x86-model/x86-run && lake build)
    (cd kernels && lake build && ./measure.sh)

Build times of the model (`clean437_*` for the port, `base_*` for upstream on Lean 4.33.1): `/usr/bin/time -v lake build` in
each package after removing its own `.lake/build`.

Specimen bytes: `kernels/listing/check.sh` assembles the listings, compares them with the bytes in the theorems and runs the
four programs natively. On the model: build the same way and run `x86-run ./try`, `x86-run ./try_addc 40 21` (160 runs) and
`x86-run ./try_compact 9` (128 runs).

Coverage (`coverage/`): `list.txt` is the instruction list; `dec.lean` decodes it (run with `lake env lean`
in port/x86-model/x86/lean), output `dec.txt`. The comparison needs a machine with AVX-512, because `x86-run` shows the
program the CPUID of the machine it runs on. In `coverage/`:

    python3 gen.py
    gcc -O1 -static t.s main.c -o cover
    ./cover > native.txt
    ../port/x86-model/x86-run/.lake/build/bin/x86-run ./cover > model.txt
    python3 compare.py native.txt model.txt > compare.log
