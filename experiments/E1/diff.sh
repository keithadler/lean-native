#!/bin/bash
# stock Lean against lean-native with generated kernels and with the Lean reference definitions
. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; cd $M/work; cp $M/lean-native/experiments/E1/Variants.lean V.lean
lean -c V.c V.lean && leanc -O3 -o V.stock V.c || exit 1
$M/build1.sh $M/work/V.lean $M/work/V.e1 2>&1 | grep "E1 rule\|rror" 
CPU= LEAN_NATIVE_E1_KERNELS=off $M/build1.sh $M/work/V.lean $M/work/V.spec 2>&1 | grep "rror"
for s in ${SEEDS:-1 2 3}; do for v in stock e1 spec; do ./V.$v $s ${R:-20} > V.$v.out 2>V.$v.err; echo "seed $s $v exit $? $(cat V.$v.err)"; done; cmp V.stock.out V.e1.out && cmp V.stock.out V.spec.out && echo same; done
