. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; cd $M/work; cp $M/lean-native/experiments/E1/{Variants,Adverse}.lean .
for f in $M/native-benchmarks/build/{max_subarray,divisor_sum,histogram,lower_bound}.lean Variants.lean Adverse.lean; do echo "== $f"; $M/build1.sh $(realpath $f) $M/work/fire.out 2>&1 | grep -v '^{' | head -${L:-30}; done
