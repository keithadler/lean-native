. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; cd $M/native-benchmarks
LEAN_NATIVE_E1=1 LEAN_NATIVE_TARGET_CPU=znver5 python3 runner/build.py ${@:-max_subarray divisor_sum histogram lower_bound} | head -1
