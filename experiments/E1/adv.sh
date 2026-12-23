. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; cd $M/work; cp $M/lean-native/experiments/E1/Adverse.lean A.lean
lean -c A.c A.lean && leanc -O3 -o A.stock A.c && $M/build1.sh $M/work/A.lean $M/work/A.e1 2>&1 | grep "^.lean-native. E1\|rror:"; ./A.stock > A.1 2>&1; ./A.e1 > A.2 2>&1; cmp A.1 A.2 && echo same
