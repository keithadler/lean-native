# rule 'summary': stock Lean against the rewritten program
. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; mkdir -p $M/work/sum; cd $M/work/sum; cp $M/lean-native/experiments/E1/Summary.lean S.lean
lean -c S.c S.lean && leanc -O3 -o S.stock S.c || exit 1
$M/build1.sh $PWD/S.lean $PWD/S.e1 2>&1 | grep -v "^{" | grep "E1\|rror" 
for s in ${SEEDS:-1 2 3 4}; do for v in stock e1; do ./S.$v $s > S.$v.out 2>S.$v.err; echo "seed $s $v exit $? lines $(wc -l < S.$v.out)"; done; cmp S.stock.out S.e1.out && cmp S.stock.err S.e1.err && echo same; done
