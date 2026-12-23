# large and extreme inputs: kernels (e1) against the Lean reference bodies (spec) and, where it finishes, stock Lean
. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; cd $M/work/edge
c() { timeout 200 ./G.$2 $1 > G.$1.$2 2>&1; echo "$1 $2 rc $? lines $(wc -l < G.$1.$2)"; }
for m in tab div seg; do c $m e1; c $m spec; cmp G.$m.e1 G.$m.spec && echo "$m same"; done
c tab stock; cmp G.tab.e1 G.tab.stock && echo "tab same as stock"
./G.e1 tau
for v in e1 stock; do c naive $v; done; cmp G.naive.e1 G.naive.stock && echo naive same as stock
