. /var/lib/orb-node/work/7db9435c-dc63-4e0f-b8db-1efb6ae7e9fb/env.sh; cd $M/lean-native; git status --short
git bundle create $M/out/branch.bundle dba20249d57f86dd68e036a6f34d26daee61105a..HEAD 2>&1 | tail -1; git bundle verify $M/out/branch.bundle | tail -1
cd $M/out; tar cJf /tmp/E1.tar.xz REPORT.md branch.bundle raw && mv /tmp/E1.tar.xz .; ls -la; wc -l REPORT.md; sha256sum E1.tar.xz
