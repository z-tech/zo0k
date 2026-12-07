#!/usr/bin/env bash
# Round 8 worker B. Inside the container (docker exec bench bash -lc "bash rebuild.sh"; cargo needs the login shell), under
# ~/bench-run. Rebuilds /work/zx11-lead:
#   src/  = zx10-pruned's sources (ZK-off incumbent), paths rewritten;
#   tree/ = zx9-combined's tree (Flock leader e019293e + Zook's hooks, Round 7 port), without its build output,
#           plus one diagnostic print (route_print.py). zx10-pruned's tree differs from zx9's only in the example
#           file examples/qe2e_p4.rs, which `run.sh build` copies from src/qe2e_x86.rs, so nothing else is re-applied.
# Then the gates, with zx10-pruned's ZK-off environment.
set -euo pipefail
Y=/work/zx11-lead
[ -e $Y ] && { echo exists; exit 1; }
df -h / | tail -1
mkdir -p $Y/logs
cp -a --reflink=auto /work/zx10-pruned/src $Y/src
mkdir $Y/tree
( cd /work/zx9-combined/tree && for f in * .[!.]*; do [ "$f" = target ] || [ ! -e "$f" ] || cp -a --reflink=auto "$f" $Y/tree/; done )
rm -rf $Y/tree/benchmark-results/scratch
grep -rl /work/zx10-pruned $Y/src | xargs sed -i s#/work/zx10-pruned#/work/zx11-lead#g
python3 /work/wBlead-host/route_print.py $Y/tree/crates/flock-core/src/zerocheck.rs
( cd /work && diff -ruN -x target -x scratch zx9-combined/tree/crates zx11-lead/tree/crates > $Y/logs/tree-vs-zx9-combined.diff || true )
$Y/src/run.sh build
grep -c '^error' $Y/logs/build.log || true
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
/work/zx10-pruned/src/run.sh vector $Y/logs/ref-zx10-pruned.proof > $Y/logs/ref-vector.log 2>&1
for check in vector test false sparse-test; do
    $Y/src/run.sh "$check" > "$Y/logs/$check.log" 2>&1 || echo "$check: nonzero exit"
    grep "RESULT" "$Y/logs/$check.log" | tail -1
done
sha256sum $Y/vec.proof $Y/logs/ref-zx10-pruned.proof
cmp $Y/vec.proof $Y/logs/ref-zx10-pruned.proof && echo "VECTOR IDENTICAL"
du -sh $Y; df -h / | tail -1
