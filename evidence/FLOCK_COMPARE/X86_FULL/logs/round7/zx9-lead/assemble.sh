#!/bin/bash
# worker B: zx9-lead tree = leader crates (flock-core whole, flock-prover/src) + re-applied Zook hooks; then build
docker exec bench bash -lc "
set -e
T=/work/zx9-lead/tree
rm -rf \$T/crates/flock-core \$T/crates/flock-prover/src
cp -a /work/fcm-lead/crates/flock-core \$T/crates/
cp -a /work/fcm-lead/crates/flock-prover/src \$T/crates/flock-prover/
cd \$T && tar xzf /work/wB/hooks-files.tgz
echo files differing from the leader:; diff -rq /work/fcm-lead/crates \$T/crates | grep -v examples || true
"
