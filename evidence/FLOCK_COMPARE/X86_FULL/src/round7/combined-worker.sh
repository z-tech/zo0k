#!/usr/bin/env bash
set -eu
cd /work
mkdir zx9-combined
cd zx9-combined
cp -a --reflink=always ../zx9/src ../zx9-lead/tree .
sed -i 's@/work/zx9@/work/zx9-combined@g' src/*.rs src/run.sh
mkdir logs
src/run.sh build
for check in vector test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT .*PASS" "logs/$check.log"
done
cmp vec.proof /work/zx7-small/vec.proof
for build in zx9-combined zx9; do
    ZOOK_ROOT=/work/"$build" BLAKE3_WARMUP_RUNS=2 BLAKE3_RUNS=3 BENCHMARK_OUTPUT_DIR="/work/zx9-combined/logs/$build" /work/zx9/zook-bench.sh > "logs/$build.log" 2>&1
done
