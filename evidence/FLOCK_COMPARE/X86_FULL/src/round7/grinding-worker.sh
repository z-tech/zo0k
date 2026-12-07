#!/usr/bin/env bash
# Inside bench, with the login environment and the exclusive bench lock held.
set -eu
cd /work
mkdir zx9-grinding
cd zx9-grinding
cp -a --reflink=always ../zx9/src ../zx9/tree .
sed -i 's@/work/zx9@/work/zx9-grinding@g' src/*.rs src/run.sh
cp ../zx7-grind/src/pk/{qopen_params,qverify_params}.rs src/pk/
sed -i 's/const KAPPA0: usize = 320;/const KAPPA0: usize = 324;/;s/u2\[102\]/u2[104]/g' src/qe2e_x86.rs
mkdir logs
src/run.sh build
for check in vector test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT .*PASS" "logs/$check.log"
done
../zx7-grind/src/run.sh vector /work/zx9-grinding/reference.proof > logs/reference.log
cmp vec.proof reference.proof
for build in zx9 zx9-grinding; do
    ZOOK_ROOT=/work/"$build" BLAKE3_WARMUP_RUNS=2 BLAKE3_RUNS=3 BENCHMARK_OUTPUT_DIR="/work/zx9-grinding/logs/$build" /work/zx9/zook-bench.sh > "logs/$build.log" 2>&1
done
