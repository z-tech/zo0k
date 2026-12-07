#!/usr/bin/env bash
# Inside bench under ~/bench-run. Compare the parameter change with the pinned opponent.
set -eu
cd /work
mkdir round7-final-compare
export BLAKE3_WARMUP_RUNS=2 BLAKE3_RUNS=3
for build in zx9-grinding fcm-lead zx9; do
    export BENCHMARK_OUTPUT_DIR="/work/round7-final-compare/$build"
    log="/work/round7-final-compare/$build.log"
    if [[ "$build" = fcm-lead ]]; then
        (cd /work/fcm-lead && FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh) > "$log" 2>&1
    else
        ZOOK_ROOT="/work/$build" /work/zx9/zook-bench.sh > "$log" 2>&1
    fi
done
