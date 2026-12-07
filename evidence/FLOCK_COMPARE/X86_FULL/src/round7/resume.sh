#!/usr/bin/env bash
# Host side. Invoke with ~/bench-run bash resume.sh and a fresh directory name.
set -eu
tag=${1:?supply an unused session name}
[[ "$tag" =~ ^[a-zA-Z0-9_-]+$ ]]
cd ~
mkdir "$tag"
cd "$tag"
for build in zx8-match fcm-lead zx9; do
    out="/work/$tag/$build"
    if [[ "$build" = fcm-lead ]]; then
        docker exec -w /work/fcm-lead -e BLAKE3_WARMUP_RUNS=2 -e BLAKE3_RUNS=3 -e FLOCK_REQUIRE_SANDBOX=1 -e BENCHMARK_OUTPUT_DIR="$out" bench ./benchmark.sh > "$build.log" 2>&1
    else
        docker exec -e ZOOK_ROOT="/work/$build" -e BLAKE3_WARMUP_RUNS=2 -e BLAKE3_RUNS=3 -e BENCHMARK_OUTPUT_DIR="$out" bench "/work/$build/zook-bench.sh" > "$build.log" 2>&1
    fi
done
for mode in 0 1 2 3; do
    if [[ "$mode" = 3 ]]; then
        for check in test false sparse-test; do
            docker exec -w /work/zx9-nozk/src -e ZK_OFF=3 bench ./run.sh "$check" > "mode3-$check.log" 2>&1
            grep -q "RESULT $check: PASS" "mode3-$check.log"
        done
    fi
    docker exec -w /work/zx9-nozk/src -e ZK_OFF="$mode" -e Q_WARM=2 bench ./run.sh time 3 > "mode$mode.log" 2>&1
    grep -q 'all proofs verified, all self-checks true: true' "mode$mode.log"
done
echo complete
