#!/usr/bin/env bash
set -eu
cd /work
outdir="/work/${1:?new session name}"
mkdir "$outdir"
export BLAKE3_WARMUP_RUNS=2 BLAKE3_RUNS=3
for arm in domain flock incumbent; do
    export BENCHMARK_OUTPUT_DIR="$outdir/$arm"
    if [[ $arm = flock ]]; then
        (cd /work/fcm-lead && FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh) > "$outdir/$arm.log" 2>&1
    else
        build=zx9-nzmatched
        mode=2
        if [[ $arm = domain ]]; then build=zx10-domain; mode=3; fi
        wrapper="$outdir/$arm.sh"
        printf '#!/bin/bash\nexport ZK_OFF=%d ZK_T=375,160,115,99 ZK_POW=18,18,18,18\nexec /work/%s/tree/target/challenge/examples/qe2e_p4 "$@"\n' "$mode" "$build" > "$wrapper"
        chmod +x "$wrapper"
        ZOOK_ROOT="/work/$build" ZOOK_WORKER="$wrapper" /work/zx9/zook-bench.sh > "$outdir/$arm.log" 2>&1
    fi
done
