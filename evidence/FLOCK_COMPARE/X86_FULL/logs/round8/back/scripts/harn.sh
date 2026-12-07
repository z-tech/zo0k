set -u
cd /work
outdir=/work/zx11-back-logs/harness-$(date +%H%M%S); mkdir -p "$outdir"
export BLAKE3_WARMUP_RUNS=2 BLAKE3_RUNS=3
ls /work/zx11-back/tree/target/challenge/flock_benchmark_harness > /dev/null || exit 3
for arm in pruned back flock back2 pruned2; do
    export BENCHMARK_OUTPUT_DIR="$outdir/$arm"
    if [[ $arm = flock ]]; then
        (cd /work/fcm-lead && FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh) > "$outdir/$arm.log" 2>&1
    else
        build=zx10-pruned; [[ $arm = back* ]] && build=zx11-back
        wrapper="$outdir/$arm.sh"
        printf '#!/bin/bash\nexport ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18\nexec /work/%s/tree/target/challenge/examples/qe2e_p4 "$@"\n' "$build" > "$wrapper"
        chmod +x "$wrapper"
        ZOOK_ROOT="/work/$build" ZOOK_WORKER="$wrapper" /work/zx9/zook-bench.sh > "$outdir/$arm.log" 2>&1
    fi
    echo "== $arm: $(tr -d '\n' < $outdir/$arm/score.json | cut -c1-600)"
done
echo $outdir
