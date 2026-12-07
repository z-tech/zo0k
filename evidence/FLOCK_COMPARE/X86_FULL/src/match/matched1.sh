#!/bin/bash
# host side; run under ~/bench-run. Zook (matched harness), Flock (official), Zook again. 5 warm-ups + 20 trials each.
L=~/zx8-match/logs/matched1; mkdir -p $L; uptime > $L/session.txt
docker exec bench bash -lc "BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 BENCHMARK_OUTPUT_DIR=/work/zx8-match/bench-results /work/zx8-match/zook-bench.sh" > $L/zook-1.log 2>&1
cp ~/zx8-match/bench-results/score.json $L/zook-1-score.json 2>/dev/null
docker exec bench bash -lc "cd /work/fcm && BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh" > $L/flock-1.log 2>&1
docker exec bench bash -lc "BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 BENCHMARK_OUTPUT_DIR=/work/zx8-match/bench-results /work/zx8-match/zook-bench.sh" > $L/zook-2.log 2>&1
cp ~/zx8-match/bench-results/score.json $L/zook-2-score.json 2>/dev/null
uptime >> $L/session.txt
