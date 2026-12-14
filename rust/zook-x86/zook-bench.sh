#!/usr/bin/env bash
# Zook under Flock's harness timing (run inside the container). Same arguments as Flock's benchmark.sh passes to its verifier.
set -euo pipefail
ROOT=${ZOOK_ROOT:-/work/zx9}; TREE=$ROOT/tree
worker=${ZOOK_WORKER:-$TREE/target/challenge/examples/qe2e_p4}
harness=$TREE/target/challenge/flock_benchmark_harness
out=${BENCHMARK_OUTPUT_DIR:-$ROOT/bench-results}; mkdir -p "$out/scratch"; out=$(cd "$out" && pwd -P); scratch=$out/scratch
rm -f "$out/score.json" "$out/summary.md"
threads=${BLAKE3_THREADS:-$(nproc)}
command -v bwrap >/dev/null || { echo "bwrap required" >&2; exit 1; }
"$harness" "$worker" "$scratch" "$out/score.json" "$out/summary.md" "${BLAKE3_LOG2:-18}" "$threads" "${BLAKE3_WARMUP_RUNS:-20}" "${BLAKE3_RUNS:-100}" "$scratch"
cat "$out/summary.md"
