#!/bin/sh
# Actual pinned Apple verifier, default worker behavior, sandbox enabled.
set -eu
TREE=$1; WORKER=$2; OUT=$3; RUNS=${4:-3}; THREADS=${5:-6}; WARMUPS=${6:-0}
mkdir -p "$OUT/scratch"
OUT=$(CDPATH= cd -- "$OUT" && pwd -P)
(cd "$TREE/benchmark-tools/trusted" && shasum -a 256 -c SHA256SUMS)
cat > "$OUT/worker.sb" <<EOF
(version 1)
(allow default)
(deny network*)
(deny process-fork)
(deny file-write*)
(allow file-write* (subpath "$OUT/scratch"))
EOF
"$TREE/benchmark-tools/trusted/flock_benchmark_verifier" "$WORKER" "$OUT/scratch" "$OUT/score.json" "$OUT/summary.md" 18 "$THREADS" "$WARMUPS" "$RUNS" "$OUT/worker.sb"
