#!/bin/sh
# Test the integrated candidate using the checksum-pinned Apple verifier.
# The tree must be at 13f9c4b2 with apple-candidate.patch applied.
# Defaults are correctness smoke tests, not a ranked performance session.
set -eu
TREE=${1:?candidate checkout}
WORKER=${2:?built worker executable}
OUT=${3:?new diagnostic output directory}
LOG=${4:-18}
RUNS=${5:-2}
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
# Disable optional GPU and speculative extra warmup paths for this CPU-only check.
export FLOCK_NO_GPU_COMMIT=1 FLOCK_NO_GPU_METALLIB=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_SEED_PIPE=1
"$TREE/benchmark-tools/trusted/flock_benchmark_verifier" "$WORKER" "$OUT/scratch" "$OUT/score.json" "$OUT/summary.md" "$LOG" 1 0 "$RUNS" "$OUT/worker.sb"
