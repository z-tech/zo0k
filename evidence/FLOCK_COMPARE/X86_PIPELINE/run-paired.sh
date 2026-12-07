#!/usr/bin/env bash
# Inside the container. A = the previous build (X86_REASSESS, qe2e_rate_compact), B = this build. Order A1 B1 B2 A2.
set -euo pipefail
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16 Q_WARM=5
export ZC_CANONICAL=1 ZC_COMPACT_AB=1 ZC_LOWER_VEC=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 ZC_PASS8=0
LOG=/work/zx3/logs
for item in A1 B1 B2 A2; do
  if [[ "$item" == A* ]]; then bin=/work/zx-reassess/tree/target/challenge/examples/qe2e_rate_compact; else bin=/work/zx3/final-bin; fi
  out="$LOG/paired-$item.log"
  timeout 300 "$bin" time 21 > "$out" 2>&1
  echo "$item"
  grep -E "MEDIAN TOTAL|MEDIAN witness|MEDIAN level-0 commitment|MEDIAN .*zero-check|MEDIAN opening |MEDIAN verifier|proof bytes|all proofs verified|RESULT" "$out"
done
