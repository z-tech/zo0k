#!/usr/bin/env bash
set -euo pipefail
ROOT=/work/zx4
b=$ROOT/tree/target/challenge/examples/qe2e_p4
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16 ZC_CANONICAL=1 ZC_COMPACT_AB=1 ZC_LOWER_VEC=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 ZC_PASS8=0 Q_WARM=5
export ZC_CLOSED_INPUT=1 ZC_AB_PARTIAL=1 ZC_AB_DIRECT=0 ZC_L0_MAP_TABLE=0 ZC_L0_MAP_REUSE=0 ZC_L0_FACTORED=0
for mode in partial-test map-test source-test sparse-test test false; do
  "$b" "$mode" > "$ROOT/logs/final-$mode.log" 2>&1
  grep 'RESULT ' "$ROOT/logs/final-$mode.log"
done
"$b" canonical-vector "$ROOT/final.proof" > "$ROOT/logs/final-vector.log" 2>&1
cmp /work/zx3/final.proof "$ROOT/final.proof"
cp "$b" "$ROOT/final-bin"
for label in A1 B1 B2 A2; do
  exe=$ROOT/baseline-bin
  if [[ $label == B* ]]; then exe=$ROOT/final-bin; fi
  "$exe" time 31 > "$ROOT/logs/final-paired-$label.log" 2>&1
  echo "$label"
  grep -E 'MEDIAN TOTAL|MEDIAN witness|MEDIAN opening |proof bytes:|RESULT' "$ROOT/logs/final-paired-$label.log"
done
sha256sum "$ROOT/final-bin" "$ROOT/final.proof" /work/zx3/final-bin
