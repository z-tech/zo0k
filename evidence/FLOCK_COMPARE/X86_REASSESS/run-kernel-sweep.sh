#!/usr/bin/env bash
set -euo pipefail
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16 Q_WARM=3 ZC_STREAM16=0
BIN=/work/zx-reassess/tree/target/challenge/examples/qe2e_reassess
LOG=/work/zx-reassess/logs
for spec in 0:4:0 0:4:1 1:1:1 1:2:1 1:4:1 1:8:1; do
  IFS=: read -r eight rows sparse <<< "$spec"
  out="$LOG/kernel-pass8-$eight-rows-$rows-sparse-$sparse.log"
  echo "CONFIG=$spec"
  ZC_PASS8=$eight ZC_PASS8_ROWS=$rows ZC_SPARSE_PAR=$sparse ZC_DFS_BYTES=131072 timeout 180 "$BIN" time 10 > "$out" 2>&1
  grep -E 'MEDIAN TOTAL|MEDIAN level-0 commitment|MEDIAN opening |all proofs verified|RESULT' "$out"
done
