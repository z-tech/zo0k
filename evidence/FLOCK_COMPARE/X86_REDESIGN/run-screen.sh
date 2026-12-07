#!/usr/bin/env bash
set -euo pipefail
ROOT=/work/zx4
b=$ROOT/tree/target/challenge/examples/qe2e_p4
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16 ZC_CANONICAL=1 ZC_COMPACT_AB=1 ZC_LOWER_VEC=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 ZC_PASS8=0 Q_WARM=5
export ZC_AB_PARTIAL=0 ZC_L0_FACTORED=1 ZC_L0_MAP_TABLE=1 ZC_L0_MAP_REUSE=1
# Isolated routing checks: environment flags are read once per process.
for f in 0 1; do for t in 0 1; do for r in 0 1; do
  name=route-$f$t$r
  ZC_L0_FACTORED=$f ZC_L0_MAP_TABLE=$t ZC_L0_MAP_REUSE=$r "$b" canonical-vector "$ROOT/$name.proof" > "$ROOT/logs/$name.log" 2>&1
  cmp "$ROOT/p4.proof" "$ROOT/$name.proof"
done; done; done
run() { local name=$1; shift; env "$@" "$b" time 11 > "$ROOT/logs/$name.log" 2>&1; grep -E 'MEDIAN TOTAL|MEDIAN witness|MEDIAN opening |RESULT' "$ROOT/logs/$name.log"; }
run input-mat-1 ZC_CLOSED_INPUT=0
run input-closed-1 ZC_CLOSED_INPUT=1
run input-closed-2 ZC_CLOSED_INPUT=1
run input-mat-2 ZC_CLOSED_INPUT=0
run opening-legacy ZC_CLOSED_INPUT=0 ZC_L0_FACTORED=0 ZC_L0_MAP_TABLE=0 ZC_L0_MAP_REUSE=0
run opening-current ZC_CLOSED_INPUT=0
run threads8 ZC_CLOSED_INPUT=0 RAYON_NUM_THREADS=8 Q_FRONT_THREADS=8
run threads12 ZC_CLOSED_INPUT=0 RAYON_NUM_THREADS=12 Q_FRONT_THREADS=12
run threads16 ZC_CLOSED_INPUT=0
