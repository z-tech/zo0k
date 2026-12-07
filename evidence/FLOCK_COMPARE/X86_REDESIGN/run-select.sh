#!/usr/bin/env bash
set -euo pipefail
ROOT=/work/zx4
b=$ROOT/tree/target/challenge/examples/qe2e_p4
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16 ZC_CANONICAL=1 ZC_COMPACT_AB=1 ZC_LOWER_VEC=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 ZC_PASS8=0 Q_WARM=5 ZC_CLOSED_INPUT=1 ZC_AB_PARTIAL=1
run() { local name=$1; shift; env "$@" "$b" time 21 > "$ROOT/logs/select-$name.log" 2>&1; echo "$name"; grep -E 'MEDIAN TOTAL|MEDIAN witness|MEDIAN opening |RESULT' "$ROOT/logs/select-$name.log"; }
run legacy-open ZC_L0_FACTORED=0 ZC_L0_MAP_REUSE=0 ZC_L0_MAP_TABLE=0
run map-reuse ZC_L0_FACTORED=0 ZC_L0_MAP_REUSE=1 ZC_L0_MAP_TABLE=1
run factored ZC_L0_FACTORED=1 ZC_L0_MAP_REUSE=1 ZC_L0_MAP_TABLE=1
run inline ZC_L0_FACTORED=0 ZC_L0_MAP_REUSE=1 ZC_L0_MAP_TABLE=1 ZC_AB_DIRECT=3 ZC_AB_PARTIAL30=1
run map-reuse-again ZC_L0_FACTORED=0 ZC_L0_MAP_REUSE=1 ZC_L0_MAP_TABLE=1
