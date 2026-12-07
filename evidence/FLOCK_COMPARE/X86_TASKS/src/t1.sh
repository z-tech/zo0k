#!/bin/bash
L=~/zx5/logs; B=/work/zx5/tree/target/challenge/examples/ag_screen
sleep 20; uptime > $L/t1-time.log
for spec in "16 full" "8 full" "16 stored" "8 stored" "16 full-naive"; do
  set -- $spec
  docker exec bench bash -lc "RAYON_NUM_THREADS=$1 $B $2 7" >> $L/t1-time.log 2>&1
done
docker exec bench bash -lc "$B steps" >> $L/t1-time.log 2>&1
uptime > $L/t1-control.log
echo "== W2 (ZC_GEN_DIAG=2)" >> $L/t1-control.log
docker exec bench bash -lc "ZC_P1_MODE=9 ZC_GEN_DIAG=2 /work/zx5/src/run.sh time 7" >> $L/t1-control.log 2>&1
echo "== W3 (ZC_GEN_DIAG=3)" >> $L/t1-control.log
docker exec bench bash -lc "ZC_P1_MODE=9 ZC_GEN_DIAG=3 /work/zx5/src/run.sh time 7" >> $L/t1-control.log 2>&1
echo "== X (FLOCK_ZC_TIMING=1)" >> $L/t1-control.log
docker exec bench bash -lc "FLOCK_ZC_TIMING=1 /work/zx5/src/run.sh time 7" >> $L/t1-control.log 2>&1
echo T1-DONE >> $L/t1-control.log
