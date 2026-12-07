#!/bin/bash
# Round 8 worker B, host side under ~/bench-run: instrumented marks of Flock control, Flock leader and the Zook ZK-off
# incumbent in one lock hold (same host state).
L=~/wBlead-host; mkdir -p $L
for t in fcm fcm-lead; do
  w=/work/$t/target/challenge-candidate/challenge/flock-benchmark-worker
  docker exec -e RAYON_NUM_THREADS=16 -e FLOCK_ZC_TIMING=1 bench bash -lc "cd /work/gap && python3 wtime.py $w 0" > $L/diag2-$t.out 2>&1
  cp ~/gap/w0.err $L/diag2-$t.err 2>/dev/null
done
docker exec -e ZK_OFF=3 -e ZK_T=375,160,115,99 -e ZK_POW=18,18,18,18 -e FLOCK_ZC_TIMING=1 -e Q_WARM=2 bench bash -lc "/work/zx10-pruned/src/run.sh time 3" > $L/diag2-zx10-pruned.log 2>&1
