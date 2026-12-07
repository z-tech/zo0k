#!/usr/bin/env bash
# Round 8 worker B. Inside the container (bash -lc), under ~/bench-run, one lock hold: A = zx10-pruned (ZK-off incumbent,
# control-based tree), B = zx11-lead (same sources on the leader-based tree). Order A, B, B, A; 2 warm-ups + 3 proofs.
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
i=0
for b in zx10-pruned zx11-lead zx11-lead zx10-pruned; do
  i=$((i+1))
  FLOCK_ZC_TIMING=1 Q_WARM=2 /work/$b/src/run.sh time 3 > /work/zx11-lead/logs/ab-$i-$b.log 2>&1
done
