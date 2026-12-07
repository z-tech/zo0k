#!/usr/bin/env bash
# Round 8 worker B: per-round zero-check timing, zx9 (control tree) vs zx9-combined (leader tree), ZK on, one lock hold.
mkdir -p /work/wBlead-logs
for b in zx9 zx9-combined zx9-combined zx9; do
  echo "== $b $(date -u +%T)"
  FLOCK_ZC_TIMING=1 Q_WARM=2 /work/$b/src/run.sh time 3 2>&1
done > /work/wBlead-logs/diag1.log 2>&1
