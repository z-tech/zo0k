#!/bin/bash
# KS5 later-round screen. Run under ~/bench-run.
B=/work/zx6-ks/tree/target/challenge/examples/ks5_later
for m in 32 33 32 33; do
  docker exec bench bash -lc "RAYON_NUM_THREADS=16 FLOCK_ZC_TIMING=1 $B zc $m 7" >> ~/zx6-ks/logs/ks/ks5-zc-$m.log 2>&1
done
docker exec bench bash -lc "RAYON_NUM_THREADS=16 $B clmul 7; RAYON_NUM_THREADS=8 $B clmul 7" > ~/zx6-ks/logs/ks/ks5-clmul.log 2>&1
