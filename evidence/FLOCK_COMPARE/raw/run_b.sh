#!/bin/zsh
cd /private/tmp/flock_cmp/zlock
export RAYON_NUM_THREADS=1 FLOCK_NO_GPU=1 FLOCK_NO_PHASE_POOLS=1 FLOCK_NO_WITNESS_PHASE_POOL=1 FLOCK_NO_OPEN_POOL=1 FLOCK_NO_SEED_PIPE=1 FLOCK_NO_STASH_HELPER=1 FLOCK_NO_HOT_POOL=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_GAP_TIMING=1
i=0
for u in 10432 11264 15409 10432 11264 15409; do
  i=$((i+1))
  ./target/release/examples/step1_zc $u 7 > out/s1b_zc_${i}_${u}.txt 2>&1
done
