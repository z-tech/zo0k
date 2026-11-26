#!/bin/zsh
# usage: run.sh <log2> <profile> <runs> <outfile> [merkle] [fs]
cd /private/tmp/flock_cmp/zlock
export RAYON_NUM_THREADS=1 FLOCK_NO_GPU=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_PHASE_POOLS=1 FLOCK_NO_WITNESS_PHASE_POOL=1 FLOCK_NO_OPEN_POOL=1 FLOCK_NO_SEED_PIPE=1 FLOCK_NO_STASH_HELPER=1 FLOCK_NO_HOT_POOL=1 FLOCK_GAP_TIMING=1
/usr/bin/time -l ./target/release/examples/flock_cmp $1 $2 $3 ${5:-blake3} ${6:-blake3} > $4 2>&1
