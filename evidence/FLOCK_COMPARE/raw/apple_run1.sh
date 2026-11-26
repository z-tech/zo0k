#!/bin/zsh
# usage: run1.sh <log2> <profile> <runs> <out> [threads]
cd /private/tmp/flock_apple/build
export RAYON_NUM_THREADS=${5:-1} FLOCK_NO_GPU_COMMIT=1 FLOCK_NO_GPU_METALLIB=1 FLOCK_NO_READY_PAUSE=1 FLOCK_NO_SEED_PIPE=1 FLOCK_NO_EPOOL_RELAY=1 FLOCK_NO_EPOOL_HOT=1 FLOCK_NO_EPOOL_LINGER=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_PHASE_POOLS=1 FLOCK_NO_OPEN_POOL=1 FLOCK_NO_HOT_POOL=1 FLOCK_NO_HOT_PROVE=1 FLOCK_GAP_TIMING=1
/usr/bin/time -l ./target/release/examples/flock_cmp $1 $2 $3 blake3 blake3 > $4 2>&1
