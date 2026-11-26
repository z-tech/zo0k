#!/bin/zsh
# usage: run2.sh <log2> <profile> <runs> <out> <threads|default> <gpu:0|1>
cd /private/tmp/flock_apple/build
if [ "$5" != "default" ]; then export RAYON_NUM_THREADS=$5; fi
if [ "$5" = "1" ]; then export FLOCK_NO_EPOOL_RELAY=1 FLOCK_NO_EPOOL_HOT=1 FLOCK_NO_EPOOL_LINGER=1 FLOCK_NO_PHASE_POOLS=1 FLOCK_NO_OPEN_POOL=1 FLOCK_NO_HOT_POOL=1 FLOCK_NO_HOT_PROVE=1; fi
if [ "$6" = "0" ]; then export FLOCK_NO_GPU_COMMIT=1 FLOCK_NO_GPU_METALLIB=1; fi
export FLOCK_NO_READY_PAUSE=1 FLOCK_NO_SEED_PIPE=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_TMARK=1
/usr/bin/time -l ./target/release/examples/flock_cmp $1 $2 $3 blake3 blake3 > $4 2>&1
