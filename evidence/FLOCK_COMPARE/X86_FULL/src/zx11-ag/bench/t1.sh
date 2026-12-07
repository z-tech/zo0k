#!/usr/bin/env bash
# inside container: full-size timing, 16 threads, then 8 threads one per core
B=/work/zx11-ag/tree/target/challenge/examples/agk2_bench
echo "== 16 threads"; $B time 3 "$@"
echo "== 8 threads, cpus 0-7 (one per core)"; RAYON_NUM_THREADS=8 taskset -c 0-7 $B time 3 "$@"
