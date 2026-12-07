#!/usr/bin/env bash
# host-side perf on full-size runs (rayon). usage: p3.sh <threads> <cpulist> <reps> variants...
B=~/zx11-ag/tree/target/challenge/examples/agk2_bench
T=$1; C=$2; N=$3; shift 3
for v in "$@"; do
  RAYON_NUM_THREADS=$T taskset -c $C perf stat -x, -e task-clock,cycles,instructions,uops_dispatched.port_0,mem_load_retired.l1_miss,mem_load_retired.l2_miss,mem_load_retired.l3_miss $B big $v $N 2>&1 | awk -F, '/^big/{s=$0} /,/{split($3,q,":"); v[q[1]]=$1} END{printf "%s | GHz %.2f | task-clock %.0f ms cycles %.0f M p0 %.0f M l1miss %.2f M l2miss %.2f M l3miss %.2f M\n", s, v["cycles"]/v["task-clock"]/1e6, v["task-clock"], v["cycles"]/1e6, v["uops_dispatched.port_0"]/1e6, v["mem_load_retired.l1_miss"]/1e6, v["mem_load_retired.l2_miss"]/1e6, v["mem_load_retired.l3_miss"]/1e6}'
done
