#!/usr/bin/env bash
# host-side perf: hot mode (in cache, no rayon), T threads. usage: p2.sh <threads> <cpulist> <rounds> variants...
B=~/zx11-ag/tree/target/challenge/examples/agk2_bench
T=$1; C=$2; N=$3; shift 3
for v in "$@"; do
  taskset -c $C perf stat -x, -e task-clock,cycles,instructions,uops_dispatched.port_0,uops_dispatched.port_1,uops_dispatched.port_5_11,uops_issued.any $B hot $v $T $N 2>&1 | awk -F, -v n=$N -v t=$T '/^hot/{s=$1 FS $2} /,/{split($3,q,":"); v[q[1]]=$1} END{w=n*8192*t; printf "%s | GHz %.2f | per word pair: thread-cycles %.2f instr %.2f issued %.2f p0 %.2f p5+p11 %.2f p1 %.2f\n", s, v["cycles"]/v["task-clock"]/1e6, v["cycles"]/w, v["instructions"]/w, v["uops_issued.any"]/w, v["uops_dispatched.port_0"]/w, v["uops_dispatched.port_5_11"]/w, v["uops_dispatched.port_1"]/w}'
done
