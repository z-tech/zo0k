#!/usr/bin/env bash
# host-side: perf counters on the in-cache spin, one thread pinned to cpu 2. Prints per-word-pair figures.
B=~/zx11-ag/tree/target/challenge/examples/agk2_bench
EV=task-clock,cycles,ref-cycles,instructions,uops_dispatched.port_0,uops_dispatched.port_1,uops_dispatched.port_5_11,uops_dispatched.port_2_3_10,uops_dispatched.port_4_9,uops_dispatched.port_7_8,uops_issued.any
N=${ROUNDS:-4000}
for v in "$@"; do
  RAYON_NUM_THREADS=1 taskset -c 2 perf stat -x, -e $EV $B spin $v $N 2>&1 | awk -F, -v n=$N '/^spin/{s=$0} /,/{v[$3]=$1} END{w=n*8192; printf "%s | ms %.1f GHz %.2f | per word: cyc %.2f ref %.2f ins %.1f p0 %.2f p1 %.2f p5 %.2f load %.2f store %.2f/%.2f issued %.2f\n", s, v["task-clock:u"], v["cycles:u"]/v["task-clock:u"]/1e6, v["cycles:u"]/w, v["ref-cycles:u"]/w, v["instructions:u"]/w, v["uops_dispatched.port_0:u"]/w, v["uops_dispatched.port_1:u"]/w, v["uops_dispatched.port_5_11:u"]/w, v["uops_dispatched.port_2_3_10:u"]/w, v["uops_dispatched.port_4_9:u"]/w, v["uops_dispatched.port_7_8:u"]/w, v["uops_issued.any:u"]/w}'
done
