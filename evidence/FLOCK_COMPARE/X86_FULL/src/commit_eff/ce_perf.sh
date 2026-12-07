#!/bin/bash
# T11 hardware counters for one window of the Zook prover (runs INSIDE one ~/bench-run hold on the host):
#   ~/bench-run ~/ce/ce_perf.sh <name> <window: p2|wit|commit|prove> <copy> [ENV=VAL ...]
# perf stat -a starts with counters disabled; the prover enables/disables them around the window through a control FIFO
# (zc::perfctl). Counts are sums over 5 warm-ups + 11 proofs (16 windows), all 16 CPUs. Output ~/ce/logs/perf/<name>.{txt,log}
set -u
N=$1; W=$2; C=$3; shift 3
D=~/ce/logs/perf; mkdir -p $D
F=~/$C/perf; rm -f $F.ctl $F.ack; mkfifo $F.ctl $F.ack
EV=${CE_EV:-cycles,instructions,cache-misses,L1-dcache-load-misses,l2_rqsts.miss,l2_rqsts.references,memory_activity.stalls_l2_miss,memory_activity.stalls_l3_miss}
sudo perf stat -a ${CE_PERCPU:+-A} -D -1 --control fifo:$F.ctl,$F.ack -e $EV -o $D/$N.txt -- \
  docker exec bench bash -lc "cd /work/$C && env $* ZC_PERF_CTL=/work/$C/perf ZC_PERF_WIN=$W Q_WARM=5 src/run.sh time 11" > $D/$N.log 2>&1
rm -f $F.ctl $F.ack
grep -E "MEDIAN   transform|MEDIAN witness|all proofs" $D/$N.log | sed -E 's/ +/ /g; s/\(min.*//' | tr '\n' '|'; echo
grep -vE "^#|^$" $D/$N.txt
