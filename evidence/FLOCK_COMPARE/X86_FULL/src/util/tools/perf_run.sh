#!/bin/bash
# T12 utilization audit: one timing run with section marks (ZC_UTIL=1) and per-thread sampling of the prover.
#   ~/bench-run ~/util/perf_run.sh <name> <copy> [ENV=VAL ...]        (RUNS, Q_WARM, PERF_F from the environment)
# Sampling: software cpu-clock attached to the prover process (all threads, inherited), so only running prover threads are
# sampled and idle CPUs are not woken by the profiler; timestamps on CLOCK_MONOTONIC (the clock of the UTIL marks).
# PERF_F=0: marks only, no profiler. Output in ~/util/logs/<name>/.
n=$1; c=$2; shift 2
L=~/util/logs/$n; mkdir -p $L
F=${PERF_F:-4001}
echo "copy $c env $* freq $F runs ${RUNS:-11} warm ${Q_WARM:-3} $(date -u +%FT%TZ)" > $L/meta.txt
docker exec bench bash -lc "cd /work/$c && env $* ZC_UTIL=1 Q_WARM=${Q_WARM:-3} src/run.sh time ${RUNS:-11}" > $L/run.log 2> $L/run.err &
if [ "$F" != 0 ]; then
  for i in $(seq 1 200); do pid=$(pgrep -x qe2e_p4 | head -1); [ -n "$pid" ] && break; sleep 0.01; done
  sudo perf record -p $pid -e cpu-clock -F $F -k CLOCK_MONOTONIC -o $L/perf.data > $L/perf.err 2>&1
fi
wait
grep -E "MEDIAN TOTAL|all proofs|RESULT" $L/run.log
[ "$F" = 0 ] && exit 0
# symbols: the container's /work is the host's home; its libc comes from the overlay root
M=$(docker inspect bench --format '{{.GraphDriver.Data.MergedDir}}')
S=~/util/symfs; mkdir -p $S; [ -e $S/work ] || ln -s /home/ec2-user $S/work
for d in usr lib lib64; do [ -e $S/$d ] || sudo ln -s $M/$d $S/$d; done
sudo perf script -f -i $L/perf.data --ns -F comm,pid,tid,time,ip,sym,dso --symfs $S --kallsyms /proc/kallsyms 2> $L/script.err > $L/samples.txt
sudo rm -f $L/perf.data
wc -l < $L/samples.txt
python3 ~/util/util_table.py $L ${MARKS:+~/util/logs/$MARKS} > $L/table.txt 2> $L/table.err; tail -2 $L/table.err
