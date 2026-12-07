#!/bin/bash
L=~/zx5/logs
uptime > $L/t0-membw.log
for i in 1 2 3; do echo "== membw 16 run $i"; docker exec bench /work/membw 16 192; done >> $L/t0-membw.log 2>&1
echo "== membw 8" >> $L/t0-membw.log; docker exec bench /work/membw 8 192 >> $L/t0-membw.log 2>&1
uptime > $L/t0-sampled.log
( sleep 4; for i in 1 2 3; do echo "== MHz sample $i"; grep "cpu MHz" /proc/cpuinfo | sort | uniq -c | sort -rn | head -6; sleep 1; done; echo "== vmstat"; vmstat 1 10; echo "== perf stat"; sudo perf stat -a -e cycles,instructions,cpu-clock -- sleep 3 2>&1 | tail -12 ) > $L/t0-sample.log 2>&1 &
docker exec bench bash -lc "Q_WARM=3 /work/zx5/src/run.sh time 101" >> $L/t0-sampled.log 2>&1
wait; echo T0B-DONE >> $L/t0-sampled.log
