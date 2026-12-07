#!/bin/bash
# A/B/B/A same-session timing: A = zx6-ag (current best, UD), B = zx6-ld (list-decoding profile). Usage: abba.sh <label>
L=~/zx6-ld/logs/abba-$1; mkdir -p $L
{ date -u; uptime; } > $L/session.txt
i=1; for d in zx6-ag zx6-ld zx6-ld zx6-ag; do docker exec bench bash -lc "Q_WARM=5 /work/$d/src/run.sh time 21" > $L/time-$i-$d.log 2>&1; echo "$i $d rc=$?" >> $L/session.txt; i=$((i+1)); done
{ date -u; uptime; } >> $L/session.txt
