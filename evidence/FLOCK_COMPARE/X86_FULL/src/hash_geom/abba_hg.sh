#!/bin/bash
# Same-session timing, Q_WARM=5, 21 proofs per run. Order AG HG LD LD HG AG (A = zx6-ag incumbent, H = zx6-hg 28-byte nodes +
# halved L1 UD, L = zx6-ld list-decoding profile; zx6-ag and zx6-ld are read-only, only run). Usage: abba_hg.sh <label>
L=~/zx6-hg/logs/abba-$1; mkdir -p $L
{ date -u; uptime; } > $L/session.txt
i=1; for d in zx6-ag zx6-hg zx6-ld zx6-ld zx6-hg zx6-ag; do docker exec bench bash -lc "Q_WARM=5 /work/$d/src/run.sh time 21" > $L/time-$i-$d.log 2>&1; echo "$i $d rc=$?" >> $L/session.txt; i=$((i+1)); done
{ date -u; uptime; } >> $L/session.txt
