#!/bin/bash
# worker B gate G3: one lock hold; A = zx8-match, B = zx9-lead; A/B/B/A with Q_WARM=2 time 3; then stage tables on both
TAG=${1:-g3}
L=/work/wB/logs; H=~/wB/logs
{ date -u +%FT%TZ; uptime; } > $H/$TAG.session.txt
i=0
for b in zx8-match zx9-lead zx9-lead zx8-match; do
  i=$((i+1))
  docker exec bench bash -lc "cd /work/$b/src && Q_WARM=2 ./run.sh time 3 > $L/$TAG.time.$i.$b.log 2>&1; echo $i $b rc=\$?; grep -E \"MEDIAN TOTAL|all proofs verified|proof bytes|MEDIAN verifier|disturbed\" $L/$TAG.time.$i.$b.log"
done
for b in zx8-match zx9-lead; do
  docker exec bench bash -lc "cd /work/$b/src && FLOCK_ZC_TIMING=1 ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/$TAG.stage.$b.log 2>&1; echo stage $b rc=\$?; grep -E \"MEDIAN TOTAL|all proofs verified\" $L/$TAG.stage.$b.log"
done
{ date -u +%FT%TZ; uptime; } >> $H/$TAG.session.txt
cat $H/$TAG.session.txt
