#!/bin/bash
# T12 timing session (one ~/bench-run hold):  ~/bench-run ~/util/util_session.sh <session> <label>=<copy>[,ENV=VAL...] ...
# Each arm: Q_WARM=5 run.sh time 21, in the given order; logs in ~/util/logs/<session>/<i>-<label>.log
S=$1; shift
L=~/util/logs/$S; mkdir -p $L
uptime > $L/session.txt; date -u +%FT%TZ >> $L/session.txt
i=1
for arm in "$@"; do
  lab=${arm%%=*}; rest=${arm#*=}; copy=${rest%%,*}; envs=""
  [[ "$rest" == *,* ]] && envs=$(echo "${rest#*,}" | tr ',' ' ')
  echo "$i $lab $copy [$envs]" >> $L/session.txt
  docker exec bench bash -lc "cd /work/$copy && env $envs ZC_STAGE_CPU=1 Q_WARM=5 src/run.sh time 21" > $L/$i-$lab.log 2>&1
  echo "$i $lab: $(grep -E 'MEDIAN TOTAL' $L/$i-$lab.log | awk '{print $7}') open $(grep -E 'MEDIAN opening' $L/$i-$lab.log | awk '{print $3}') front $(grep -E 'MEDIAN front' $L/$i-$lab.log | awk '{print $6}') cpu/wall $(grep -E '^run ' $L/$i-$lab.log | awk '{s+=$9} END {printf "%.2f", s/NR}') $(grep -c 'all self-checks true: true' $L/$i-$lab.log)"
  i=$((i+1))
done
uptime >> $L/session.txt
