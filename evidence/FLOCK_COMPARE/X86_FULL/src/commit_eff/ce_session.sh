#!/bin/bash
# T11 (commitment efficiency) timing session; runs INSIDE one ~/bench-run hold on the host:
#   ~/bench-run ~/ce/ce_session.sh <session-name> <label>=<copy>[,ENV=VAL...] ...
# Each argument is one arm, run in the given order (e.g. A B B A) with Q_WARM=5 run.sh time $CE_N (default 21).
# Logs: ~/ce/logs/<session>/<i>-<label>.log. Env CE_N overrides the proof count; CE_WARM the warm-ups.
set -u
S=$1; shift
N=${CE_N:-21}; W=${CE_WARM:-5}
L=~/ce/logs/$S; mkdir -p $L
uptime > $L/session.txt; date -u +%FT%TZ >> $L/session.txt
i=1
for arm in "$@"; do
  lab=${arm%%=*}; rest=${arm#*=}; copy=${rest%%,*}; envs=""
  [[ "$rest" == *,* ]] && envs=$(echo "${rest#*,}" | tr ',' ' ')
  echo "$i $lab $copy [$envs]" >> $L/session.txt
  docker exec bench bash -lc "cd /work/$copy && env $envs Q_WARM=$W src/run.sh time $N" > $L/$i-$lab.log 2>&1
  grep -E "MEDIAN TOTAL|MEDIAN level-0 commitment|MEDIAN   transform|MEDIAN witness|all proofs verified|RESULT" $L/$i-$lab.log | sed -E 's/ +/ /g; s/\(min.*//' | tr '\n' '|' | sed "s/^/$i $lab: /"; echo
  i=$((i+1))
done
uptime >> $L/session.txt
