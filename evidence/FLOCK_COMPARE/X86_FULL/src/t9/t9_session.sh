#!/bin/bash
# T9 timing session (runs INSIDE one ~/bench-run hold on the host):
#   ~/bench-run ~/t9/t9_session.sh <session-name> <label>=<copy>[,ENV=VAL...] ...
# Each argument is one arm, run in the given order (e.g. A B B A), with Q_WARM=5 run.sh time 21; logs in ~/t9/logs/<session>/.
set -u
S=$1; shift
L=~/t9/logs/$S; mkdir -p $L
uptime > $L/session.txt; date -u +%FT%TZ >> $L/session.txt
i=1
for arm in "$@"; do
  lab=${arm%%=*}; rest=${arm#*=}; copy=${rest%%,*}; envs=""
  [[ "$rest" == *,* ]] && envs=$(echo "${rest#*,}" | tr ',' ' ')
  echo "$i $lab $copy [$envs]" >> $L/session.txt
  docker exec bench bash -lc "cd /work/$copy && env $envs Q_WARM=5 src/run.sh time 21" > $L/$i-$lab.log 2>&1
  grep -E "MEDIAN TOTAL|all proofs verified|RESULT" $L/$i-$lab.log | tr '\n' ' ' | sed "s/^/$i $lab: /"; echo
  i=$((i+1))
done
uptime >> $L/session.txt
