#!/usr/bin/env bash
# DQ-tail A/B/B/A inside the container. A = /work/zx6 (baseline), B = /work/zx6-dq with ZOOK_DQ_TAIL=1.
set -u
L=/work/zx6-dq/logs/dq/ab-$(date -u +%H%M%S); mkdir -p $L
uptime > $L/uptime-start.txt
for arm in A1 B1 B2 A2; do
  case $arm in
    A*) Q_WARM=5 /work/zx6/src/run.sh time 21 > $L/$arm.log 2>&1 ;;
    B*) ZOOK_DQ_TAIL=1 Q_WARM=5 /work/zx6-dq/src/run.sh time 21 > $L/$arm.log 2>&1 ;;
  esac
  echo "$arm rc=$? $(grep -c 'verify Ok' $L/$arm.log) verified"
done
# Zero-check split, alternating, ZC timing on.
for arm in ZA1 ZB1 ZB2 ZA2; do
  case $arm in
    ZA*) FLOCK_ZC_TIMING=1 Q_WARM=3 /work/zx6/src/run.sh time 11 > $L/$arm.log 2>&1 ;;
    ZB*) FLOCK_ZC_TIMING=1 ZOOK_DQ_TAIL=1 Q_WARM=3 /work/zx6-dq/src/run.sh time 11 > $L/$arm.log 2>&1 ;;
  esac
  echo "$arm rc=$? $(grep -c 'verify Ok' $L/$arm.log) verified"
done
uptime > $L/uptime-end.txt
echo LOGDIR $L
