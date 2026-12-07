#!/usr/bin/env bash
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
T=${1:-zx10-pruned}
FLOCK_ZC_TIMING=1 Q_WARM=2 /work/$T/src/run.sh time 3
