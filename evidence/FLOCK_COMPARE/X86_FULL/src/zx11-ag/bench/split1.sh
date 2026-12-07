#!/usr/bin/env bash
# thread placement screen on the unmodified incumbent binary: default (both arms share the 16-thread pool) vs ZC_AG_SPLIT=1 (9 AB / 7 C SMT pools)
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18 FLOCK_ZC_TIMING=1 Q_WARM=2
L=/work/zx11-ag/logs
/work/zx10-pruned/src/run.sh time 3 > $L/split-A1.log 2>&1
ZC_AG_SPLIT=1 /work/zx10-pruned/src/run.sh time 3 > $L/split-B1.log 2>&1
ZC_AG_SPLIT=1 /work/zx10-pruned/src/run.sh time 3 > $L/split-B2.log 2>&1
/work/zx10-pruned/src/run.sh time 3 > $L/split-A2.log 2>&1
for f in A1 B1 B2 A2; do echo "== $f"; grep "round1 AB" $L/split-$f.log | tail -3; grep "MEDIAN TOTAL\|all proofs" $L/split-$f.log; done
