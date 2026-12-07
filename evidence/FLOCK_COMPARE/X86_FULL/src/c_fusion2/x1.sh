#!/usr/bin/env bash
# T13 X1: identity-C fold deferred beside round two (ZC_CDEFER=1). Build, identity, stage probe.
set -u
R=/work/zx8-cf; L=$R/logs/c_fusion2/x1pool; mkdir -p $L; cd $R
src/run.sh build 2>&1 | tail -1; grep -B2 -A14 '^error' logs/build.log | head -80; cp logs/build.log $L/build.log
ZC_CDEFER=1 src/run.sh vector $R/vec-cd1.proof > $L/vector-cd1.log 2>&1; tail -1 $L/vector-cd1.log; cmp vec-cd1.proof /work/zx7-small/vec.proof && echo IDENTICAL-CDEFER1
src/run.sh vector $R/vec-cd0.proof > $L/vector-cd0.log 2>&1; cmp vec-cd0.proof /work/zx7-small/vec.proof && echo IDENTICAL-CDEFER0
for m in 0 1 1 0; do FLOCK_SMT_SPLIT_DEBUG=1 ZC_CDEFER_POOL=1 FLOCK_ZC_TIMING=1 ZC_CDEFER=$m Q_WARM=3 src/run.sh time 9 > $L/probe-$m-$RANDOM.log 2>&1; done
for f in $L/probe-*.log; do
  r1=$(grep "round1 AB" $f | sed -E 's/.*-> ([0-9.]+) ms/\1/' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  r2=$(grep "round2 fused fold" $f | awk '{print $5}' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  r3=$(grep "rounds 3+ tail" $f | awk '{print $5}' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  cd=$(grep "deferred identity-C" $f | awk '{print $(NF-1)}' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  echo "$(basename $f) r1=$r1 r2=$r2 r3=$r3 cfold=$cd $(grep -E 'MEDIAN (TOTAL|  zero-check|  z-fold)|all proofs verified' $f | sed -E 's/.*  ([0-9.]+) s .*/\1/' | tr '\n' ' ')"
done
