#!/usr/bin/env bash
# T13 X2: transposed tiles captured by the identity-C fold, z-fold from tiles (ZC_TILES=1; 2 = check).
set -u
R=/work/zx8-cf; L=$R/logs/c_fusion2/x3; mkdir -p $L; cd $R
src/run.sh build 2>&1 | tail -1; grep -B2 -A14 '^error' logs/build.log | head -80; cp logs/build.log $L/build.log
ZC_TILE_QUAD=1 ZC_TILES=2 src/run.sh vector $R/vec-t2.proof > $L/vector-t2.log 2>&1; grep tiles-check $L/vector-t2.log; tail -1 $L/vector-t2.log; cmp vec-t2.proof /work/zx7-small/vec.proof && echo IDENTICAL-TILES2
ZC_TILES=1 src/run.sh vector $R/vec-t1.proof > $L/vector-t1.log 2>&1; cmp vec-t1.proof /work/zx7-small/vec.proof && echo IDENTICAL-TILES1
src/run.sh vector $R/vec-t0.proof > $L/vector-t0.log 2>&1; cmp vec-t0.proof /work/zx7-small/vec.proof && echo IDENTICAL-TILES0
for m in 1 3 3 1; do unset ZC_TILE_QUAD; t=$m; if [ $m = 3 ]; then export ZC_TILE_QUAD=1; t=1; fi; FLOCK_ZC_TIMING=1 ZC_TILES=$t Q_WARM=3 src/run.sh time 9 > $L/probe-$m-$RANDOM.log 2>&1; done
for f in $L/probe-*.log; do
  r1=$(grep "round1 AB" $f | sed -E 's/.*-> ([0-9.]+) ms/\1/' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  cf=$(grep "round1 AB" $f | sed -E 's/.*identity-C fold ([0-9.]+) ms.*/\1/' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  echo "$(basename $f) r1=$r1 cfold=$cf $(grep -E 'MEDIAN (TOTAL|  zero-check|  z-fold)|all proofs verified' $f | sed -E 's/.*  ([0-9.]+) s .*/\1/' | tr '\n' ' ')"
done
