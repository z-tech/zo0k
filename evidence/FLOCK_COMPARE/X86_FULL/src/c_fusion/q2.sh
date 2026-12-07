cd /work/zx7-cf
src/run.sh build 2>&1 | tail -1; grep -A10 ^error logs/build.log | head -30
ZC_CFUSE=2 src/run.sh vector /work/zx7-cf/vec-chk.proof 2>&1 | grep -E "cfuse" | sort | uniq -c
ZC_CFUSE=1 src/run.sh vector /work/zx7-cf/vec-on.proof 2>&1 | tail -1; cmp vec-on.proof /work/zx6-comb/vec.proof && echo IDENTICAL-ON
ZC_CFUSE=1 FLOCK_NO_ZC_R2_CANON_ELIDE=1 src/run.sh vector /work/zx7-cf/vec-on2.proof 2>&1 | tail -1; cmp vec-on2.proof /work/zx6-comb/vec.proof && echo IDENTICAL-ON-NOELIDE
for m in 0 1 2 2 1 0; do
  unset FLOCK_NO_ZC_R2_CANON_ELIDE; c=$m; if [ $m = 2 ]; then c=1; export FLOCK_NO_ZC_R2_CANON_ELIDE=1; fi
  FLOCK_ZC_TIMING=1 ZC_CFUSE=$c Q_WARM=3 src/run.sh time 11 > logs/c_fusion/q2-$m-$RANDOM.log 2>&1
done
for f in logs/c_fusion/q2-*.log; do
  r1=$(grep "round1 AB" $f | sed -E 's/.*-> ([0-9.]+) ms/\1/' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  r2=$(grep "round2 fused fold" $f | awk '{print $5}' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  r3=$(grep "rounds 3+ tail" $f | awk '{print $5}' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  echo "$f r1=$r1 r2=$r2 r3=$r3 $(grep -E 'MEDIAN (TOTAL|  zero-check|  z-fold)|all proofs verified' $f | sed -E 's/.*  ([0-9.]+) s .*/\1/' | tr '\n' ' ')"
done
