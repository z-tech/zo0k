cd /work/zx7-cf
for m in 0 1 2 3 3 2 1 0; do
  unset ZC_CF_SCREEN_R2 ZC_CF_SCREEN_FOLD FLOCK_V1_R1_SEQ
  case $m in 1) export ZC_CF_SCREEN_R2=1;; 2) export ZC_CF_SCREEN_FOLD=1;; 3) export ZC_CF_SCREEN_R2=1 ZC_CF_SCREEN_FOLD=1;; esac
  FLOCK_ZC_TIMING=1 Q_WARM=3 src/run.sh time 11 > logs/c_fusion/scr-$m-$RANDOM.log 2>&1
done
for m in 0 1 2 3; do for f in logs/c_fusion/scr-$m-*.log; do
  r2=$(grep "round2 fused fold" $f | awk '{print $5}' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  echo "$f r2med=$r2 $(grep -E 'MEDIAN (TOTAL|  zero-check|  z-fold)' $f | awk '{printf "%s ", $(NF-4)}')"
done; done
