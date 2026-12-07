export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs
i=0
for arm in zx10-pruned zx11-back zx11-back zx10-pruned; do
  i=$((i+1)); f=$L/abba-$i-$arm.log
  (cd /work/$arm/src && ZC_STAGE_CPU=1 FLOCK_ZC_TIMING=1 Q_WARM=2 ./run.sh time 3 > $f 2>&1)
  echo "$i $arm: $(grep -E 'MEDIAN TOTAL|MEDIAN   z-fold|MEDIAN   tail|MEDIAN opening|MEDIAN   zero-check|MEDIAN witness|MEDIAN level-0 commitment' $f | sed -E 's/ +/ /g; s/MEDIAN //; s/seed -> proof file//; s/\(gadget.*data\)//; s/lockstep \+ adapter//' | tr '\n' '|') $(grep -c 'verify Ok' $f) $(tail -1 $f)"
done
