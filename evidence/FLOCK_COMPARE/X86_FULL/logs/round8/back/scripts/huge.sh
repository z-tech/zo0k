export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs
i=0
for h in 0 1 1 0; do
  i=$((i+1)); f=$L/huge-$i-h$h.log
  (cd /work/zx11-back/src && ZC_HUGE=$h ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $f 2>&1)
  echo "$i huge=$h: $(grep -E 'MEDIAN TOTAL|MEDIAN   z-fold|MEDIAN opening|MEDIAN   zero-check|MEDIAN witness|MEDIAN level-0 commitment|L0 witness fold' $f | sed -E 's/ +/ /g; s/MEDIAN //; s/seed -> proof file//; s/lockstep \+ adapter//; s/\(min[^)]*\)//; s/\([0-9., ]*\)//' | tr '\n' '|') $(tail -1 $f)"
done
grep -i hugepages /proc/meminfo | head -3
