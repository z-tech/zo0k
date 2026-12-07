cd /work/zx7-cf
uptime > logs/c_fusion/abba-session.txt
i=0
for arm in A B B A; do
  i=$((i+1))
  if [ $arm = A ]; then (cd /work/zx6-comb && Q_WARM=5 src/run.sh time 21) > logs/c_fusion/abba-$i-zx6-comb.log 2>&1
  else ZC_CFUSE=1 Q_WARM=5 src/run.sh time 21 > logs/c_fusion/abba-$i-zx7-cf.log 2>&1; fi
done
uptime >> logs/c_fusion/abba-session.txt
sha256sum /work/zx6-comb/tree/target/challenge/examples/qe2e_p4 /work/zx7-cf/tree/target/challenge/examples/qe2e_p4 >> logs/c_fusion/abba-session.txt
for f in logs/c_fusion/abba-*.log; do
  echo "$f $(grep -E 'MEDIAN (TOTAL|  zero-check|  z-fold|verifier)|all proofs verified|RUNS' $f | sed -E 's/.*  ([0-9.]+) s .*/\1/' | tr '\n' ' ')"
  grep -oE 'proof [0-9]+ B' $f | awk '{print $2}' | sort -n | tail -1
done
