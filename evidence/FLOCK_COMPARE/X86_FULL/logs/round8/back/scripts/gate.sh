L=/work/zx11-back-logs; T=/work/zx11-back
cp -r /work/zx11-back-in/. $T/src/ && cd $T/src && ./run.sh build | tail -1
grep -c "^error" $T/logs/build.log
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
(cd /work/zx10-pruned/src && ./run.sh vector $L/gate-base3.proof > $L/gate-base3-vector.log 2>&1)
./run.sh vector $L/gate-new3.proof > $L/gate-new3-vector.log 2>&1
sha256sum $L/gate-base3.proof $L/gate-new3.proof; stat -c %s $L/gate-new3.proof
for a in test false sparse-test; do ./run.sh $a > $L/gate-$a.log 2>&1; echo "$a: $(tail -1 $L/gate-$a.log)"; done
unset ZK_OFF ZK_T ZK_POW
(cd /work/zx10-pruned/src && ./run.sh vector $L/gate-base0.proof > $L/gate-base0-vector.log 2>&1)
./run.sh vector $L/gate-new0.proof > $L/gate-new0-vector.log 2>&1
sha256sum $L/gate-base0.proof $L/gate-new0.proof
for a in test false; do ./run.sh $a > $L/gate-zk-$a.log 2>&1; echo "zk-on $a: $(tail -1 $L/gate-zk-$a.log)"; done
df -h / | tail -1
