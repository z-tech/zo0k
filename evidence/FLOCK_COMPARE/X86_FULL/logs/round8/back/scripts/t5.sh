export VARIANTS="std" TAG=t5
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs; T=/work/zx11-back; TAG=${TAG:-t1}
cp -r /work/zx11-back-in/. $T/src/ && cd $T/src && ./run.sh build | tail -1
grep -n "^error" -A12 $T/logs/build.log | head -60
./run.sh vector $L/new.proof > $L/new-vector.log 2>&1; sha256sum $L/base.proof $L/new.proof | cut -c1-20,60-
for v in $VARIANTS; do
  case $v in noov) E="ZC_L0_OVERLAP=0";; *) E="A=1";; esac
  env $E ZC_UTIL=1 ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/$TAG-$v.log 2>&1; tail -1 $L/$TAG-$v.log
done
./run.sh sparse-test 2>&1 | tail -3; ZC_BAS_T=1 Q_WARM=2 ./run.sh time 1 2>&1 | grep bas-blocked | tail -2
