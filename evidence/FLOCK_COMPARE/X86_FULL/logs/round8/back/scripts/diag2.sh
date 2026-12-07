export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs; T=/work/zx11-back
cp -r /work/zx11-back-in/. $T/src/ && cd $T/src && ./run.sh build | tail -1
ZC_L0_OVERLAP=0 ZC_UTIL=1 ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/d2-noov.log 2>&1; tail -1 $L/d2-noov.log
ZC_BAS_HALF=1 ZC_UTIL=1 ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/d2-bashalf.log 2>&1; tail -1 $L/d2-bashalf.log
ZC_UTIL=1 ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/d2-base.log 2>&1; tail -1 $L/d2-base.log
