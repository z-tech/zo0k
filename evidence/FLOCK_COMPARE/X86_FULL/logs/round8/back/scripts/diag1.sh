export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs; T=${TREE:-/work/zx11-back}
run() { tag=$1; shift; ( cd $T/src && env "$@" ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/d-$tag.log 2>&1 ); echo "$tag: $(grep -E 'MEDIAN TOTAL|z-fold x3|MEDIAN opening|L0 witness|L0 folded' $L/d-$tag.log | sed -E 's/ +/ /g' | tr '\n' '|') $(tail -1 $L/d-$tag.log)"; }
run base A=1
run seq ZC_ZFOLD_SEQ=1
run notailpre ZC_TAIL_PRE=0
run nodyn FLOCK_NO_LC_DYNAMIC_TILES=1
run nooverlap ZC_L0_OVERLAP=0
run nogfni FLOCK_NO_LC_BM_GFNI=1
run base2 A=1
( cd $T/src && LINCHECK_TRACE=1 Q_WARM=2 ./run.sh time 1 > $L/d-lctrace.log 2>&1 )
