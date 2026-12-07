export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs
i=0
run() { i=$((i+1)); tag=$1; shift; f=$L/abl-$i-$tag.log; (cd /work/zx11-back/src && env "$@" ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $f 2>&1); echo "$i $tag: $(grep -E 'MEDIAN TOTAL|MEDIAN opening' $f | sed -E 's/ +/ /g; s/MEDIAN //; s/seed -> proof file//' | tr '\n' '|') $(tail -1 $f)"; }
run full A=1
run kfold_off ZC_KFOLD_ZMM=0
run maps_off ZC_L0_MAP_REUSE=0 ZC_L0_MAP_TABLE=0
run blocked_off ZC_BAS_BLOCKED=0
run dense_off ZC_DENSE_FUSE=0 ZC_DENSE_VEC=0 ZC_KUPD_FUSE=0
run full A=1
