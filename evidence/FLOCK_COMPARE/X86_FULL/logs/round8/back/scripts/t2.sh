export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
L=/work/zx11-back-logs; T=/work/zx11-back; cd $T/src
run() { tag=$1; shift; env "$@" ./run.sh vector $L/v-$tag.proof > /dev/null 2>&1; sha256sum $L/v-$tag.proof | cut -c1-16; env "$@" ZC_UTIL=1 ZC_STAGE_CPU=1 Q_WARM=2 ./run.sh time 3 > $L/t2-$tag.log 2>&1; echo "$tag: $(grep -E 'MEDIAN TOTAL|MEDIAN opening|L0 witness fold \(v\)|L0 Gram' $L/t2-$tag.log | sed -E 's/ +/ /g' | tr '\n' '|') $(tail -1 $L/t2-$tag.log)"; }
run std A=1
run reuse ZC_L0_MAP_REUSE=1
run reusetab ZC_L0_MAP_REUSE=1 ZC_L0_MAP_TABLE=1
run fact ZC_L0_FACTORED=1
run std2 A=1
