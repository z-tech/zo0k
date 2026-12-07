#!/usr/bin/env bash
# Round 5 T1 carry-save Gate C completion: same-session pipeline stage screens (inside the container, under ~/bench-run).
# zx6-comb = incumbent (valid proofs); zx7-cs with CS_* knobs = TIMING-ONLY screens (invalid proofs, labelled).
set -u
L=/work/zx7-cs/logs/cs/session; mkdir -p $L
run() { local tag=$1 dir=$2; shift 2; echo "== $tag $(date -u +%T)"; (cd /work/$dir && env "$@" FLOCK_ZC_TIMING=1 Q_WARM=5 src/run.sh time 11 > $L/$tag.log 2>&1); echo "rc=$? $(grep -c '^run ' $L/$tag.log) runs"; }
run 1-comb zx6-comb X=1
run 2-cs2 zx7-cs CS_LIVE=2 CS_WFOLD=1
run 3-cs1r zx7-cs CS_LIVE=1 CS_RAND=1
run 4-csdef zx7-cs X=1
run 5-cs1r zx7-cs CS_LIVE=1 CS_RAND=1
run 6-cs2 zx7-cs CS_LIVE=2 CS_WFOLD=1
run 7-comb zx6-comb X=1
