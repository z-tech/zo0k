#!/bin/bash
set -eu
cd /work/zx9-nozk/src
L=/work/round7-paired
mkdir "$L"
export ZK_IN_SEED=20261206 Q_WARM=2
for m in 2 1 0 3; do
    export ZK_OFF=$m
    if [ "$m" = 3 ]; then
        export ZK_T=350,172,127,121 ZK_POW=12,12,12,12
        for check in test false sparse-test; do
            ./run.sh "$check" > "$L/$check.log" 2>&1
            grep -q "RESULT $check: PASS" "$L/$check.log"
        done
    fi
    ./run.sh time 3 > "$L/mode$m.log" 2>&1
    grep -E 'MEDIAN TOTAL|MEDIAN opening|proof bytes: min|all proofs verified' "$L/mode$m.log"
done
