#!/usr/bin/env bash
# T13 Job 1: timed-mode input seed fix. Inside the container, under ~/bench-run. Copy: /work/zx8-cf (from /work/zx7-small).
set -u
R=/work/zx8-cf; L=$R/logs/c_fusion2/job1; mkdir -p $L
cd $R
src/run.sh build 2>&1 | tail -1; grep -A12 '^error' logs/build.log | head -40
cp logs/build.log $L/build.log
sha256sum tree/target/challenge/examples/qe2e_p4 /work/zx7-small/tree/target/challenge/examples/qe2e_p4 src/qe2e_x86.rs > $L/sha256.txt
src/run.sh vector $R/vec-job1.proof > $L/vector.log 2>&1; tail -1 $L/vector.log
cmp vec-job1.proof /work/zx7-small/vec.proof && echo "VECTOR IDENTICAL to /work/zx7-small/vec.proof" | tee -a $L/vector.log
sha256sum vec-job1.proof /work/zx7-small/vec.proof | tee -a $L/sha256.txt
for m in sparse-test test false; do src/run.sh $m > $L/$m.log 2>&1; echo "$m rc=$? $(tail -1 $L/$m.log)"; done
Q_WARM=5 src/run.sh time 5 > $L/time5.log 2>&1; echo "time5 rc=$?"; grep -E "MEDIAN TOTAL|all proofs verified|RUNS|proof bytes" $L/time5.log
