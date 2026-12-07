#!/bin/bash
# Round 8 worker B, host side under ~/bench-run. Does the leader's round 2-5 gain live only in its octa-major readers?
# Arms (one lock hold): leader as shipped; leader with its own switches that rebuild canonical rows for round two and
# for the rounds 3-5 pass (FLOCK_OCTA_R2_CANON, FLOCK_OCTA_R345_CANON; the rebuild happens before round one and is
# outside the round marks); control.
L=~/wBlead-host
run() { tag=$1; t=$2; shift 2
  docker exec -e RAYON_NUM_THREADS=16 -e FLOCK_ZC_TIMING=1 "$@" bench bash -lc "python3 /work/wBlead-host/wtime3.py /work/$t/target/challenge-candidate/challenge/flock-benchmark-worker $tag" >> $L/diag3.txt 2>&1; }
: > $L/diag3.txt
run lead-octa fcm-lead
run lead-canon fcm-lead -e FLOCK_OCTA_R2_CANON=1 -e FLOCK_OCTA_R345_CANON=1
run ctl fcm
run lead-octa2 fcm-lead
