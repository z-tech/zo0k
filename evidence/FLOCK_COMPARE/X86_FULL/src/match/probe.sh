#!/bin/bash
# inside the container: where do the matched-harness milliseconds go?
cd /work/zx8-match; B=tree/target/challenge/examples/qe2e_p4; D=/work/zx8-match/dbg; mkdir -p $D
one() { # $1 = label, rest = command prefix
  local label=$1; shift
  for i in 1 2 3 4 5; do
    rm -f $D/ready $D/proof
    ( while [ ! -f $D/ready ]; do sleep 0.002; done; sleep 0.3; echo $((987654321 + i)) ) | "$@" 18 $D/ready $D/proof > /dev/null 2> $D/err.log
    echo "$label $(grep "\[worker\] inputs" $D/err.log)"
  done
}
one "bare      " env -i RAYON_NUM_THREADS=16 TMPDIR=$D ZOOK_WORKER_DEBUG=1 $B
one "bwrap     " env -i RAYON_NUM_THREADS=16 TMPDIR=$D ZOOK_WORKER_DEBUG=1 /usr/bin/bwrap --ro-bind / / --dev /dev --proc /proc --bind $D $D --unshare-net --unshare-pid --die-with-parent $B
echo "== in-process sequence (Q_WARM=0): first proofs of a process"
Q_WARM=0 /work/zx8-match/src/run.sh time 8 2>&1 | grep "^run" | cut -c1-60
