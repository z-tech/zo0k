#!/bin/bash
# inside the container
cd /work/zx8-match && mkdir -p dbg && rm -f dbg/ready dbg/proof dbg/proof.tmp
B=tree/target/challenge/examples/qe2e_p4
for mode in slice closed; do
  rm -f dbg/ready dbg/proof
  ( while [ ! -f dbg/ready ]; do sleep 0.005; done; echo 123456789 ) | env -i RAYON_NUM_THREADS=16 TMPDIR=/work/zx8-match/dbg ZOOK_WORKER_DEBUG=1 ZOOK_WORKER_INPUT=$mode $B 18 dbg/ready dbg/proof > /dev/null 2> dbg/err-$mode.log
  echo "mode $mode: exit $? $(grep "\[worker\]" dbg/err-$mode.log | tr '\n' ' ')"
  $B verify-file dbg/proof | tail -2
done
