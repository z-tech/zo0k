#!/bin/bash
# worker B gate G2: fixed-input proof identity (zx8-match vs zx9-lead) and the three tests on zx9-lead
L=/work/wB/logs
date -u +%FT%TZ
docker exec bench bash -lc "cd /work/zx8-match/src && ./run.sh vector /work/wB/zx8-match.vec.proof > $L/zx8-match.vector.log 2>&1; echo zx8-match vector rc=\$?; tail -3 $L/zx8-match.vector.log"
docker exec bench bash -lc "cd /work/zx9-lead/src && ./run.sh vector /work/wB/zx9-lead.vec.proof > $L/zx9-lead.vector.log 2>&1; echo zx9-lead vector rc=\$?; tail -3 $L/zx9-lead.vector.log"
sha256sum ~/wB/zx8-match.vec.proof ~/wB/zx9-lead.vec.proof ~/zx8-match/vec.proof; ls -la ~/wB/*.proof
cmp ~/wB/zx8-match.vec.proof ~/wB/zx9-lead.vec.proof && echo "G2 VECTOR: IDENTICAL" || echo "G2 VECTOR: DIFFERENT"
for t in test false sparse-test; do
  docker exec bench bash -lc "cd /work/zx9-lead/src && ./run.sh $t > $L/zx9-lead.$t.log 2>&1; echo zx9-lead $t rc=\$?; tail -2 $L/zx9-lead.$t.log"
done
date -u +%FT%TZ
