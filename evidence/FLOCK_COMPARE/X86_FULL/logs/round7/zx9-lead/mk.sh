#!/bin/bash
# worker B: make ~/zx9-lead from ~/zx8-match (reflink copy), rewrite absolute paths
set -e
docker exec bench bash -lc "test ! -e /work/zx9-lead && cp -a --reflink=always /work/zx8-match /work/zx9-lead && grep -rl /work/zx8-match /work/zx9-lead/src | xargs sed -i s#/work/zx8-match#/work/zx9-lead#g; grep -rl zx8-match /work/zx9-lead/src | head; echo copied"
df -h / | tail -1
