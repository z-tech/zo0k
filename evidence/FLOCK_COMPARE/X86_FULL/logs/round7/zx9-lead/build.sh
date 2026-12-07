#!/bin/bash
# worker B: build zx9-lead
date -u +%FT%TZ
docker exec bench bash -lc "cd /work/zx9-lead/src && time ./run.sh build"; echo "build rc=$?"
grep -n "^error" ~/zx9-lead/logs/build.log | head -50
date -u +%FT%TZ
