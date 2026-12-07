#!/bin/bash
# Same-session control stage times for the KS5/carry track. Run under ~/bench-run.
L=/work/zx6-ks/logs/ks
docker exec bench bash -lc "FLOCK_ZC_TIMING=1 /work/zx6-ks/src/run.sh time 7" > ~/zx6-ks/logs/ks/control-zctiming.log 2>&1
docker exec bench bash -lc "ZC_P1_MODE=9 ZC_GEN_DIAG=2 /work/zx6-ks/src/run.sh time 7" > ~/zx6-ks/logs/ks/control-w2.log 2>&1
docker exec bench bash -lc "ZC_P1_MODE=9 ZC_GEN_DIAG=3 /work/zx6-ks/src/run.sh time 7" > ~/zx6-ks/logs/ks/control-w3.log 2>&1
