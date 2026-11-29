#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
B=${1:?pass the release/examples directory}
RUNS=${2:-5}
. "$HERE/../DESIGN_Q/raw/env1t.sh"
# Separate processes prevent one implementation from inheriting another's pools.
# Same ranked workload: 262144 independent BLAKE3 compressions.
"$B/local_bench" stock 18 "$RUNS" > "$HERE/raw/stock.txt" 2>&1
"$B/local_bench" compact 18 "$RUNS" > "$HERE/raw/compact.txt" 2>&1
FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 "$B/qe2e_main" time "$RUNS" > "$HERE/raw/zook.txt" 2>&1
"$B/local_bench" stock 18 "$RUNS" > "$HERE/raw/stock_after.txt" 2>&1
