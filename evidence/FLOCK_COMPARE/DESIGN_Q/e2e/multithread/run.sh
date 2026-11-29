#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
BIN=${1:?benchmark executable}
. "$HERE/../../raw/env1t.sh"
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 Q_WARM=2
for setting in 1a:1 6:6 3:3 1b:1; do
 tag=${setting%:*}; threads=${setting#*:}
 RAYON_NUM_THREADS=$threads Q_FRONT_THREADS=$threads "$BIN" time 5 > "$HERE/raw/$tag.txt" 2>&1
done
