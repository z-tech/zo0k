#!/bin/zsh
# H02 (r2): replay every project module's declarations through the Lean kernel with the toolchain's
# `leanchecker` (lean4checker), importing dependencies from the freshly built oleans.
# Usage: zsh run_leanchecker.sh <isolated-clean-workspace>/bizook <out-dir>
# Writes <out-dir>/leanchecker_summary.txt (one line per module: rc, seconds) and
# <out-dir>/leanchecker_nonempty_logs.txt (every non-empty checker output, concatenated).
set -u
WS=$1
OUT=$2
LOGS=$WS/../leanchecker_logs
mkdir -p $LOGS
cd $WS
MODS=$( (find Bizook Review Zook Upstreaming -name '*.lean' -type f; ls Bizook.lean Review.lean Zook.lean Upstreaming.lean) \
  | LC_ALL=C sort | sed -e 's#\.lean$##' -e 's#/#.#g')
echo "# leanchecker replay, workspace $WS, $(date)" > $OUT/leanchecker_summary.txt
echo "$MODS" | xargs -P 4 -I{} zsh -c 'start=$(date +%s); lake env leanchecker {} > '"$LOGS"'/{}.log 2>&1; rc=$?; end=$(date +%s); echo "{} rc=$rc secs=$((end-start))"' >> $OUT/leanchecker_summary.txt 2>&1
echo "# DONE $(date); modules: $(echo "$MODS" | wc -l | tr -d ' '); nonzero rc: $(grep -c 'rc=[1-9]' $OUT/leanchecker_summary.txt)" >> $OUT/leanchecker_summary.txt
: > $OUT/leanchecker_nonempty_logs.txt
for f in $LOGS/*.log; do if [ -s $f ]; then echo "== $(basename $f)" >> $OUT/leanchecker_nonempty_logs.txt; cat $f >> $OUT/leanchecker_nonempty_logs.txt; fi; done
