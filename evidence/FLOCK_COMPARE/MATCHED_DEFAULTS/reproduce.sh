#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
STOCK=${STOCK:-/private/tmp/flock-optimize/stock}
TREE=${TREE:-/private/tmp/flock-local-threeway}
TARGET=${TARGET:-/private/tmp/zook-matched-target}
STOCK_TARGET=${STOCK_TARGET:-/private/tmp/flock-optimize/stock-target}
OUT=${1:?new output directory for this run}
# TREE is an isolated copy of pristine Apple13f9 with backend-designq.patch.
# Existing original DesignQ sources under ../DESIGN_Q remain the protocol input.
python3 "$HERE/build_stock_verify.py" "$STOCK" /private/tmp/flock-matched-stock-postverify "$STOCK_TARGET"
python3 "$HERE/build_zook.py" /private/tmp/zook-matched-gpu-hot "$TREE" --gpu-zfold --hot-lifecycle
(cd "$TREE" && CARGO_TARGET_DIR="$TARGET" cargo +1.97.0 build --profile challenge --offline -p flock-prover --example qe2e_matched_gpu_hot)
python3 "$HERE/run.py" \
  --stock "$STOCK_TARGET/challenge/flock-benchmark-worker" \
  --stock-verify "$STOCK_TARGET/challenge/flock-stock-postverify" \
  --zook "$TARGET/challenge/examples/qe2e_matched_gpu_hot" \
  --out "$OUT" --warm-pairs 2 --pairs 8
