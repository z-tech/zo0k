#!/usr/bin/env bash
# Inside the existing Ubuntu container, with sources at /work/zx-reassess.
set -euo pipefail
ROOT=/work/zx-reassess
TREE=$ROOT/tree
BIN=$TREE/target/challenge/examples/qe2e_rate_compact
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16
export ZC_CANONICAL=1 ZC_COMPACT_AB=1 ZC_LOWER_VEC=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 ZC_PASS8=0
action=${1:-test}
case "$action" in
  build)
    cp "$ROOT/compact-rate-src/qe2e_x86.rs" "$TREE/crates/flock-prover/examples/qe2e_rate_compact.rs"
    cd "$TREE"
    RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example qe2e_rate_compact
    ;;
  test|false|sparse-test) "$BIN" "$action" ;;
  vector)
    ZC_CANONICAL_GENERIC=1 "$BIN" canonical-vector "$ROOT/check-generic.proof"
    "$BIN" canonical-vector "$ROOT/check-compact.proof"
    cmp "$ROOT/check-generic.proof" "$ROOT/check-compact.proof"
    ;;
  time) Q_WARM=${Q_WARM:-5} "$BIN" time "${2:-21}" ;;
  paired) CANDIDATE_BIN="$BIN" bash "$ROOT/run-paired.sh" ;;
  *) echo 'usage: reproduce.sh build|test|false|sparse-test|vector|time [N]|paired' >&2; exit 2 ;;
esac
