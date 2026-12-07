#!/usr/bin/env bash
# Inside the Ubuntu container. Sources at /work/zx3/src, tree copy at /work/zx3/tree.
set -euo pipefail
ROOT=/work/zx3; TREE=$ROOT/tree; NAME=${ZX_NAME:-qe2e_p3}; BIN=$TREE/target/challenge/examples/$NAME
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-16} Q_FRONT_THREADS=${Q_FRONT_THREADS:-16}
export ZC_CANONICAL=${ZC_CANONICAL:-1} ZC_COMPACT_AB=${ZC_COMPACT_AB:-1} ZC_LOWER_VEC=${ZC_LOWER_VEC:-1} ZC_SPARSE_PAR=${ZC_SPARSE_PAR:-1} ZC_DFS_BYTES=${ZC_DFS_BYTES:-131072} ZC_PASS8=${ZC_PASS8:-0}
action=${1:-test}
case "$action" in
  build)
    cp "$ROOT/src/qe2e_x86.rs" "$TREE/crates/flock-prover/examples/$NAME.rs"
    cd "$TREE"
    RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example "$NAME" 2>&1 | grep -E "^(error|warning: unused)|^error|-->|Finished|Compiling flock|could not" | head -80
    ;;
  test|false|sparse-test) "$BIN" "$action" ;;
  vector) "$BIN" canonical-vector "${2:-$ROOT/vec.proof}" ;;
  time) Q_WARM=${Q_WARM:-3} "$BIN" time "${2:-7}" ;;
  *) echo 'usage: run.sh build|test|false|sparse-test|vector [file]|time [N]' >&2; exit 2 ;;
esac
