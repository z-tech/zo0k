#!/usr/bin/env bash
# Inside the Ubuntu container. Sources at /work/zx7-cs/src, tree copy at /work/zx7-cs/tree.
set -euo pipefail
ROOT=/work/zx7-cs; TREE=$ROOT/tree; NAME=${ZX_NAME:-qe2e_p4}; BIN=$TREE/target/challenge/examples/$NAME
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-16} Q_FRONT_THREADS=${Q_FRONT_THREADS:-16}
export ZC_CANONICAL=${ZC_CANONICAL:-1} ZC_COMPACT_AB=${ZC_COMPACT_AB:-1} ZC_LOWER_VEC=${ZC_LOWER_VEC:-1} ZC_SPARSE_PAR=${ZC_SPARSE_PAR:-1} ZC_DFS_BYTES=${ZC_DFS_BYTES:-131072} ZC_PASS8=${ZC_PASS8:-0}
export ZC_CLOSED_INPUT=${ZC_CLOSED_INPUT:-1} ZC_AB_PARTIAL=${ZC_AB_PARTIAL:-1} ZC_AB_DIRECT=${ZC_AB_DIRECT:-0}
export ZC_L0_MAP_TABLE=${ZC_L0_MAP_TABLE:-0} ZC_L0_MAP_REUSE=${ZC_L0_MAP_REUSE:-0} ZC_L0_FACTORED=${ZC_L0_FACTORED:-0}
action=${1:-test}
case "$action" in
  build)
    cp "$ROOT/src/qe2e_x86.rs" "$TREE/crates/flock-prover/examples/$NAME.rs"
    cd "$TREE"
    mkdir -p "$ROOT/logs"
    if RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example "$NAME" > "$ROOT/logs/build.log" 2>&1; then
      tail -8 "$ROOT/logs/build.log"
    else
      tail -80 "$ROOT/logs/build.log"
      exit 1
    fi
    ;;
  test|false|sparse-test|map-test|source-test|partial-test) "$BIN" "$action" ;;
  vector) "$BIN" canonical-vector "${2:-$ROOT/vec.proof}" ;;
  cs-screen) "$BIN" cs-screen "${2:-9}" ;;
  cs-stage) "$BIN" cs-stage "${2:-9}" ;;
  cs-line) "$BIN" cs-line "${2:-9}" ;;
  time) Q_WARM=${Q_WARM:-3} "$BIN" time "${2:-7}" ;;
  *) echo 'usage: run.sh build|test|false|sparse-test|vector [file]|time [N]' >&2; exit 2 ;;
esac
