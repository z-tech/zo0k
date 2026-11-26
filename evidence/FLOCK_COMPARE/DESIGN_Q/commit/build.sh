#!/bin/sh
# Builds the commitment programs in the scratch Flock tree. Sources of truth are in this directory (DESIGN_Q/commit/).
# Usage: ./build.sh [example ...]      default: every qc_*.rs example present here (qc_commit_l0.rs and qc_rand.rs are modules, not examples)
set -e
D=$(cd "$(dirname "$0")" && pwd)
SC=${SC:-/private/tmp/claude-502/-Users-zitek-Documents-GitHub-bizook/a05e1007-173e-47e2-ac33-eac9a9001843/scratchpad}
EX=$SC/fa/crates/flock-prover/examples
if [ $# -eq 0 ]; then
  set --
  for f in "$D"/qc_*.rs; do
    b=$(basename "$f" .rs)
    case "$b" in qc_commit_l0|qc_rand) continue ;; esac
    set -- "$@" "$b"
  done
fi
ARGS=""
for b in "$@"; do
  cp "$D/$b.rs" "$EX/$b.rs"
  ARGS="$ARGS --example $b"
done
cd "$SC/fa" && CARGO_TARGET_DIR="$SC/fa-target" cargo build --release --offline -p flock-prover $ARGS
