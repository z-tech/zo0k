#!/bin/sh
# Builds the end-to-end program in the scratch Flock tree. Sources of truth are in this directory.
set -e
D=$(cd "$(dirname "$0")/.." && pwd)
SC=${SC:-/private/tmp/claude-502/-Users-zitek-Documents-GitHub-bizook/a05e1007-173e-47e2-ac33-eac9a9001843/scratchpad}
"$D/e2e/mk_fe.sh"
cp "$D/e2e/qe2e_main.rs" "$SC/fa/crates/flock-prover/examples/qe2e_main.rs"
cd "$SC/fa" && CARGO_TARGET_DIR="$SC/fa-target" cargo build --release --offline -p flock-prover --example qe2e_main
