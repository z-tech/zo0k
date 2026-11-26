#!/bin/sh
# Reproduce every check of CIRCUIT_Q.md. Needs the scratch copy of the Apple-silicon Flock tree (with apple_tree_scratch.patch).
#   SC=<scratchpad> sh run_checks.sh
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
: "${SC:?set SC to the scratchpad that holds fa/ and env1t.sh}"
W=$SC/q4; mkdir -p "$W"
cp "$HERE/q4_triple.rs" "$SC/fa/crates/flock-prover/examples/q4_triple.rs"
(cd "$SC/fa" && CARGO_TARGET_DIR=$SC/fa-target cargo build --release --offline -p flock-prover --example q4_triple)
B=$SC/fa-target/release/examples/q4_triple
python3 -B "$HERE/circuit_q.py" --trials 40 --matrices "$W/q4_matrices.bin" --vectors "$W/q4_vectors.bin" 16
. "$SC/env1t.sh"
$B selfcheck 64
$B vectors "$W/q4_vectors.bin"
$B matrices "$W/q4_matrices.bin"
$B bench 11 16
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1
for w in q0 q1 q2 flock; do $B zc $w 3; done
$B zc q0 0 bad
for w in q0 q1 q2; do FLOCK_ZC_BSTATIC_LEGACY=1 FLOCK_NO_ZC_AB_IDENTITY_PREFIX_OMIT=1 FLOCK_NO_ZC_AB_OUTPUT_WINDOW_OMIT=1 FLOCK_NO_ZC_LINCHECK_C_REUSE=1 FLOCK_NO_ZC_AB_MIXED_ROW_DIRECT=1 FLOCK_NO_FAST_SHIFT_REDUCE=1 FLOCK_NO_ZC_AB_BSTATIC_Z=1 FLOCK_NO_TRANSFORM_TRIM=1 FLOCK_NO_R2_DEADPAIR_SKIP=1 $B zc $w 0; done
