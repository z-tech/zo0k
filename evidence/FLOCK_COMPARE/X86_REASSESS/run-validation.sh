#!/usr/bin/env bash
set -euo pipefail
cd /work/zx-reassess/tree
export RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16
LOG=/work/zx-reassess/logs
cargo +1.97.0 build --offline --profile challenge -p flock-prover --example qe2e_canonical > "$LOG/build-canonical.log" 2>&1
echo CANONICAL_BUILD_PASS
BIN=/work/zx-reassess/tree/target/challenge/examples/qe2e_canonical
ZC_CANONICAL=1 ZC_CANONICAL_GENERIC=1 timeout 180 "$BIN" canonical-vector /work/zx-reassess/generic.proof > "$LOG/canonical-generic-vector.log" 2>&1
echo CANONICAL_GENERIC_PASS
ZC_CANONICAL=1 timeout 180 "$BIN" canonical-vector /work/zx-reassess/branded.proof > "$LOG/canonical-branded-vector.log" 2>&1
cmp /work/zx-reassess/generic.proof /work/zx-reassess/branded.proof
echo CANONICAL_BYTE_EQUAL_PASS
ZC_CANONICAL=1 timeout 300 "$BIN" test > "$LOG/canonical-test.log" 2>&1
echo CANONICAL_FULL_TEST_PASS
ZC_CANONICAL=1 timeout 300 "$BIN" false > "$LOG/canonical-false.log" 2>&1
echo CANONICAL_FALSE_PASS
BIN=/work/zx-reassess/tree/target/challenge/examples/qe2e_reassess
ZC_PASS8=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 timeout 300 "$BIN" test > "$LOG/kernel-full-test.log" 2>&1
echo KERNEL_FULL_TEST_PASS
ZC_PASS8=1 ZC_SPARSE_PAR=1 ZC_DFS_BYTES=131072 timeout 300 "$BIN" false > "$LOG/kernel-false.log" 2>&1
echo KERNEL_FALSE_PASS
bash /work/zx-reassess/run-kernel-sweep.sh
ZC_CANONICAL=1 Q_WARM=3 timeout 180 /work/zx-reassess/tree/target/challenge/examples/qe2e_canonical time 10 > "$LOG/canonical-time.log" 2>&1
grep -E 'MEDIAN TOTAL|MEDIAN witness|MEDIAN .*zero-check|all proofs verified|RESULT' "$LOG/canonical-time.log"
