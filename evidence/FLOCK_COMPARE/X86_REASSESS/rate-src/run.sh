#!/bin/bash
# usage (inside container): run.sh build|test|time N|all N   -- logs in /work/zx-reassess/rate-logs
set -u
mkdir -p /work/zx-reassess/rate-logs
BIN=/work/zx-reassess/rate-tree/target/challenge/examples/qe2e_x86
export FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 Q_FRONT_THREADS=16
build() {
  cp /work/zx-reassess/rate-src/qe2e_x86.rs /work/zx-reassess/rate-tree/crates/flock-prover/examples/qe2e_x86.rs
  local t0=$(date +%s)
  (cd /work/zx-reassess/rate-tree && RUSTFLAGS="-C target-cpu=native" CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example qe2e_x86 > /work/zx-reassess/rate-logs/build.log 2>&1)
  local rc=$?
  echo "BUILD rc=$rc in $(( $(date +%s) - t0 )) s"
  grep -E "^error" -A12 /work/zx-reassess/rate-logs/build.log | head -${ERRLINES:-80}
  return $rc
}
tst() { cd /work && RUST_BACKTRACE=1 timeout 900 $BIN test > /work/zx-reassess/rate-logs/test.log 2>&1; echo "TEST exit=$?"; grep -E "honest proof|VERIFIER \(factored|^ALL|RESULT|panicked|second proof" /work/zx-reassess/rate-logs/test.log | cut -c1-260; grep -A12 "panicked" /work/zx-reassess/rate-logs/test.log | grep -v "^ *[0-9]*: *0x\|^ *at /rustc" | head -30; }
fls() { cd /work && timeout 900 $BIN false > /work/zx-reassess/rate-logs/false.log 2>&1; echo "FALSE exit=$?"; grep -E "RESULT|rejected|ACCEPTED|accepted" /work/zx-reassess/rate-logs/false.log | cut -c1-200 | tail -8; }
tim() { cd /work && Q_WARM=${Q_WARM:-2} timeout 900 $BIN time ${1:-7} > /work/zx-reassess/rate-logs/time.log 2>&1; echo "TIME exit=$?"; grep -E "^run 1:" /work/zx-reassess/rate-logs/time.log | cut -c1-420; awk '/opening detail of the last run/{f=1;next} /^RUNS/{f=0} f' /work/zx-reassess/rate-logs/time.log | awk '{v=$NF} v+0>=0.003'; grep -A24 "^RUNS" /work/zx-reassess/rate-logs/time.log | grep -v "claims +\|serialis\|randomness"; }
case "${1:-all}" in
  build) build ;;
  test) tst ;;
  false) fls ;;
  time) tim "${2:-7}" ;;
  bt) build && tim "${2:-7}" ;;
  all) build && tst && tim "${2:-7}" ;;
esac
