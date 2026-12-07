#!/usr/bin/env bash
# Track 1 AG kernel screen, inside the bench container. Usage: agk.sh build | run <args...> | asm
set -euo pipefail
R=/work/zx6-agk; T=$R/tree; BIN=$T/target/challenge/examples/agk_bench
case "${1:-build}" in
  build)
    mkdir -p $R/logs/agk
    cp $R/src/agk_bench.rs $T/crates/flock-prover/examples/agk_bench.rs
    cd $T
    if RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example agk_bench > $R/logs/agk/build.log 2>&1
    then tail -3 $R/logs/agk/build.log; else grep -A12 '^error' $R/logs/agk/build.log | head -80; exit 1; fi ;;
  run) shift; "$BIN" "$@" ;;
  asm) objdump -d --no-show-raw-insn -M att "$BIN" > $R/logs/agk/agk_bench.objdump; wc -l $R/logs/agk/agk_bench.objdump ;;
esac
