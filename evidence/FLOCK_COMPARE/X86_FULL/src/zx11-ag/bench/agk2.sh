#!/usr/bin/env bash
# Round 8 AG kernel screen, inside the bench container. Usage: agk2.sh build | run <args...> | asm
set -euo pipefail
R=/work/zx11-ag; T=$R/tree; BIN=$T/target/challenge/examples/agk2_bench
case "${1:-build}" in
  build)
    mkdir -p $R/logs/agk
    cp $R/bench/agk2_bench.rs $T/crates/flock-prover/examples/agk2_bench.rs
    cd $T
    if RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example agk2_bench > $R/logs/agk/build.log 2>&1
    then tail -2 $R/logs/agk/build.log; else grep -A12 '^error' $R/logs/agk/build.log | head -80; exit 1; fi ;;
  run) shift; "$BIN" "$@" ;;
  asm) objdump -d --no-show-raw-insn -M att "$BIN" > $R/logs/agk/agk2_bench.objdump; wc -l $R/logs/agk/agk2_bench.objdump ;;
esac
