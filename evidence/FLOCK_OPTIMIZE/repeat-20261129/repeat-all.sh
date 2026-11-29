#!/bin/sh
set -eu
ROOT=/private/tmp/flock-optimize
OUT=/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_OPTIMIZE/repeat-20261129
run() {
 NAME=$1; TREE=$2; WORKER=$3
 printf '%s START %s\n' "$(date -u +%FT%TZ)" "$NAME" >> "$OUT/progress.txt"
 /usr/bin/vm_stat > "$OUT/$NAME-vm-before.txt"
 sh "$ROOT/repeat-driver.sh" "$TREE" "$WORKER" "$ROOT/repeat-$NAME" 10 6 5 > "$OUT/$NAME.log" 2>&1
 cp "$ROOT/repeat-$NAME/score.json" "$OUT/$NAME-score.json"
 cp "$ROOT/repeat-$NAME/summary.md" "$OUT/$NAME-summary.md"
 /usr/bin/vm_stat > "$OUT/$NAME-vm-after.txt"
 printf '%s DONE %s\n' "$(date -u +%FT%TZ)" "$NAME" >> "$OUT/progress.txt"
}
run 1-stock "$ROOT/stock" "$ROOT/stock-target/challenge/flock-benchmark-worker"
run 2-zmem "$ROOT/zmem-candidate" "$ROOT/workers/zmem/flock-benchmark-worker"
run 3-bank4 "$ROOT/rows4-candidate" "$ROOT/workers/bank4/flock-benchmark-worker"
run 4-bank4 "$ROOT/rows4-candidate" "$ROOT/workers/bank4/flock-benchmark-worker"
run 5-zmem "$ROOT/zmem-candidate" "$ROOT/workers/zmem/flock-benchmark-worker"
run 6-stock "$ROOT/stock" "$ROOT/stock-target/challenge/flock-benchmark-worker"
