#!/bin/sh
# Isolated compatibility check. Reads a local Flock checkout; never edits it.
set -eu
FLOCK_SOURCE=${1:?Usage: sh run_check.sh /path/to/flock-challenge-multi}
PIN=94eb4bef25079764297c564a76c7afe608c4634b
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
WORK=$(mktemp -d /private/tmp/flock-compact-replay.XXXXXX)
mkdir -p "$WORK/tree"
# Archive first so a failed git command cannot be hidden by a pipeline.
git -C "$FLOCK_SOURCE" archive "$PIN" > "$WORK/baseline.tar"
tar -xf "$WORK/baseline.tar" -C "$WORK/tree"
cp "$HERE/compact_replay.rs" "$WORK/tree/crates/flock-prover/examples/compact_replay.rs"
python3 "$HERE/export_vectors.py" "$WORK/vectors.bin"
CARGO_TARGET_DIR="$WORK/target" cargo build --manifest-path "$WORK/tree/Cargo.toml" \
    --release --offline -p flock-prover --example compact_replay > "$WORK/build.log" 2>&1
RAYON_NUM_THREADS=1 FLOCK_NO_GPU_COMMIT=1 FLOCK_NO_GPU_METALLIB=1 \
    FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_SEED_PIPE=1 \
    "$WORK/target/release/examples/compact_replay" "$WORK/vectors.bin" --proof > "$WORK/check.log" 2>&1
cat "$WORK/check.log"
printf 'Artifacts: %s\n' "$WORK"
