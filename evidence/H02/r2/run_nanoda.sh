#!/bin/zsh
# H02 (r2): export the headline theorems with ALL their transitive dependencies (lean4export 3.1.0,
# bundled as `leanexport` in the v4.35.0 toolchain) and re-type-check the export with the
# independent Rust kernel `nanoda_bin` 0.4.19, permitting ONLY propext / Classical.choice /
# Quot.sound (any other axiom in the export is a hard error).
# Usage: zsh run_nanoda.sh <isolated-clean-workspace>/bizook <out-dir>
set -u
WS=$1; OUT=$2
cd $WS
start=$(date +%s)
lake env leanexport Bizook -- Bizook.Capstone.H00.target Bizook.Capstone.H00.rs \
  Bizook.Capstone.H00.capstone_profile Bizook.Capstone.H04.target Bizook.Capstone.H04.profile \
  Bizook.Capstone.H04.corollary_bizookModel128 Bizook.Capstone.H04.corollary_profile \
  > $WS/../headline.export 2> $OUT/nanoda_export.err
echo "export rc=$? secs=$(( $(date +%s) - start )) bytes=$(wc -c < $WS/../headline.export)" > $OUT/nanoda.out
start=$(date +%s)
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/nanoda_bin $OUT/nanoda_config.json >> $OUT/nanoda.out 2>&1
echo "nanoda rc=$? secs=$(( $(date +%s) - start ))" >> $OUT/nanoda.out
