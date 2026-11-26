#!/bin/zsh
# H02 delta: export the DELTA headline theorems (H04All x4, V04All card/premises/rule) with ALL
# their transitive dependencies (lean4export, bundled as `leanexport` in the v4.35.0 toolchain) and
# re-type-check the export with the independent Rust kernel `nanoda_bin`, permitting ONLY
# propext / Classical.choice / Quot.sound (any other axiom is a hard error).
# Usage: zsh run_nanoda.sh <isolated-clean-workspace>/bizook <out-dir>
set -u
WS=$1; OUT=$2
cd $WS
start=$(date +%s)
lake env leanexport Bizook -- Bizook.Capstone.H04All.profileAll Bizook.Capstone.H04All.corollary_profileAll \
  Bizook.Capstone.H04All.capstone_profileAll128 Bizook.Capstone.H04All.corollary_profileAll_both \
  Bizook.Capstone.V04All.v04profileAll Bizook.Capstone.V04All.v04profileAll_both \
  Bizook.Capstone.V04All.h04_premisesAll Bizook.Capstone.V04All.admissibleN_allRule \
  Bizook.Capstone.V04All.rule_eq_allTable Bizook.Capstone.V04All.gridAll \
  Bizook.Capstone.V04All.ledger_bracketsAll Bizook.Capstone.V04All.cost_tableAll \
  Bizook.Capstone.V04All.genAt_t_spec \
  > $WS/../delta.export 2> $OUT/nanoda_export.err
echo "export rc=$? secs=$(( $(date +%s) - start )) bytes=$(wc -c < $WS/../delta.export)" > $OUT/nanoda.out
start=$(date +%s)
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/nanoda_bin $OUT/nanoda_config.json >> $OUT/nanoda.out 2>&1
echo "nanoda rc=$? secs=$(( $(date +%s) - start ))" >> $OUT/nanoda.out
