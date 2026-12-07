#!/usr/bin/env bash
# Run inside the bench container under ~/bench-run.
set -eu
cd /work
mkdir zx10-rs
cd zx10-rs
cp -a --reflink=always ../zx9-nzmatched/src ../zx9-lead/tree .
sed -i 's@/work/zx9-nzmatched@/work/zx10-rs@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p=Path('src/qe2e_x86.rs')
s=p.read_text().replace('const AG: bool = true;', 'const AG: bool = false;')
s=s.replace('let (o_abc, o_lc, o_vab, o_d) = (158', 'let skip = e.cx.p.nmsg;\n    let (o_abc, o_lc, o_vab, o_d) = (skip').replace(', 158 + 78', ', skip + 78').replace('x.front_cells[158 +', 'x.front_cells[skip +')
p.write_text(s)
PY
mkdir logs
export ZK_OFF=2 Q_WARM=2 ZK_IN_SEED=20261207
src/run.sh build
for action in test false sparse-test; do
    src/run.sh "$action" > "logs/$action.log" 2>&1
    grep -q "RESULT $action: PASS" "logs/$action.log"
done
for build in zx9-nzmatched zx10-rs; do
    FLOCK_ZC_TIMING=1 "/work/$build/src/run.sh" time 3 > "logs/$build.log" 2>&1
    grep -q 'all proofs verified, all self-checks true: true' "logs/$build.log"
done
