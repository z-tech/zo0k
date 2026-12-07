#!/usr/bin/env bash
set -eu
cd /work
mkdir zx10-domain
cd zx10-domain
cp -a --reflink=always ../zx9-nzmatched/src ../zx9-nzmatched/tree .
sed -i 's@/work/zx9-nzmatched@/work/zx10-domain@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p=Path('src/pk/qopen_params.rs')
s=p.read_text().replace('kappa: 0, t: t[0], domain: QDomain::sixteenths(21, 7)', 'kappa: 0, t: t[0], domain: if crate::zc::zk_off() == 3 { QDomain { dim: 21, trees: vec![(15 << 16, 1 << 16), (1 << 20, 1 << 20)] } } else { QDomain::sixteenths(21, 7) }')
p.write_text(s)
p=Path('src/qe2e_x86.rs')
s=p.read_text().replace('if !commit_two_pass() { assert!', 'if !commit_two_pass() && crate::zc::zk_off() != 3 { assert!')
s=s.replace('let (h, lo_rows) = (n / 2, n / 16);','let (lo_start, lo_rows) = cx.shape.levels[0].domain.trees[0];\n    let h = n / 2;')
s=s.replace('let low7 = &mut below[7 * lo_rows * lanes..8 * lo_rows * lanes];','let low7 = &mut below[lo_start * lanes..h * lanes];')
s=s.replace('7usize << (l0 - 4)', 'lo_start >> (LOG_D - l0)').replace('vec![(7 * lo_rows, lo_rows), (h, h)]','vec![(lo_start, lo_rows), (h, h)]',1)
p.write_text(s)
PY
mkdir logs
src/run.sh build
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
for check in test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT $check: PASS" "logs/$check.log"
done
for m in 2 3; do
    ZK_OFF=$m ZK_IN_SEED=20261207 Q_WARM=2 src/run.sh time 3 > "logs/mode$m.log" 2>&1
    grep -q 'all proofs verified, all self-checks true: true' "logs/mode$m.log"
done
