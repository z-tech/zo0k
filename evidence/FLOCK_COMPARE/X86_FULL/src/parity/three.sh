#!/usr/bin/env bash
set -eu
cd /work
mkdir zx10-three
cd zx10-three
cp -a --reflink=always ../zx10-pruned/src ../zx10-pruned/tree .
sed -i 's@/work/zx10-pruned@/work/zx10-three@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p=Path('src/qe2e_x86.rs')
s=p.read_text().replace('    OpenShape::revealed(t, pow, d)', '''    let mut shape = OpenShape::revealed(t, pow, d);
    if crate::zc::zk_off() == 3 {
        shape.levels.truncate(3);
        shape.pow_bits.truncate(3);
        shape.levels[2].mu = 5;
        shape.levels[2].b = 1536;
    }
    shape''')
s=s.replace('h.update(format!("ZK_OFF=', 'h.update(format!("three-stage-experiment ZK_OFF=')
start=s.index('    let plain_cases:')
end=s.index('    let mut cases:',start)
cases=s[start:end].replace('x.next_roots[2]', 'x.next_roots.last_mut().unwrap()').replace('root of O_3','last oracle root').replace('level-3 ', 'last-level ').replace('x.open[3]','x.open.last_mut().unwrap()').replace('x.folds[3]', 'x.folds.last_mut().unwrap()').replace('level 3 round 4','last level round 4').replace('x.nonces[3] = x.nonces[3].wrapping_add(1)', 'let n = x.nonces.last_mut().unwrap(); *n = n.wrapping_add(1)').replace('|x| let n =','|x| { let n =').replace('*n = n.wrapping_add(1)))','*n = n.wrapping_add(1) }))')
s=s[:start]+cases+s[end:]
p.write_text(s)
PY
src/run.sh build
export ZK_OFF=3 ZK_T=371,158,98,0 ZK_POW=19,19,19,0
for check in test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT $check: PASS" "logs/$check.log"
done
sed 's/for arm in domain flock incumbent/for arm in domain flock/; s/then build=zx10-domain/then build=zx10-three/; s/375,160,115,99/371,158,98,0/; s/18,18,18,18/19,19,19,0/' /work/parity-compare.sh > compare.sh
bash compare.sh parity-three-match
