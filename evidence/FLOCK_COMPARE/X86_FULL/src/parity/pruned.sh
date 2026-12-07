#!/usr/bin/env bash
set -eu
cd /work
mkdir zx10-pruned
cd zx10-pruned
cp -a --reflink=always ../zx10-domain/src ../zx10-domain/tree .
sed -i 's@/work/zx10-domain@/work/zx10-pruned@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p = Path('src/zc.rs')
s = p.read_text()
old = '            dfs4(ntt, l, lanes, 4, 3 + self.sb, 7);'
assert s.count(old) == 1
s = s.replace(old, '''            let compact = crate::zc::zk_off() == 3;
            if compact {
                // Only the right child of block 7 belongs to the 17/32 domain.
                let half = l.len() / 2;
                let (left, right) = l.split_at_mut(half);
                let scale = ntt.twiddle(4, 7) + F128::ONE;
                N::zook_add_scaled(left, right, scale);
                dfs4(ntt, left, lanes, 5, 3 + self.sb, 15);
            } else {
                dfs4(ntt, l, lanes, 4, 3 + self.sb, 7);
            }''')
old = 'for i in 0..h {\n                    let row = (7usize << 17) + i * step + 4 * g;'
assert s.count(old) == 1
s = s.replace(old, '''let first_row = if compact { 15usize << 16 } else { 7usize << 17 };
                let count = if compact { h / 2 } else { h };
                for i in 0..count {
                    let row = first_row + i * step + 4 * g;''')
p.write_text(s)
PY
src/run.sh build
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
for check in test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT $check: PASS" "logs/$check.log"
done
src/run.sh vector pruned.proof > logs/vector.log 2>&1
/work/zx10-domain/src/run.sh vector domain.proof > logs/domain-vector.log 2>&1
cmp pruned.proof domain.proof
sed 's/for arm in domain flock incumbent/for arm in domain flock incumbent/; s/build=zx9-nzmatched/build=zx10-domain/; s/mode=2/mode=3/; s/then build=zx10-domain/then build=zx10-pruned/' /work/parity-compare.sh > compare.sh
bash compare.sh parity-pruned-match
