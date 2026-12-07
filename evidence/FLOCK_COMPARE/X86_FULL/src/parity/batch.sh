#!/usr/bin/env bash
set -eu
cd /work
mkdir zx10-batch
cd zx10-batch
cp -a --reflink=always ../zx10-pruned/src ../zx10-pruned/tree .
sed -i 's@/work/zx10-pruned@/work/zx10-batch@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p=Path('src/zc.rs')
s=p.read_text().replace('0, false, F_KEYED, 1, 0, ob.as_mut_ptr()', '0, false, F_KEYED, 1, fe, ob.as_mut_ptr()')
needle='let mut i = 0;\n        while i < n {\n            let k = (n - i).min(16);'
assert s.count(needle)==1
s=s.replace(needle, '''let mut i = 0;
        if unsalted && !SALT_IV && row == 512 && n >= 16 {
            i = n - n % 16;
            // Complete groups consume exactly 512 bytes per input and produce
            // 32 bytes per output. The ordinary leaf path handles the remainder.
            unsafe { flock_blake3_contiguous_512(data.as_ptr(), i, 8, node_key_words().as_ptr(), 0, false, F_KEYED, 1, fe, out.as_mut_ptr().cast()); }
            for hash in &mut out[..i] { trunc(hash); }
        }
        while i < n {
            let k = (n - i).min(16);''')
p.write_text(s)
PY
src/run.sh build
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
for check in test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT $check: PASS" "logs/$check.log"
done
src/run.sh vector batch.proof > logs/vector.log 2>&1
cmp batch.proof /work/zx10-pruned/pruned.proof
sed 's/build=zx9-nzmatched/build=zx10-pruned/; s/mode=2/mode=3/; s/then build=zx10-domain/then build=zx10-batch/' /work/parity-compare.sh > compare.sh
bash compare.sh parity-batch-match
