#!/usr/bin/env bash
# Inside bench under ~/bench-run. Test a shallow XOR tree over the eight GFNI results.
set -eu
cd /work
mkdir zx9-ternary
cd zx9-ternary
cp -a --reflink=always ../zx9/src ../zx9/tree .
sed -i 's@/work/zx9@/work/zx9-ternary@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p = Path("src/ag_kernel.rs")
s = p.read_text()
a = s.index("        let mut x0 =", s.index("unsafe fn ext1("))
b = s.index("\n    } }", a)
s = s[:a] + """        let part = |i: usize| _mm512_gf2p8affine_epi64_epi8::<0>(z[i], *m.add(i));
        let low = _mm512_ternarylogic_epi64::<0x96>(part(0), part(1), part(2));
        let mid = _mm512_ternarylogic_epi64::<0x96>(part(3), part(4), part(5));
        let high = _mm512_xor_si512(part(6), part(7));
        _mm512_ternarylogic_epi64::<0x96>(low, mid, high)""" + s[b:]
p.write_text(s)
PY
mkdir logs
src/run.sh build
for check in vector test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT .*PASS" "logs/$check.log"
done
cmp vec.proof /work/zx7-small/vec.proof
for build in zx9 zx9-ternary; do
    Q_WARM=2 FLOCK_ZC_TIMING=1 "/work/$build/src/run.sh" time 3 > "logs/$build.log" 2>&1
    grep -q 'all proofs verified, all self-checks true: true' "logs/$build.log"
done
