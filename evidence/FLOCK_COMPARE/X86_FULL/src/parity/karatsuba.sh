#!/usr/bin/env bash
set -eu
cd /work
mkdir zx10-karatsuba
cd zx10-karatsuba
cp -a --reflink=always ../zx10-domain/src ../zx10-domain/tree .
sed -i 's@/work/zx10-domain@/work/zx10-karatsuba@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p = Path('src/ag_kernel.rs')
s = p.read_text().replace('2 * g::Z', '3 * g::Z')
s = s.replace('let t64 = ghash_shift64_x4(t);','let mixed_weight = xor(t, _mm512_shuffle_epi32::<0x4e>(t));')
start = s.index('                let lo = _mm512_xor_si512(_mm512_clmul')
end = s.index('\n            }', start)
s = s[:start] + '''                let mixed_value = xor(v, _mm512_shuffle_epi32::<0x4e>(v));
                let low = _mm512_clmulepi64_epi128::<0x00>(v, t);
                let high = _mm512_clmulepi64_epi128::<0x11>(v, t);
                let mixed = _mm512_clmulepi64_epi128::<0x00>(mixed_value, mixed_weight);
                *acc.add(i) = xor(*acc.add(i), low);
                *acc.add(Z + i) = xor(*acc.add(Z + i), high);
                *acc.add(2 * Z + i) = xor(*acc.add(2 * Z + i), mixed);''' + s[end:]
s = s.replace('ghash_reduce_acc_x4(acc[i], acc[Z + i], _mm512_setzero_si512())',
              'ghash_reduce_acc_x4(acc[i], xor(xor(acc[i], acc[Z + i]), acc[2 * Z + i]), acc[Z + i])')
p.write_text(s)
PY
src/run.sh build
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
for check in test false sparse-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT $check: PASS" "logs/$check.log"
done
for spec in zx10-domain zx10-karatsuba; do
    "/work/$spec/src/run.sh" vector "/work/zx10-karatsuba/$spec.proof" > "logs/$spec-vector.log" 2>&1
    ZK_IN_SEED=20261207 Q_WARM=2 "/work/$spec/src/run.sh" time 3 > "logs/$spec-time.log" 2>&1
    grep -q 'all proofs verified, all self-checks true: true' "logs/$spec-time.log"
done
cmp zx10-domain.proof zx10-karatsuba.proof
