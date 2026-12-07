#!/usr/bin/env bash
set -eu
cd /work
mkdir zx10-witness
cd zx10-witness
cp -a --reflink=always ../zx10-pruned/src ../zx10-pruned/tree .
sed -i 's@/work/zx10-pruned@/work/zx10-witness@g' src/*.rs src/run.sh
python3 - <<'PY'
from pathlib import Path
p=Path('src/q4_triple.rs')
s=p.read_text()
start=s.index('mod fast8 {')
prefix,s=s[:start],s[start:]
s=s.replace('struct Pk { z:', 'struct Pk { pending: usize, buf: [[__m512i; 8]; 3], z:',1)
idx=s.index('    /// Push 62 bits')
s=s[:idx]+'''    #[inline(always)]
    unsafe fn publish_tile<const LS: usize>(cols: &[__m512i; 8], dst: *mut u64) { unsafe {
        let low = _mm512_setr_epi64(0,1,8,9,4,5,12,13);
        let high = _mm512_setr_epi64(2,3,10,11,6,7,14,15);
        for odd in 0..2 {
            let pairs: [__m512i; 4] = std::array::from_fn(|p| {
                if odd == 0 { _mm512_unpacklo_epi64(cols[2*p], cols[2*p+1]) }
                else { _mm512_unpackhi_epi64(cols[2*p], cols[2*p+1]) }
            });
            for (idx, off) in [(low, 0), (high, 2)] {
                let a = _mm512_permutex2var_epi64(pairs[0], idx, pairs[1]);
                let b = _mm512_permutex2var_epi64(pairs[2], idx, pairs[3]);
                _mm512_storeu_si512(dst.add((off + odd)*LS).cast(), _mm512_shuffle_i64x2::<0x44>(a,b));
                _mm512_storeu_si512(dst.add((off + odd + 4)*LS).cast(), _mm512_shuffle_i64x2::<0xee>(a,b));
            }
        }
    } }
    #[inline(always)]
    unsafe fn flush_partial<const LS: usize>(pk: &Pk) { unsafe {
        for (s, dst) in [pk.pz, pk.pa, pk.pb].into_iter().enumerate() {
            for j in 0..pk.pending { store::<LS>(pk.buf[s][j], dst, pk.w - pk.pending + j); }
        }
    } }
'''+s[idx:]
a=s.index('                store::<LS>(_mm512_or_si512(pk.z')
b=s.index('                pk.z = ',a)
s=s[:a]+'''                for (i, v) in [(pk.z,z),(pk.a,a),(pk.b,b)].into_iter().enumerate() {
                    pk.buf[i][pk.pending] = _mm512_or_si512(v.0, _mm512_sll_epi64(v.1, sl));
                }
                pk.pending += 1;
                if pk.pending == 8 {
                    for (i, dst) in [pk.pz,pk.pa,pk.pb].into_iter().enumerate() {
                        publish_tile::<LS>(&pk.buf[i], dst.add(pk.w - 7));
                    }
                    pk.pending = 0;
                }
'''+s[b:]
s=s.replace('let mut pk = Pk { z:', 'let mut pk = Pk { pending: 0, buf: [[_mm512_setzero_si512();8];3], z:')
s=s.replace('            debug_assert!(pk.w == 180', '            flush_partial::<LS>(&pk);\n            debug_assert!(pk.w == 180').replace('                let e = carry_end(j);', '                flush_partial::<LS>(&pk);\n                let e = carry_end(j);',1)
p.write_text(prefix+s)
PY
src/run.sh build
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
for check in test false sparse-test source-test; do
    src/run.sh "$check" > "logs/$check.log" 2>&1
    grep -q "RESULT $check: PASS" "logs/$check.log"
done
src/run.sh vector witness.proof > logs/vector.log 2>&1
cmp witness.proof /work/zx10-pruned/pruned.proof
sed 's/build=zx9-nzmatched/build=zx10-pruned/; s/mode=2/mode=3/; s/then build=zx10-domain/then build=zx10-witness/' /work/parity-compare.sh > compare.sh
bash compare.sh parity-witness-match
