// LOCAL ARM STUB (not the production kernel): ag_suffix = ag_suffix_ref with ag_code::ag_product.
use flock_core::field::F128;
pub const NS: usize = 158;
const GW: usize = 128;
fn fx(x: F128, y: F128) -> F128 { F128 { lo: x.lo ^ y.lo, hi: x.hi ^ y.hi } }
pub fn ag_suffix(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> { ag_suffix_ref(a, b, w, crate::ag_code::ag_product) }
/// Scalar reference for checks: the same sum from the bit-by-bit product.
pub fn ag_suffix_ref(a: &[u64], b: &[u64], w: &[F128], prod: impl Fn(u64, u64) -> [u64; 3]) -> Vec<F128> {
    let mut acc = vec![F128::ZERO; NS];
    for gi in 0..w.len() {
        let ps: Vec<[u64; 3]> = (0..GW).map(|j| prod(a[gi * GW + j], b[gi * GW + j])).collect();
        for t in 0..NS {
            let mut v = F128::ZERO;
            for j in 0..GW { if (ps[j][t / 64] >> (t % 64)) & 1 == 1 { if j < 64 { v.lo |= 1 << j } else { v.hi |= 1 << (j - 64) } } }
            acc[t] = fx(acc[t], w[gi] * v);
        }
    }
    acc
}
