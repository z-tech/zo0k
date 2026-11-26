//! Reed-Solomon code over an affine F_2-subspace of GF(2^128) in the LCH14
//! "novel polynomial basis".
//!
//! Domain of size 2^d: x_i = 2^64 + i (the integer i read as a field element).
//! With beta_j = x^j: W_0(X) = X, W_{j+1}(X) = W_j(X) * (W_j(X) + W_j(beta_j)),
//! What_j = W_j / W_j(beta_j), and b_i(X) = product of What_j(X) over the set
//! bits j of i. deg b_i = i, so coefficient vectors of length m describe
//! exactly the polynomials of degree < m. The basis does not depend on d.
use crate::field::F128;
use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

pub const MAX_LOG: usize = 26;

/// Evaluation point number `i`.
#[inline]
pub fn point(i: usize) -> F128 {
    F128((1u128 << 64) ^ i as u128)
}
pub fn ceil_log2(n: usize) -> usize {
    assert!(n >= 1);
    n.next_power_of_two().trailing_zeros() as usize
}

struct Basis {
    w: [F128; MAX_LOG],    // W_j(beta_j)
    winv: [F128; MAX_LOG], // 1 / W_j(beta_j)
}
fn basis() -> &'static Basis {
    static B: OnceLock<Basis> = OnceLock::new();
    B.get_or_init(|| {
        let mut w = [F128::ZERO; MAX_LOG];
        let mut winv = [F128::ZERO; MAX_LOG];
        for j in 0..MAX_LOG {
            let mut v = F128(1 << j);
            for k in 0..j {
                v = v * (v + w[k]);
            }
            w[j] = v;
            winv[j] = v
                .inverse()
                .expect("beta_j lies outside span(beta_0..beta_{j-1})");
        }
        Basis { w, winv }
    })
}
/// What_j(x) for j < levels.
pub fn what(x: F128, levels: usize) -> [F128; MAX_LOG] {
    assert!(levels <= MAX_LOG);
    let b = basis();
    let mut out = [F128::ZERO; MAX_LOG];
    let mut v = x;
    for j in 0..levels {
        out[j] = v * b.winv[j];
        v = v * (v + b.w[j]);
    }
    out
}

/// Butterfly constants: t[j][m] = (T, T*x^64) with T = What_j(x_s) for the
/// block starting at s = m * 2^(j+1). The second entry saves one carry-less
/// product per butterfly.
pub struct Twiddles {
    t: Vec<Vec<[F128; 2]>>,
}
pub fn twiddles(log: usize) -> Arc<Twiddles> {
    assert!(log <= MAX_LOG);
    static CACHE: OnceLock<Mutex<HashMap<usize, Arc<Twiddles>>>> = OnceLock::new();
    let mut cache = CACHE.get_or_init(Default::default).lock().unwrap();
    cache
        .entry(log)
        .or_insert_with(|| {
            // What_j is F_2-linear: What_j(x_s) = What_j(2^64) + sum over set bits b of s of What_j(beta_b).
            let offset = what(point(0), log);
            let betas: Vec<_> = (0..log).map(|b| what(F128(1 << b), b)).collect();
            let t = (0..log)
                .map(|j| {
                    // Multiplication by x^64 is linear too, so both entries follow the same rule.
                    let shift = F128(1 << 64);
                    let bits = log - 1 - j;
                    let mut v = vec![[F128::ZERO; 2]; 1 << bits];
                    v[0] = [offset[j], offset[j] * shift];
                    for k in 0..bits {
                        let add = betas[j + 1 + k][j];
                        let add = [add, add * shift];
                        for m in 0..1 << k {
                            v[(1 << k) + m] = [v[m][0] + add[0], v[m][1] + add[1]];
                        }
                    }
                    v
                })
                .collect();
            Arc::new(Twiddles { t })
        })
        .clone()
}

#[inline(always)]
fn butterflies(lo: &mut [F128], hi: &mut [F128], t: [F128; 2]) {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    unsafe {
        use crate::field::neon::{fixed, mul_fixed};
        use core::arch::aarch64::{veorq_u64, vld1q_u64, vst1q_u64};
        let f = fixed(t[0].0, t[1].0);
        let n = lo.len().min(hi.len());
        // F128 is a transparent little-endian u128: two u64 lanes, low first.
        let (pa, pb) = (lo.as_mut_ptr().cast::<u64>(), hi.as_mut_ptr().cast::<u64>());
        for i in 0..n {
            let (a, b) = (vld1q_u64(pa.add(2 * i)), vld1q_u64(pb.add(2 * i)));
            let na = veorq_u64(a, mul_fixed(&f, b));
            vst1q_u64(pa.add(2 * i), na);
            vst1q_u64(pb.add(2 * i), veorq_u64(na, b));
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    for (a, b) in lo.iter_mut().zip(hi.iter_mut()) {
        let na = *a + t[0] * *b;
        *a = na;
        *b = na + *b;
    }
}
/// In-place transform of a full block of 2^lg coefficients starting at global index `pos`.
fn dense(data: &mut [F128], lg: usize, pos: usize, tw: &Twiddles) {
    const BASE: usize = 9;
    if lg > BASE {
        let half = 1 << (lg - 1);
        let (lo, hi) = data.split_at_mut(half);
        butterflies(lo, hi, tw.t[lg - 1][pos >> lg]);
        dense(lo, lg - 1, pos, tw);
        dense(hi, lg - 1, pos + half, tw);
        return;
    }
    for j in (0..lg).rev() {
        let h = 1 << j;
        let first = pos >> (j + 1);
        for (m, block) in data.chunks_exact_mut(2 * h).enumerate() {
            let (lo, hi) = block.split_at_mut(h);
            butterflies(lo, hi, tw.t[j][first + m]);
        }
    }
}
/// Evaluate the polynomial whose coefficients are the concatenation of
/// `parts` (zero-extended) on the whole domain of size 2^log.
pub fn encode(parts: &[&[F128]], log: usize, out: &mut [F128]) {
    let d = 1usize << log;
    let m: usize = parts.iter().map(|p| p.len()).sum();
    assert!(out.len() == d && m >= 1 && m <= d);
    let lg = ceil_log2(m);
    let block = 1usize << lg;
    let tw = twiddles(log);
    // Above the smallest block containing all coefficients the transform only copies.
    for (k, chunk) in out.chunks_exact_mut(block).enumerate() {
        let mut at = 0;
        for p in parts {
            chunk[at..at + p.len()].copy_from_slice(p);
            at += p.len();
        }
        chunk[at..].fill(F128::ZERO);
        if lg > 0 {
            // m > block / 2 by the choice of lg: the upper half holds m - block/2
            // coefficients, and beyond them the top butterfly only copies.
            let half = block / 2;
            let (lo, hi) = chunk.split_at_mut(half);
            let filled = m - half;
            butterflies(
                &mut lo[..filled],
                &mut hi[..filled],
                tw.t[lg - 1][(k * block) >> lg],
            );
            hi[filled..].copy_from_slice(&lo[filled..]);
            dense(lo, lg - 1, k * block, &tw);
            dense(hi, lg - 1, k * block + half, &tw);
        }
    }
}

/// out[i] = scale * b_i(x).
pub fn basis_values(x: F128, scale: F128, out: &mut [F128]) {
    let len = out.len();
    if len == 0 {
        return;
    }
    out[0] = scale;
    let levels = ceil_log2(len);
    let wh = what(x, levels);
    let mut size = 1;
    for j in 0..levels {
        let count = size.min(len - size);
        let (lo, hi) = out.split_at_mut(size);
        for i in 0..count {
            hi[i] = lo[i] * wh[j];
        }
        size *= 2;
    }
}
/// acc[i] += scale * b_i(x).
pub fn accumulate_basis(acc: &mut [F128], x: F128, scale: F128, scratch: &mut Vec<F128>) {
    scratch.resize(acc.len(), F128::ZERO);
    basis_values(x, scale, scratch);
    for (a, s) in acc.iter_mut().zip(scratch.iter()) {
        *a += *s;
    }
}
/// Transposed butterfly: weights (alpha, beta) on the outputs become
/// (alpha + beta, t * (alpha + beta) + beta) on the inputs.
#[inline(always)]
fn transposed_butterflies(lo: &mut [F128], hi: &mut [F128], t: F128) {
    for (a, b) in lo.iter_mut().zip(hi.iter_mut()) {
        let s = *a + *b;
        *a = s;
        *b = t * s + *b;
    }
}
/// acc[i] += sum over (index, weight) in `points` of weight * b_i(x_index), for
/// every i < acc.len(). This is the transpose of `encode` on the domain of
/// size 2^log applied to a sparse vector, and costs about
/// (domain size / 2) * log2(acc.len()) multiplications regardless of the
/// number of points.
pub fn accumulate_points(acc: &mut [F128], log: usize, points: &[(usize, F128)]) {
    const LOW: usize = 6;
    let m = acc.len();
    if m == 0 || points.is_empty() {
        return;
    }
    let lg = ceil_log2(m);
    assert!(lg <= log && points.iter().all(|p| p.0 >> log == 0));
    if lg <= LOW {
        let mut scratch = Vec::new();
        for &(i, z) in points {
            accumulate_basis(acc, point(i), z, &mut scratch);
        }
        return;
    }
    let block = 1usize << lg;
    let tw = twiddles(log);
    let mut buf = vec![F128::ZERO; block];
    let mut low = [F128::ZERO; 1 << LOW];
    for k in 0..(1usize << log) / block {
        let mut any = false;
        for &(i, z) in points.iter().filter(|p| p.0 >> lg == k) {
            if !any {
                buf.fill(F128::ZERO);
                any = true;
            }
            // Levels below LOW: the point's weight spreads over its aligned run of 2^LOW cells.
            basis_values(point(i), z, &mut low);
            let start = (i & (block - 1)) & !((1 << LOW) - 1);
            for (b, l) in buf[start..start + (1 << LOW)].iter_mut().zip(&low) {
                *b += *l;
            }
        }
        if !any {
            continue;
        }
        for j in LOW..lg {
            let h = 1 << j;
            let first = (k * block) >> (j + 1);
            for (n, pair) in buf.chunks_exact_mut(2 * h).enumerate() {
                let (lo, hi) = pair.split_at_mut(h);
                transposed_butterflies(lo, hi, tw.t[j][first + n][0]);
            }
        }
        // Above lg the transform replicates coefficients, so its transpose sums the blocks.
        for (a, b) in acc.iter_mut().zip(&buf) {
            *a += *b;
        }
    }
}
/// sum_i coeffs[i] * b_i(x).
pub fn evaluate(coeffs: &[F128], x: F128, scratch: &mut Vec<F128>) -> F128 {
    scratch.resize(coeffs.len(), F128::ZERO);
    basis_values(x, F128::ONE, scratch);
    crate::field::dot(coeffs, scratch)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha::Rng;
    #[test]
    fn transform_matches_direct_evaluation() {
        let mut rng = Rng::from_seed([3; 32]);
        let mut scratch = Vec::new();
        for (log, m) in [
            (1, 1),
            (1, 2),
            (3, 5),
            (6, 64),
            (7, 33),
            (10, 300),
            (11, 600),
            (12, 513),
            (13, 1),
        ] {
            let coeffs = rng.fields(m);
            let mut out = vec![F128::ZERO; 1 << log];
            let split = m / 3;
            encode(&[&coeffs[..split], &coeffs[split..]], log, &mut out);
            let step = ((1usize << log) / 37).max(1);
            for i in (0..1 << log).step_by(step).chain([(1 << log) - 1]) {
                assert_eq!(
                    out[i],
                    evaluate(&coeffs, point(i), &mut scratch),
                    "log {log} m {m} i {i}"
                );
            }
        }
    }
    /// Rank of a matrix over GF(2^128) by Gaussian elimination.
    fn rank(mut m: Vec<Vec<F128>>) -> usize {
        let (rows, cols) = (m.len(), m[0].len());
        let mut r = 0;
        for c in 0..cols {
            let Some(p) = (r..rows).find(|&i| m[i][c] != F128::ZERO) else {
                continue;
            };
            m.swap(r, p);
            let inv = m[r][c].inverse().unwrap();
            for i in r + 1..rows {
                let f = m[i][c] * inv;
                if f != F128::ZERO {
                    for k in c..cols {
                        let x = m[r][k];
                        m[i][k] += f * x;
                    }
                }
            }
            r += 1;
            if r == rows {
                break;
            }
        }
        r
    }
    #[test]
    fn pad_coefficients_mask_any_set_of_queried_symbols() {
        // Full-size shape: message length 10,240, 150 pad coefficients, 141 queries.
        // The map pad -> (pad part of the column polynomial at the queried points)
        // must be onto, for any distinct points of the domain.
        let (l0, p0, t0, d0) = (10240usize, 150usize, 141usize, 16usize);
        let mut rng = Rng::from_seed([5; 32]);
        for trial in 0..3 {
            let mut points: Vec<usize> = match trial {
                0 => (0..t0).collect(),                 // a contiguous run
                1 => (0..t0).map(|q| q << 9).collect(), // spread over the top bits
                _ => rng
                    .fields(4 * t0)
                    .iter()
                    .map(|x| (x.0 as usize) & ((1 << d0) - 1))
                    .collect(),
            };
            points.sort_unstable();
            points.dedup();
            points.truncate(t0);
            assert_eq!(points.len(), t0);
            let rows: Vec<Vec<F128>> = points
                .iter()
                .map(|&i| {
                    let mut b = vec![F128::ZERO; l0 + p0];
                    basis_values(point(i), F128::ONE, &mut b);
                    b[l0..].to_vec()
                })
                .collect();
            assert_eq!(rank(rows), t0, "trial {trial}");
        }
        // Control: with fewer pad coefficients than points the map cannot be onto.
        let rows: Vec<Vec<F128>> = (0..20)
            .map(|i| {
                let mut b = vec![F128::ZERO; 256 + 12];
                basis_values(point(i), F128::ONE, &mut b);
                b[256..].to_vec()
            })
            .collect();
        assert_eq!(rank(rows), 12);
    }
    #[test]
    fn transposed_accumulation_matches_point_by_point() {
        let mut rng = Rng::from_seed([6; 32]);
        let mut scratch = Vec::new();
        for (log, m, count) in [
            (4usize, 9usize, 5usize),
            (7, 64, 3),
            (8, 65, 40),
            (11, 300, 17),
            (12, 1025, 60),
            (13, 1500, 1),
            (12, 4096, 33),
        ] {
            let weights = rng.fields(count);
            let mut points: Vec<(usize, F128)> = rng
                .fields(count)
                .iter()
                .zip(&weights)
                .map(|(x, w)| ((x.0 as usize) & ((1 << log) - 1), *w))
                .collect();
            points.push(points[0]); // a repeated index must add up
            points.push((0, weights[0]));
            points.push(((1 << log) - 1, weights[0]));
            let start = rng.fields(m);
            let mut fast = start.clone();
            accumulate_points(&mut fast, log, &points);
            let mut slow = start.clone();
            for &(i, z) in &points {
                accumulate_basis(&mut slow, point(i), z, &mut scratch);
            }
            assert_eq!(fast, slow, "log {log} m {m}");
        }
        let mut untouched = vec![F128::ONE; 10];
        accumulate_points(&mut untouched, 8, &[]);
        assert_eq!(untouched, vec![F128::ONE; 10]);
    }
    #[test]
    fn basis_structure_used_by_the_padding_argument() {
        let mut rng = Rng::from_seed([4; 32]);
        // b_{L+j} = b_L * b_j when L is a multiple of 256 and j < 256.
        let x = rng.field();
        let mut all = vec![F128::ZERO; 1024 + 256];
        basis_values(x, F128::ONE, &mut all);
        for l in [256usize, 512, 768, 1024] {
            for j in [0usize, 1, 17, 255] {
                assert_eq!(all[l + j], all[l] * all[j]);
            }
        }
        // No basis polynomial vanishes on the affine domain; each is linear over F_2.
        for j in 0..20 {
            let c = what(point(0), 21)[j];
            for i in [0usize, 1, 2, 77, 4095, 65535, (1 << 20) - 1] {
                assert_ne!(what(point(i), 21)[j], F128::ZERO);
                let a = what(F128(i as u128), 21)[j];
                assert_eq!(what(point(i), 21)[j], a + c);
            }
            // What_j vanishes on span(beta_0..beta_{j-1}) and equals 1 at beta_j.
            assert_eq!(what(F128((1 << j) - 1), 21)[j], F128::ZERO);
            assert_eq!(what(F128(1 << j), 21)[j], F128::ONE);
        }
        let mut acc = rng.fields(300);
        let before = acc.clone();
        let (x, s) = (rng.field(), rng.field());
        let mut scratch = Vec::new();
        accumulate_basis(&mut acc, x, s, &mut scratch);
        let mut direct = vec![F128::ZERO; 300];
        basis_values(x, F128::ONE, &mut direct);
        for i in 0..300 {
            assert_eq!(acc[i], before[i] + s * direct[i]);
        }
    }
}
