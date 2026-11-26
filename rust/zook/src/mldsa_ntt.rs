//! Fast Reed–Solomon encoders for the ML-DSA field on base-field domains.
//!
//! Domains have `n = c * 2^k` points with `c` in {1, 3, 11, 33} and `k <= 13`,
//! all inside F_q^* (q - 1 = 2^13 * 3 * 11 * 31). Codeword index
//! `i = j * 2^k + p` holds the evaluation at `g^j * h^bitrev_k(p)`, where `g`
//! has order `n` and `h = g^c`. The transform runs on rows of 32-bit words, so
//! the inner loop is the same twiddle applied across all interleaved
//! polynomials. `Q6` codewords are encoded coordinate by coordinate.
use crate::{
    algebra::ntt::{PolynomialSegment, Polynomials, ReedSolomon},
    buffer::{Buffer, BufferOps},
    mldsa_q6::{P, Q, Q6},
};
use ark_ff::{BigInt, Fp};
use core::marker::PhantomData;

const P64: u64 = P as u64;
const TWO_P: u32 = 2 * P;
const MAX_LOG: u32 = 13;
/// Coset counts preferred when choosing a codeword length.
const COSETS: [usize; 4] = [1, 3, 11, 33];
/// Every odd divisor of q - 1; all of them can be encoded.
const ALL_COSETS: [usize; 8] = [1, 3, 11, 31, 33, 93, 341, 1023];

fn pow_mod(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % P64;
        }
        b = b * b % P64;
        e >>= 1;
    }
    r
}
/// Shoup companion floor(w * 2^32 / q).
#[inline(always)]
fn shoup(w: u32) -> u32 {
    ((u64::from(w) << 32) / P64) as u32
}
/// `x * w mod q` in [0, 2q) for any `x < 2^32` and `w < q`.
#[inline(always)]
fn mul_shoup(x: u32, w: u32, ws: u32) -> u32 {
    let t = ((u64::from(x) * u64::from(ws)) >> 32) as u32;
    x.wrapping_mul(w).wrapping_sub(t.wrapping_mul(P))
}
#[inline(always)]
fn reduce_once(x: u32, m: u32) -> u32 {
    x.min(x.wrapping_sub(m))
}
fn split(n: usize) -> Option<(usize, u32)> {
    if n == 0 {
        return None;
    }
    let k = n.trailing_zeros().min(MAX_LOG);
    let c = n >> k;
    ALL_COSETS.contains(&c).then_some((c, k))
}
fn orders(cosets: &[usize]) -> Vec<usize> {
    let mut v: Vec<usize> = cosets
        .iter()
        .flat_map(|c| (0..=MAX_LOG).map(move |k| c << k))
        .collect();
    v.sort_unstable();
    v.dedup();
    v
}
fn next_order(size: usize) -> Option<usize> {
    // Prefer few cosets; fall back to any divisor of q - 1 for very long codes.
    orders(&COSETS)
        .into_iter()
        .find(|n| *n >= size)
        .or_else(|| orders(&ALL_COSETS).into_iter().find(|n| *n >= size))
}
/// Plain generator of the order-`n` subgroup.
fn generator(n: usize) -> u64 {
    assert!((P64 - 1) % n as u64 == 0);
    pow_mod(10, (P64 - 1) / n as u64)
}
fn point(n: usize, index: usize) -> u64 {
    let (c, k) = split(n).expect("unsupported codeword length");
    assert!(index < n);
    let (j, p) = (index >> k, index & ((1 << k) - 1));
    let t = if k == 0 {
        0
    } else {
        p.reverse_bits() >> (usize::BITS - k)
    };
    pow_mod(generator(n), (j + c * t) as u64)
}

/// Encode `width` interleaved polynomials of `m` coefficients.
/// `coeffs` is coefficient-major (`coeffs[i * width + col]`), values below q.
/// Returns `n * width` words, row-major, values below q.
pub fn encode_rows(coeffs: &[u32], m: usize, width: usize, n: usize) -> Vec<u32> {
    assert_eq!(coeffs.len(), m * width);
    let (c, k) = split(n).expect("unsupported codeword length");
    assert!(m <= n);
    let size = 1usize << k;
    let g = generator(n);
    let h = pow_mod(g, c as u64);
    // Twiddles h^t for t < size / 2.
    let half = size / 2;
    let mut tw = Vec::with_capacity(half.max(1));
    let mut x = 1u64;
    for _ in 0..half.max(1) {
        tw.push((x as u32, shoup(x as u32)));
        x = x * h % P64;
    }
    let mut out = vec![0u32; n * width];
    let mut scale = vec![(0u32, 0u32); m];
    for j in 0..c {
        let block = &mut out[j * size * width..(j + 1) * size * width];
        // Coefficient i of f(g^j Y) is f_i * g^(j i); Y^size = 1 on the subgroup.
        let gj = pow_mod(g, j as u64);
        let mut s = 1u64;
        for e in &mut scale {
            *e = (s as u32, shoup(s as u32));
            s = s * gj % P64;
        }
        for (i, &(w, ws)) in scale.iter().enumerate() {
            let src = &coeffs[i * width..(i + 1) * width];
            let row = i & (size - 1);
            let dst = &mut block[row * width..(row + 1) * width];
            if i < size {
                for (d, &v) in dst.iter_mut().zip(src) {
                    *d = mul_shoup(v, w, ws);
                }
            } else {
                for (d, &v) in dst.iter_mut().zip(src) {
                    *d = reduce_once(*d + mul_shoup(v, w, ws), TWO_P);
                }
            }
        }
        // Gentleman–Sande, natural order in, bit-reversed order out, values in [0, 2q).
        let mut len = half;
        while len >= 1 {
            let stride = half / len;
            for start in (0..size).step_by(2 * len) {
                for t in 0..len {
                    let (w, ws) = tw[t * stride];
                    let (lo, hi) = block.split_at_mut((start + t + len) * width);
                    let a = &mut lo[(start + t) * width..(start + t + 1) * width];
                    let b = &mut hi[..width];
                    if t == 0 {
                        for (x, y) in a.iter_mut().zip(b.iter_mut()) {
                            let (u, v) = (*x, *y);
                            *x = reduce_once(u + v, TWO_P);
                            *y = reduce_once(u + TWO_P - v, TWO_P);
                        }
                    } else {
                        for (x, y) in a.iter_mut().zip(b.iter_mut()) {
                            let (u, v) = (*x, *y);
                            *x = reduce_once(u + v, TWO_P);
                            *y = mul_shoup(u + TWO_P - v, w, ws);
                        }
                    }
                }
            }
            len /= 2;
        }
        for v in block.iter_mut() {
            *v = reduce_once(*v, P);
        }
    }
    out
}

/// Row `poly` of every segment, in coefficient order.
fn rows<'a, F: Copy>(
    segments: &'a [PolynomialSegment<'a, F>],
    poly: usize,
) -> impl Iterator<Item = &'a [F]> {
    segments.iter().map(move |s| {
        let (buffer, row, width) = (
            poly / s.rows_per_buffer(),
            poly % s.rows_per_buffer(),
            s.row_width(),
        );
        &s.buffer(buffer).to_slice()[row * width..(row + 1) * width]
    })
}

#[derive(Debug, Default)]
pub struct FastQ;
impl ReedSolomon<Q> for FastQ {
    fn next_order(&self, size: usize) -> Option<usize> {
        next_order(size)
    }
    fn generator(&self, codeword_length: usize) -> Q {
        Q::from(generator(codeword_length))
    }
    fn evaluation_points(&self, _: usize, codeword_length: usize, indices: &[usize]) -> Vec<Q> {
        indices
            .iter()
            .map(|&i| Q::from(point(codeword_length, i)))
            .collect()
    }
    fn interleaved_encode(&self, polynomials: Polynomials<'_, Q>, n: usize) -> Buffer<Q> {
        let (width, m) = (polynomials.len(), polynomials.polynomial_length());
        if width == 0 {
            return Buffer::from(Vec::new());
        }
        // The transform is linear, so it runs directly on Montgomery limbs.
        let mut coeffs = vec![0u32; m * width];
        for col in 0..width {
            let mut i = 0;
            for row in rows(polynomials.segments(), col) {
                for x in row {
                    coeffs[i * width + col] = x.0 .0[0] as u32;
                    i += 1;
                }
            }
            assert_eq!(i, m);
        }
        let out = encode_rows(&coeffs, m, width, n);
        Buffer::from(
            out.into_iter()
                .map(|v| Fp(BigInt([u64::from(v)]), PhantomData))
                .collect::<Vec<Q>>(),
        )
    }
}

#[derive(Debug, Default)]
pub struct FastQ6;
impl ReedSolomon<Q6> for FastQ6 {
    fn next_order(&self, size: usize) -> Option<usize> {
        next_order(size)
    }
    fn generator(&self, codeword_length: usize) -> Q6 {
        Q6::from(generator(codeword_length))
    }
    fn evaluation_points(&self, _: usize, codeword_length: usize, indices: &[usize]) -> Vec<Q6> {
        indices
            .iter()
            .map(|&i| Q6::from(point(codeword_length, i)))
            .collect()
    }
    fn interleaved_encode(&self, polynomials: Polynomials<'_, Q6>, n: usize) -> Buffer<Q6> {
        let (polys, m) = (polynomials.len(), polynomials.polynomial_length());
        if polys == 0 {
            return Buffer::from(Vec::new());
        }
        let width = 6 * polys;
        let mut coeffs = vec![0u32; m * width];
        for col in 0..polys {
            let mut i = 0;
            for row in rows(polynomials.segments(), col) {
                for x in row {
                    coeffs[i * width + 6 * col..i * width + 6 * col + 6].copy_from_slice(&x.0);
                    i += 1;
                }
            }
            assert_eq!(i, m);
        }
        let out = encode_rows(&coeffs, m, width, n);
        Buffer::from(
            out.chunks_exact(6)
                .map(|c| Q6(c.try_into().unwrap()))
                .collect::<Vec<Q6>>(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::Field;
    use ark_std::rand::{rngs::StdRng, SeedableRng};
    fn check<F: Field>(e: &dyn ReedSolomon<F>, sizes: &[(usize, usize, usize)])
    where
        ark_std::rand::distributions::Standard: ark_std::rand::distributions::Distribution<F>,
    {
        let mut rng = StdRng::seed_from_u64(11);
        for &(polys, m, n) in sizes {
            let split = m / 3;
            let head: Vec<Buffer<F>> = (0..polys)
                .map(|_| (0..split).map(|_| F::rand(&mut rng)).collect::<Vec<_>>().into())
                .collect();
            let tail: Buffer<F> = (0..polys * (m - split))
                .map(|_| F::rand(&mut rng))
                .collect::<Vec<_>>()
                .into();
            let head_refs: Vec<&Buffer<F>> = head.iter().collect();
            let tail_refs = [&tail];
            let segments = [
                PolynomialSegment::new(&head_refs, 1, split),
                PolynomialSegment::new(&tail_refs, polys, m - split),
            ];
            let code = e.interleaved_encode(Polynomials::from_segments(&segments), n);
            assert_eq!(code.len(), polys * n);
            let ids: Vec<usize> = (0..n).collect();
            let points = e.evaluation_points(m, n, &ids);
            let mut sorted = points.clone();
            sorted.sort_unstable();
            sorted.dedup();
            assert_eq!(sorted.len(), n, "points must be distinct");
            for i in (0..n).step_by((n / 97).max(1)) {
                for p in 0..polys {
                    let coefficients = head[p].to_slice().iter().chain(
                        &tail.to_slice()[p * (m - split)..(p + 1) * (m - split)],
                    );
                    let expected = coefficients
                        .rev()
                        .fold(F::ZERO, |acc, c| acc * points[i] + c);
                    assert_eq!(code.to_slice()[i * polys + p], expected, "{polys} {m} {n} {i}");
                }
            }
        }
    }
    #[test]
    fn encoders_match_horner() {
        let sizes = [
            (1, 5, 8),
            (3, 100, 384),
            (4, 700, 2048),
            (2, 1500, 3 * 8192),
            (5, 300, 11 * 64),
            (2, 200, 31 * 16),
            (1, 3000, 93 * 64),
            (2, 9000, 33 * 1024),
            (2, 4182, 3 * 8192),
            (3, 20000, 3 * 8192),
        ];
        check::<Q>(&FastQ, &sizes);
        check::<Q6>(&FastQ6, &sizes);
        assert_eq!(next_order(16384), Some(16896));
        assert_eq!(next_order(8192), Some(8192));
        assert_eq!(next_order(270_337), Some(341 * 1024));
        assert_eq!(next_order(8_380_417), None);
    }
}
