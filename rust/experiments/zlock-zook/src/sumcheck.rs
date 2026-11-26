//! Cubic sumcheck with a compact characteristic-two zero-sum mask.
use crate::flock::{F128 as F, F256Unreduced, f128_slice::bind_split_half};

pub(crate) fn fold(v: &mut Vec<F>, r: F) {
    let h = v.len() / 2;
    let (lo, hi) = v.split_at_mut(h);
    bind_split_half(lo, hi, r);
    v.truncate(h);
}

/// Top index bit first, matching the split-half folds.
pub(crate) fn weights(r: &[F]) -> Vec<F> {
    // The leader's lincheck::build_eq_table doubles into disjoint halves.
    // Reverse the coordinates for our top-bit-first indexing. Allocate once;
    // retain safe initialized storage instead of importing alloc_uninit_vec.
    let mut w = vec![F::ZERO; 1usize << r.len()];
    w[0] = F::ONE;
    let mut len = 1;
    for &x in r.iter().rev() {
        for i in 0..len {
            let v = w[i];
            let t = v * x;
            w[i] = v + t;
            w[i + len] = t;
        }
        len *= 2;
    }
    w
}

/// Marginalize the first coordinate of an equality-weight table in place.
/// Since eq(t,0)+eq(t,1)=1, adding corresponding halves gives the next
/// suffix table with no field multiplications or division (also at t=0,1).
pub(crate) fn advance_tail(w: &mut Vec<F>) {
    assert!(w.len() >= 2 && w.len().is_power_of_two());
    let h = w.len() / 2;
    let (lo, hi) = w.split_at_mut(h);
    for (a, &b) in lo.iter_mut().zip(hi.iter()) {
        *a += b;
    }
    w.truncate(h);
}

fn is_boolean(v: &[F]) -> bool {
    v.iter().fold(0u64, |acc, x| acc | x.hi | (x.lo & !1)) == 0
}

#[inline]
fn select_bit(value: F, bit: u64) -> F {
    let mask = 0u64.wrapping_sub(bit);
    F::new(value.lo & mask, value.hi & mask)
}

/// Initial Boolean-table fold, analogous to Flock's Boolean witness folds.
/// No field multiplication is needed: results are 0, 1, r, or 1+r.
/// Arbitrary-field tables safely retain the general kernel (negative tests).
pub(crate) fn fold_first(v: &mut Vec<F>, r: F) {
    assert!(v.len() >= 2 && v.len().is_power_of_two());
    if !is_boolean(v) {
        fold(v, r);
        return;
    }
    let h = v.len() / 2;
    let (lo, hi) = v.split_at_mut(h);
    for (a, &b) in lo.iter_mut().zip(hi.iter()) {
        *a += select_bit(r, a.lo ^ b.lo);
    }
    v.truncate(h);
}

/// First-round cubic from Boolean tables. Like the leader's packed witness
/// routines, products by bits select equality weights rather than multiply.
/// This handles *invalid* Boolean rows too: p(0) and p(1) need not vanish.
/// Non-Boolean witnesses use the general kernel, never truncated bit values.
pub(crate) fn cubic_first(a: &[F], b: &[F], c: &[F], tail_weights: &[F], e0: F, e1: F) -> [F; 4] {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    assert!(a.len() >= 2 && a.len().is_power_of_two());
    let h = a.len() / 2;
    assert_eq!(tail_weights.len(), h);
    if !is_boolean(a) || !is_boolean(b) || !is_boolean(c) {
        return cubic_factored(a, b, c, tail_weights, e0, e1);
    }
    let (mut g0, mut g_at1, mut g2) = (F::ZERO, F::ZERO, F::ZERO);
    for i in 0..h {
        let p0 = (a[i].lo & b[i].lo) ^ c[i].lo;
        let p1 = (a[i + h].lo & b[i + h].lo) ^ c[i + h].lo;
        let p2 = (a[i].lo ^ a[i + h].lo) & (b[i].lo ^ b[i + h].lo);
        let w = tail_weights[i];
        g0 += select_bit(w, p0);
        g_at1 += select_bit(w, p1);
        g2 += select_bit(w, p2);
    }
    let g1 = g_at1 + g0 + g2;
    [e0 * g0, e0 * g1 + e1 * g0, e0 * g2 + e1 * g1, e1 * g2]
}

pub(crate) fn eval(c: [F; 4], r: F) -> F {
    c[0] + r * (c[1] + r * (c[2] + r * c[3]))
}

/// Coefficients of sum_y E(X,y)(A(X,y)B(X,y)+C(X,y)).
/// Flock's carry-less product kernels defer four output reductions per pair
/// to four reductions for the entire round.
#[cfg(test)]
pub(crate) fn cubic(a: &[F], b: &[F], c: &[F], e: &[F]) -> [F; 4] {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    assert_eq!(a.len(), e.len());
    assert!(a.len() >= 2 && a.len().is_power_of_two());
    let h = a.len() / 2;
    let mut sums = [F256Unreduced::ZERO; 4];
    for i in 0..h {
        let (a0, a1) = (a[i], a[i] + a[i + h]);
        let (b0, b1) = (b[i], b[i] + b[i + h]);
        let (c0, c1) = (c[i], c[i] + c[i + h]);
        let (e0, e1) = (e[i], e[i] + e[i + h]);
        let p0 = a0 * b0 + c0;
        let p1 = (a0.mul_unreduced(b1) ^ a1.mul_unreduced(b0)).reduce() + c1;
        let p2 = a1 * b1;
        sums[0] ^= e0.mul_unreduced(p0);
        sums[1] ^= e0.mul_unreduced(p1) ^ e1.mul_unreduced(p0);
        sums[2] ^= e0.mul_unreduced(p2) ^ e1.mul_unreduced(p1);
        sums[3] ^= e1.mul_unreduced(p2);
    }
    sums.map(|s| s.reduce())
}

/// Cubic message when E(X,y) = (e0 + e1*X) * tail_weights[y].
///
/// Equality polynomials have this factorization even after fixing a prefix.
/// Accumulate the quadratic at 0, 1 and infinity, using three ordinary and
/// three deferred products per pair. Factor the current equality coordinate
/// back in only once after the scan. This avoids inversions, including when
/// a challenge or the accumulated prefix equality is zero.
pub(crate) fn cubic_factored(
    a: &[F],
    b: &[F],
    c: &[F],
    tail_weights: &[F],
    e0: F,
    e1: F,
) -> [F; 4] {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    assert!(a.len() >= 2 && a.len().is_power_of_two());
    let h = a.len() / 2;
    assert_eq!(tail_weights.len(), h);
    let mut sums = [F256Unreduced::ZERO; 3];
    for i in 0..h {
        let p0 = a[i] * b[i] + c[i];
        let p_at1 = a[i + h] * b[i + h] + c[i + h];
        let p2 = (a[i] + a[i + h]) * (b[i] + b[i + h]);
        let w = tail_weights[i];
        sums[0] ^= w.mul_unreduced(p0);
        sums[1] ^= w.mul_unreduced(p_at1);
        sums[2] ^= w.mul_unreduced(p2);
    }
    let [g0, g_at1, g2] = sums.map(|s| s.reduce());
    let g1 = g_at1 + g0 + g2;
    [e0 * g0, e0 * g1 + e1 * g0, e0 * g2 + e1 * g1, e1 * g2]
}

/// Fold one coordinate and accumulate the following round's cubic in the same
/// scan. This adapts the leader's fused fold/lookahead strategy without changing
/// any transcript message. `next_tail` and `(e0,e1)` belong to the next round.
///
/// Each iteration loads the same offset of all four input quarters, then writes
/// that offset of the two output halves. Those slots have already been read;
/// no later iteration reads a written slot. The next message uses these fresh
/// scalar values directly, avoiding another pass over the folded arrays.
#[cfg(test)]
pub(crate) fn fold_and_next(
    a: &mut Vec<F>,
    b: &mut Vec<F>,
    c: &mut Vec<F>,
    r: F,
    next_tail: &[F],
    e0: F,
    e1: F,
) -> [F; 4] {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    assert!(a.len() >= 4 && a.len().is_power_of_two());
    let q = a.len() / 4;
    assert_eq!(next_tail.len(), q);
    let mut sums = [F256Unreduced::ZERO; 3];
    for i in 0..q {
        let a0 = a[i] + r * (a[i] + a[i + 2 * q]);
        let a1 = a[i + q] + r * (a[i + q] + a[i + 3 * q]);
        let b0 = b[i] + r * (b[i] + b[i + 2 * q]);
        let b1 = b[i + q] + r * (b[i + q] + b[i + 3 * q]);
        let c0 = c[i] + r * (c[i] + c[i + 2 * q]);
        let c1 = c[i + q] + r * (c[i + q] + c[i + 3 * q]);
        a[i] = a0;
        a[i + q] = a1;
        b[i] = b0;
        b[i + q] = b1;
        c[i] = c0;
        c[i + q] = c1;
        let p0 = a0 * b0 + c0;
        let p1 = a1 * b1 + c1;
        let p2 = (a0 + a1) * (b0 + b1);
        let w = next_tail[i];
        sums[0] ^= w.mul_unreduced(p0);
        sums[1] ^= w.mul_unreduced(p1);
        sums[2] ^= w.mul_unreduced(p2);
    }
    a.truncate(2 * q);
    b.truncate(2 * q);
    c.truncate(2 * q);
    let [g0, g_at1, g2] = sums.map(|v| v.reduce());
    let g1 = g_at1 + g0 + g2;
    [e0 * g0, e0 * g1 + e1 * g0, e0 * g2 + e1 * g1, e1 * g2]
}

/// q(X)=a+b(X²+X)+c(X³+X), so q(0)+q(1)=0.
pub(crate) fn mask_eval(mask: &[F], r: F) -> F {
    mask[0] + r * (mask[1] + mask[2] + r * (mask[1] + r * mask[2]))
}

pub(crate) fn mask_kernel(r: &[F]) -> Vec<F> {
    let mut k = vec![F::ZERO; 3 * r.len()];
    let mut suffix = F::ONE;
    for i in (0..r.len()).rev() {
        let x = r[i];
        k[3 * i] = suffix;
        k[3 * i + 1] = suffix * (x * x + x);
        k[3 * i + 2] = suffix * (x * x * x + x);
        suffix *= x;
    }
    k
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fused_fold_and_next_matches_separate_scans() {
        let mut seed = 0x92fa375de011c8b4u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for log in 2..=10 {
            let n = 1 << log;
            let data: Vec<Vec<F>> = (0..3)
                .map(|_| (0..n).map(|_| F::new(next(), next())).collect())
                .collect();
            let tail: Vec<_> = (0..n / 4).map(|_| F::new(next(), next())).collect();
            for r in [F::ZERO, F::ONE, F::new(23, 41)] {
                for (e0, e1) in [
                    (F::ZERO, F::ZERO),
                    (F::ZERO, F::ONE),
                    (F::ONE, F::ONE),
                    (F::new(31, 37), F::new(47, 53)),
                ] {
                    let [mut a, mut b, mut c]: [Vec<F>; 3] = data.clone().try_into().unwrap();
                    let mut expected = data.clone();
                    for v in &mut expected {
                        fold(v, r);
                    }
                    let msg = fold_and_next(&mut a, &mut b, &mut c, r, &tail, e0, e1);
                    assert_eq!(
                        msg,
                        cubic_factored(&expected[0], &expected[1], &expected[2], &tail, e0, e1)
                    );
                    assert_eq!([a, b, c].as_slice(), expected.as_slice());
                }
            }
        }
    }

    #[test]
    #[ignore = "manual performance measurement"]
    fn bench_fused_fold_and_next() {
        use std::{hint::black_box, time::Instant};
        let n = 1 << 16;
        let data: Vec<Vec<F>> = (0..3)
            .map(|k| {
                (0..n)
                    .map(|i| F::new(i as u64 * 71 + k * 19, i as u64 + k))
                    .collect()
            })
            .collect();
        let tail = weights(&vec![F::new(137, 29); 14]);
        let (r, e0, e1) = (F::new(23, 71), F::new(97, 13), F::new(43, 11));
        let mut elapsed = [std::time::Duration::ZERO; 2];
        for (mode, time) in elapsed.iter_mut().enumerate() {
            let start = Instant::now();
            for _ in 0..100 {
                let [mut a, mut b, mut c]: [Vec<F>; 3] = data.clone().try_into().unwrap();
                let message = if mode == 0 {
                    fold(&mut a, r);
                    fold(&mut b, r);
                    fold(&mut c, r);
                    cubic_factored(&a, &b, &c, &tail, e0, e1)
                } else {
                    fold_and_next(&mut a, &mut b, &mut c, r, &tail, e0, e1)
                };
                black_box(message);
                black_box((&a, &b, &c));
            }
            *time = start.elapsed();
        }
        println!(
            "fold/next n={n}, 100 rounds including equal clone costs: separate={:?}, fused={:?}, speedup={:.3}",
            elapsed[0],
            elapsed[1],
            elapsed[0].as_secs_f64() / elapsed[1].as_secs_f64()
        );
    }

    #[test]
    fn equality_weights_and_suffixes_match_direct_products() {
        let point = [
            F::ZERO,
            F::ONE,
            F::new(17, 19),
            F::new(41, 53),
            F::ZERO,
            F::ONE,
        ];
        let mut table = weights(&point);
        for skip in 0..=point.len() {
            let r = &point[skip..];
            for (i, &v) in table.iter().enumerate() {
                let direct = r.iter().enumerate().fold(F::ONE, |p, (j, &x)| {
                    p * if (i >> (r.len() - 1 - j)) & 1 == 0 {
                        F::ONE + x
                    } else {
                        x
                    }
                });
                assert_eq!(v, direct, "skip={skip} i={i}");
            }
            assert_eq!(table, weights(r));
            if skip < point.len() {
                advance_tail(&mut table);
            }
        }
    }

    #[test]
    fn boolean_first_round_handles_valid_invalid_and_nonboolean_tables() {
        let mut seed = 0x95c2a130e470bd61u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for log in 1..=9 {
            let n = 1 << log;
            let mut data: Vec<Vec<F>> = (0..3)
                .map(|_| (0..n).map(|_| F::new(next() & 1, 0)).collect())
                .collect();
            let tail = weights(&vec![F::new(71, 97); log - 1]);
            for (e0, e1) in [
                (F::ZERO, F::ZERO),
                (F::ZERO, F::ONE),
                (F::ONE, F::ONE),
                (F::new(3, 7), F::new(11, 13)),
            ] {
                // Random c means invalid rows are deliberately included.
                assert_eq!(
                    cubic_first(&data[0], &data[1], &data[2], &tail, e0, e1),
                    cubic_factored(&data[0], &data[1], &data[2], &tail, e0, e1)
                );
            }
            for r in [F::ZERO, F::ONE, F::new(137, 139)] {
                let mut actual = data[0].clone();
                let mut expected = actual.clone();
                fold_first(&mut actual, r);
                fold(&mut expected, r);
                assert_eq!(actual, expected);
            }
            for i in 0..n {
                data[2][i] = data[0][i] * data[1][i];
            }
            assert_eq!(
                cubic_first(&data[0], &data[1], &data[2], &tail, F::ONE, F::ONE),
                cubic_factored(&data[0], &data[1], &data[2], &tail, F::ONE, F::ONE)
            );
            data[0][0] = F::new(2, 3);
            assert_eq!(
                cubic_first(&data[0], &data[1], &data[2], &tail, F::ONE, F::ONE),
                cubic_factored(&data[0], &data[1], &data[2], &tail, F::ONE, F::ONE)
            );
            let mut actual = data[0].clone();
            let mut expected = actual.clone();
            fold_first(&mut actual, F::new(23, 29));
            fold(&mut expected, F::new(23, 29));
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn cubic_matches_direct_evaluation() {
        let data: Vec<Vec<F>> = (0..4)
            .map(|k| (0..16).map(|i| F::new(i * 71 + k * 19, i + k)).collect())
            .collect();
        let coeff = cubic(&data[0], &data[1], &data[2], &data[3]);
        for r in [F::ZERO, F::ONE, F::new(12345, 6789)] {
            let mut d = data.clone();
            for v in &mut d {
                fold(v, r);
            }
            let direct = (0..8).fold(F::ZERO, |s, i| s + d[3][i] * (d[0][i] * d[1][i] + d[2][i]));
            assert_eq!(eval(coeff, r), direct);
        }
    }
    #[test]
    fn factored_cubic_matches_general_with_degenerate_factors() {
        let mut seed = 0x1234_5678_9abc_def0u64;
        let mut random = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let lo = seed;
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            F::new(lo, seed)
        };
        for log in 1..=9 {
            let n = 1 << log;
            let data: Vec<Vec<F>> = (0..3).map(|_| (0..n).map(|_| random()).collect()).collect();
            let tail: Vec<_> = (0..n / 2).map(|_| random()).collect();
            for (e0, e1) in [
                (F::ZERO, F::ZERO),
                (F::ZERO, F::ONE),
                (F::ONE, F::ONE),
                (F::ONE, F::ZERO),
                (random(), random()),
            ] {
                let eq: Vec<_> = tail
                    .iter()
                    .map(|&w| e0 * w)
                    .chain(tail.iter().map(|&w| (e0 + e1) * w))
                    .collect();
                assert_eq!(
                    cubic_factored(&data[0], &data[1], &data[2], &tail, e0, e1),
                    cubic(&data[0], &data[1], &data[2], &eq)
                );
            }
        }
    }

    /// Isolated message-kernel timing; excludes weight construction and folding.
    #[test]
    #[ignore = "manual performance measurement"]
    fn bench_factored_cubic() {
        use std::{hint::black_box, time::Instant};
        let n = 1 << 16;
        let data: Vec<Vec<F>> = (0..3)
            .map(|k| {
                (0..n)
                    .map(|i| F::new(i as u64 * 71 + k * 19, i as u64 + k))
                    .collect()
            })
            .collect();
        let tail = weights(&vec![F::new(137, 29); 15]);
        let (e0, e1) = (F::new(23, 71), F::new(97, 13));
        let eq: Vec<_> = tail
            .iter()
            .map(|&w| e0 * w)
            .chain(tail.iter().map(|&w| (e0 + e1) * w))
            .collect();
        assert_eq!(
            cubic_factored(&data[0], &data[1], &data[2], &tail, e0, e1),
            cubic(&data[0], &data[1], &data[2], &eq)
        );
        let rounds = 100;
        let start = Instant::now();
        for _ in 0..rounds {
            black_box(cubic(black_box(&data[0]), &data[1], &data[2], &eq));
        }
        let general = start.elapsed();
        let start = Instant::now();
        for _ in 0..rounds {
            black_box(cubic_factored(
                black_box(&data[0]),
                &data[1],
                &data[2],
                &tail,
                e0,
                e1,
            ));
        }
        let factored = start.elapsed();
        println!(
            "cubic n={n}, {rounds} rounds: general={general:?}, factored={factored:?}, speedup={:.3}",
            general.as_secs_f64() / factored.as_secs_f64()
        );
    }

    #[test]
    fn mask_is_zero_sum_and_kernel_matches_carry() {
        let masks: Vec<_> = (0..12).map(|i| F::new(11 + i * 79, i)).collect();
        let mut total = F::ZERO;
        for i in 0..16 {
            let r: Vec<_> = (0..4).map(|j| F::new((i >> (3 - j)) & 1, 0)).collect();
            total += mask_kernel(&r)
                .iter()
                .zip(&masks)
                .fold(F::ZERO, |s, (&a, &b)| s + a * b);
        }
        assert_eq!(total, F::ZERO);
        let r: Vec<_> = (0..4).map(|i| F::new(42 + i, 2 * i)).collect();
        let carry = r.iter().enumerate().fold(F::ZERO, |s, (i, &x)| {
            s * x + mask_eval(&masks[3 * i..3 * i + 3], x)
        });
        let dot = mask_kernel(&r)
            .iter()
            .zip(&masks)
            .fold(F::ZERO, |s, (&a, &b)| s + a * b);
        assert_eq!(carry, dot);
    }
}
