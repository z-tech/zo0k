//! Experimental masking reduction for the existing packed zerocheck.
//!
//! This is NOT a standalone ZK argument: the mask coefficients must be hidden,
//! committed before this reduction, and linked to the final opening. The output
//! of `reduce` is a deferred equation, not acceptance. Optimized raw tables and
//! all their univariate-skip/skip-C/cascade kernels are retained.
use super::multilinear::{
    interpolate_at_z_combined, interpolate_at_z_on_lambda, lagrange_weights_lambda_naive,
    lagrange_weights_naive,
};
use super::univariate_skip_optimized::{medium_challenges_ghash, small_challenges_ghash};
use super::{K_SKIP, PaddingSpec, ZerocheckClaim, ZerocheckProof};
use crate::{challenger::Challenger, field::F128 as F};

/// Private, one-use coefficients. Caller must sample every element independently
/// uniformly and commit them before any zerocheck challenge. No serialization.
#[derive(Clone)]
pub struct Mask {
    /// Evaluations on Lambda of the polynomial divisible by Z_S, degree <2 ell.
    pub combined: Vec<F>,
    /// Evaluations on Lambda of the independent C mask, degree <ell.
    pub c: Vec<F>,
    /// q_i(X)=a_i(X+t_i)+b_i X(X+1); weighted Boolean sum is zero.
    pub rounds: Vec<[F; 2]>,
    pub terminal: [F; 2],
}
impl Mask {
    /// Number of independently sampled committed cells used by this reduction.
    pub fn coefficient_count(m: usize) -> Result<usize, String> {
        if m < K_SKIP + 7 {
            return Err("zerocheck dimension below supported minimum".into());
        }
        Ok((2 << K_SKIP) + 2 * (m - K_SKIP) + 2)
    }
    /// Commitment payload order used by all public linear kernels.
    pub fn coefficients(&self) -> Vec<F> {
        self.combined
            .iter()
            .chain(&self.c)
            .copied()
            .chain(self.rounds.iter().flatten().copied())
            .chain(self.terminal)
            .collect()
    }
    pub fn from_coefficients(m: usize, values: &[F]) -> Result<Self, String> {
        if m < K_SKIP + 7 {
            return Err("zerocheck dimension below supported minimum".into());
        }
        let ell = 1 << K_SKIP;
        let n = m - K_SKIP;
        if values.len() != 2 * ell + 2 * n + 2 {
            return Err("mask coefficient length".into());
        }
        Ok(Self {
            combined: values[..ell].to_vec(),
            c: values[ell..2 * ell].to_vec(),
            rounds: values[2 * ell..2 * ell + 2 * n]
                .chunks_exact(2)
                .map(|v| [v[0], v[1]])
                .collect(),
            terminal: [values[2 * ell + 2 * n], values[2 * ell + 2 * n + 1]],
        })
    }
    pub fn c_at(&self, z: F) -> F {
        interpolate_at_z_on_lambda(&self.c, K_SKIP, z)
    }
    pub fn initial(&self, z: F) -> F {
        self.c_at(z) + interpolate_at_z_combined(&self.combined, K_SKIP, z)
    }
    pub fn final_mask(&self, z: F, t: &[F], rho: &[F]) -> F {
        assert_eq!(t.len(), self.rounds.len());
        assert_eq!(rho.len(), t.len());
        self.rounds
            .iter()
            .zip(t)
            .zip(rho)
            .fold(self.initial(z), |v, ((&[a, b], &t), &x)| {
                v + a * (x + t) + b * x * (x + F::ONE)
            })
    }
}
fn rest_constants() -> Vec<F> {
    small_challenges_ghash()
        .iter()
        .chain(medium_challenges_ghash().iter())
        .copied()
        .collect()
}
fn outer_challenges<C: Challenger>(c: &mut C, n: usize) -> Vec<F> {
    // The original weighted verifier divides by 1+t. Reject that exceptional
    // scalar publicly rather than relying on inv(0) or a hidden assumption.
    (0..n)
        .map(|_| {
            loop {
                let x = c.sample_f128();
                if x != F::ONE {
                    break x;
                }
            }
        })
        .collect()
}
struct Adapter<'a, C> {
    inner: &'a mut C,
    mask: &'a Mask,
    vectors: usize,
    slices: Vec<Vec<F>>,
    scalars: Vec<F>,
    t: Vec<F>,
    z: Option<F>,
    carry: F,
    rhos: Vec<F>,
}
impl<C: Challenger> Challenger for Adapter<'_, C> {
    fn observe_label(&mut self, label: &[u8]) {
        assert_eq!(label, b"flock-zerocheck-v0");
        self.inner.observe_label(b"flock-zk-zerocheck-v1");
    }
    fn observe_bytes(&mut self, b: &[u8]) {
        self.inner.observe_bytes(b)
    }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F> {
        let v = if self.vectors == 0 {
            self.inner.sample_f128_vec(n)
        } else {
            assert_eq!(self.vectors, 1);
            outer_challenges(self.inner, n)
        };
        if self.vectors == 1 {
            self.t = rest_constants();
            self.t.extend_from_slice(&v);
        }
        self.vectors += 1;
        v
    }
    fn observe_f128_slice(&mut self, v: &[F]) {
        let masked = match self.slices.len() {
            0 => v
                .iter()
                .zip(&self.mask.combined)
                .zip(&self.mask.c)
                .map(|((&x, &a), &b)| x + a + b)
                .collect::<Vec<_>>(),
            1 => v.iter().zip(&self.mask.c).map(|(&x, &b)| x + b).collect(),
            _ => panic!("unexpected zerocheck vector"),
        };
        assert_eq!(v.len(), 1 << K_SKIP);
        self.inner.observe_f128_slice(&masked);
        self.slices.push(masked);
    }
    fn observe_f128(&mut self, v: F) {
        let i = self.scalars.len();
        let n = self.mask.rounds.len();
        let y = if i < 2 * n {
            let j = i / 2;
            let [a, b] = self.mask.rounds[j];
            v + if i % 2 == 0 {
                self.carry + a * (F::ONE + self.t[j])
            } else {
                b
            }
        } else {
            assert!(i < 2 * n + 2);
            v + self.mask.terminal[i - 2 * n]
        };
        self.inner.observe_f128(y);
        self.scalars.push(y);
    }
    fn sample_f128(&mut self) -> F {
        let x = self.inner.sample_f128();
        if self.z.is_none() {
            assert_eq!(self.slices.len(), 2);
            self.z = Some(x);
            self.carry = self.mask.initial(x);
        } else {
            let i = self.rhos.len();
            assert_eq!(self.scalars.len(), 2 * (i + 1));
            let [a, b] = self.mask.rounds[i];
            self.carry += a * (x + self.t[i]) + b * x * (x + F::ONE);
            self.rhos.push(x);
        }
        x
    }
}

/// Prover-private output contains raw evaluations needed by optimized downstream
/// reductions. Never serialize it or append those values to the public transcript.
pub struct PrivateClaim {
    pub raw: ZerocheckClaim,
    pub terminal_mask: F,
    /// Native C tensor statistics for downstream reuse. This is witness data,
    /// not a public message; mask its canonical vector before transcript use.
    pub captured_c: Option<super::CapturedSHatVC>,
}

/// Run native packed kernels with masked observations *before* Fiat–Shamir
/// challenges. The mask commitment must already have entered `challenger`.
pub fn prove<C: Challenger>(
    a: &[u8],
    b: &[u8],
    c: &[u8],
    m: usize,
    padding: &PaddingSpec,
    mask: &Mask,
    challenger: &mut C,
) -> Result<(ZerocheckProof, PrivateClaim), String> {
    prove_inner(a, b, c, m, padding, mask, false, challenger)
}

/// Preserve the native fused round-one C capture, allowing downstream ring
/// switching to reuse its 128-element statistic without rereading the witness.
/// All captured values remain private and the public proof is identical to
/// `prove` for the same initial challenger and mask.
pub fn prove_capture<C: Challenger>(
    a: &[u8],
    b: &[u8],
    c: &[u8],
    m: usize,
    padding: &PaddingSpec,
    mask: &Mask,
    challenger: &mut C,
) -> Result<(ZerocheckProof, PrivateClaim), String> {
    prove_inner(a, b, c, m, padding, mask, true, challenger)
}

#[allow(clippy::too_many_arguments)]
fn prove_inner<C: Challenger>(
    a: &[u8],
    b: &[u8],
    c: &[u8],
    m: usize,
    padding: &PaddingSpec,
    mask: &Mask,
    capture: bool,
    challenger: &mut C,
) -> Result<(ZerocheckProof, PrivateClaim), String> {
    if m < K_SKIP + 7
        || mask.rounds.len() != m - K_SKIP
        || mask.c.len() != 1 << K_SKIP
        || mask.combined.len() != 1 << K_SKIP
    {
        return Err("mask shape".into());
    }
    let bytes = 1usize.checked_shl(m as u32).ok_or("dimension overflow")? / 8;
    if a.len() != bytes || b.len() != bytes || c.len() != bytes {
        return Err("packed table length".into());
    }
    let mut adapter = Adapter {
        inner: challenger,
        mask,
        vectors: 0,
        slices: vec![],
        scalars: vec![],
        t: vec![],
        z: None,
        carry: F::ZERO,
        rhos: vec![],
    };
    let (mut p, raw, captured_c) = if capture {
        let (p, raw, captured) =
            super::prove_packed_padded_capture_s_hat_v_c(a, b, c, m, padding, &mut adapter);
        (p, raw, Some(captured))
    } else {
        let (p, raw) = super::prove_packed_padded(a, b, c, m, padding, &mut adapter);
        (p, raw, None)
    };
    let n = m - K_SKIP;
    assert_eq!(adapter.scalars.len(), 2 * n + 2);
    assert_eq!(adapter.rhos.len(), n);
    p.round1_ab = adapter.slices[0].clone();
    p.round1_c = adapter.slices[1].clone();
    p.multilinear_rounds = adapter.scalars[..2 * n]
        .chunks_exact(2)
        .map(|v| (v[0], v[1]))
        .collect();
    p.final_a_eval = adapter.scalars[2 * n];
    p.final_b_eval = adapter.scalars[2 * n + 1];
    p.final_c_eval += mask.c_at(raw.z);
    Ok((
        p,
        PrivateClaim {
            raw,
            terminal_mask: adapter.carry,
            captured_c,
        },
    ))
}

/// PUBLIC deferred claim. It is unsound to accept a proof just because reduction
/// succeeds. The independent hiding PCS must certify the mask/evaluation links
/// and the terminal equation documented by `terminal_residual`.
pub struct DeferredClaim {
    pub z: F,
    pub rhos: Vec<F>,
    pub eq_rest: Vec<F>,
    pub masked_a: F,
    pub masked_b: F,
    pub masked_c: F,
    pub running: F,
}
impl DeferredClaim {
    /// Kernel in `Mask::coefficients` order for the final additive mask.
    pub fn final_mask_kernel(&self) -> Vec<F> {
        let ell = 1 << K_SKIP;
        let mut kernel = lagrange_weights_naive(K_SKIP + 1, self.z)[ell..].to_vec();
        kernel.extend(lagrange_weights_lambda_naive(K_SKIP, self.z));
        for (&t, &r) in self.eq_rest.iter().zip(&self.rhos) {
            kernel.extend([r + t, r * (r + F::ONE)]);
        }
        kernel.extend([F::ZERO, F::ZERO]);
        kernel
    }
    /// Linear form for C's pad, using the same commitment payload order.
    pub fn c_mask_kernel(&self) -> Vec<F> {
        let ell = 1 << K_SKIP;
        let mut kernel = vec![F::ZERO; ell];
        kernel.extend(lagrange_weights_lambda_naive(K_SKIP, self.z));
        kernel.resize(2 * ell + 2 * self.rhos.len() + 2, F::ZERO);
        kernel
    }
    /// Kernel for the deferred terminal equation. Append one auxiliary cell
    /// `pi = r_a*r_b` after `Mask::coefficients`, and certify that product
    /// independently. Its inner product must equal `terminal_target()`.
    pub fn terminal_linear_kernel(&self) -> Vec<F> {
        let mut kernel = self.final_mask_kernel();
        let n = kernel.len();
        kernel[n - 2] = self.masked_b;
        kernel[n - 1] = self.masked_a;
        kernel.push(F::ONE);
        kernel
    }
    pub fn terminal_target(&self) -> F {
        self.running + self.masked_a * self.masked_b
    }
    /// Honest result is zero. r_a*r_b must itself be certified; public masked
    /// A/B values make this linear in the hidden masks and their product.
    pub fn terminal_residual(&self, mask: &Mask) -> F {
        let [ra, rb] = mask.terminal;
        self.running
            + (self.masked_a + ra) * (self.masked_b + rb)
            + mask.final_mask(self.z, &self.eq_rest, &self.rhos)
    }
}
/// Replay public masked messages, leaving binding and product checks deferred.
pub fn reduce<C: Challenger>(
    m: usize,
    p: &ZerocheckProof,
    c: &mut C,
) -> Result<DeferredClaim, String> {
    if m < K_SKIP + 7
        || p.round1_ab.len() != 1 << K_SKIP
        || p.round1_c.len() != 1 << K_SKIP
        || p.multilinear_rounds.len() != m - K_SKIP
    {
        return Err("proof shape".into());
    }
    c.observe_label(b"flock-zk-zerocheck-v1");
    let _ = c.sample_f128_vec(K_SKIP);
    let mut t = rest_constants();
    t.extend(outer_challenges(c, m - K_SKIP - 7));
    c.observe_f128_slice(&p.round1_ab);
    c.observe_f128_slice(&p.round1_c);
    let z = c.sample_f128();
    let cc = interpolate_at_z_on_lambda(&p.round1_c, K_SKIP, z);
    if cc != p.final_c_eval {
        return Err("C mask evaluation mismatch".into());
    }
    let comb: Vec<_> = p
        .round1_ab
        .iter()
        .zip(&p.round1_c)
        .map(|(&x, &y)| x + y)
        .collect();
    let mut running = interpolate_at_z_combined(&comb, K_SKIP, z) + cc;
    let mut rhos = Vec::new();
    for (&eq, &(g1, gi)) in t.iter().zip(&p.multilinear_rounds) {
        if eq == F::ONE {
            return Err("exceptional fixed equality coordinate".into());
        }
        let g0 = (running + eq * g1) * (F::ONE + eq).inv();
        c.observe_f128(g1);
        c.observe_f128(gi);
        let x = c.sample_f128();
        rhos.push(x);
        running = g0 * (F::ONE + x) + g1 * x + gi * x * (F::ONE + x);
    }
    c.observe_f128(p.final_a_eval);
    c.observe_f128(p.final_b_eval);
    Ok(DeferredClaim {
        z,
        rhos,
        eq_rest: t,
        masked_a: p.final_a_eval,
        masked_b: p.final_b_eval,
        masked_c: cc,
        running,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::challenger::FsChallenger;
    fn f(i: u64) -> F {
        F::new(i.wrapping_mul(0x9e3779b97f4a7c15), i ^ 0x12345678)
    }
    #[test]
    fn native_packed_kernels_masked_transcript_and_terminal_identity() {
        let m = 13;
        let n = 1usize << m;
        let a: Vec<_> = (0..n / 8).map(|i| (i * 19 + 71) as u8).collect();
        let b: Vec<_> = (0..n / 8).map(|i| (i * 113 + 9) as u8).collect();
        let c: Vec<_> = a.iter().zip(&b).map(|(&a, &b)| a & b).collect();
        let mask = Mask::from_coefficients(
            m,
            &(0..(128 + 2 * (m - 6) + 2))
                .map(|i| f(i as u64 + 1))
                .collect::<Vec<_>>(),
        )
        .unwrap();
        let mut pc = FsChallenger::new(b"zk-mask-test");
        let mut vc = FsChallenger::new(b"zk-mask-test");
        let (p, private) = prove(&a, &b, &c, m, &PaddingSpec::dense(m), &mask, &mut pc).unwrap();
        let claim = reduce(m, &p, &mut vc).unwrap();
        assert_eq!(claim.terminal_residual(&mask), F::ZERO);
        assert_eq!(claim.masked_a, private.raw.a_eval + mask.terminal[0]);
        assert_eq!(claim.masked_b, private.raw.b_eval + mask.terminal[1]);
        assert_eq!(claim.masked_c, private.raw.c_eval + mask.c_at(claim.z));
        assert_eq!(pc.sample_f128(), vc.sample_f128());
        let mut altered = mask.clone();
        altered.terminal[0] += F::ONE;
        assert_ne!(claim.terminal_residual(&altered), F::ZERO);
    }
    #[test]
    fn quadratic_mask_has_zero_weighted_sum() {
        for t in [F::ZERO, F::ONE, f(1)] {
            for x in [F::ZERO, F::ONE, f(2)] {
                let (a, b) = (f(3), f(4));
                let q = |x: F| a * (x + t) + b * x * (x + F::ONE);
                assert_eq!((F::ONE + t) * q(F::ZERO) + t * q(F::ONE), F::ZERO);
                assert_eq!(q(x), a * x + a * t + b * x * x + b * x);
            }
        }
    }
}

/// Expand a SMALL hidden tensor pad to Boolean field cells. This is deliberately
/// not applied to the original packed witness. Commit these cells and certify
/// their Booleanity before using the K-linear transpose linkage below.
pub fn tensor_pad_bits(vertical: &[F]) -> Result<Vec<F>, String> {
    if vertical.len() != 128 {
        return Err("tensor dimension".into());
    }
    Ok(vertical
        .iter()
        .flat_map(|v| {
            (0..128).map(move |j| {
                let b = if j < 64 {
                    (v.lo >> j) & 1
                } else {
                    (v.hi >> (j - 64)) & 1
                };
                F::new(b, 0)
            })
        })
        .collect())
}
/// If b[r,j] are Boolean cells, v[r]=sum_j gamma^j*b[r,j] and
/// transpose(v)[j]=sum_r gamma^r*b[r,j]. Return the K-linear kernel for
/// <vertical_weights,v> + <horizontal_weights,transpose(v)>.
pub fn tensor_pad_kernel(
    vertical_weights: &[F],
    horizontal_weights: &[F],
) -> Result<Vec<F>, String> {
    if vertical_weights.len() != 128 || horizontal_weights.len() != 128 {
        return Err("tensor weight dimension".into());
    }
    let powers: Vec<_> = (0..128)
        .map(|j| {
            if j < 64 {
                F::new(1u64 << j, 0)
            } else {
                F::new(0, 1u64 << (j - 64))
            }
        })
        .collect();
    Ok((0..128)
        .flat_map(|r| {
            let powers = &powers;
            (0..128)
                .map(move |j| vertical_weights[r] * powers[j] + horizontal_weights[j] * powers[r])
        })
        .collect())
}
/// Random-batch Booleanity reduction. With mu fixed after commitment, false
/// b_j^2=b_j can cancel with probability at most 1/|K|. The caller must certify
/// the two linear claims and the square relation first^2=second; this function
/// does not itself verify committed cells.
pub fn bitness_square_claim(bits: &[F], mu: &[F]) -> Result<(F, F), String> {
    if bits.len() != mu.len() {
        return Err("bitness weights".into());
    }
    Ok(bits
        .iter()
        .zip(mu)
        .fold((F::ZERO, F::ZERO), |(a, b), (&x, &m)| {
            (a + m * x, b + (m * m) * x)
        }))
}
#[cfg(test)]
mod tensor_tests {
    use super::*;
    use crate::pcs::ring_switch::tensor_algebra_transpose;
    fn dot(a: &[F], b: &[F]) -> F {
        a.iter().zip(b).fold(F::ZERO, |s, (&a, &b)| s + a * b)
    }
    #[test]
    fn tensor_lift_matches_both_views_and_is_not_k_linear() {
        let v: Vec<_> = (0..128)
            .map(|i| F::new(i * 7907 + 31, i * 12345 + 17))
            .collect();
        let t = tensor_algebra_transpose(&v);
        let scaled: Vec<_> = v.iter().map(|&x| x * F::new(2, 0)).collect();
        assert_ne!(
            tensor_algebra_transpose(&scaled),
            t.iter().map(|&x| x * F::new(2, 0)).collect::<Vec<_>>()
        );
        let a: Vec<_> = (0..128).map(|i| F::new(i * 79 + 1, i * 11 + 2)).collect();
        let b: Vec<_> = (0..128).map(|i| F::new(i * 17 + 9, i * 97 + 41)).collect();
        let bits = tensor_pad_bits(&v).unwrap();
        let kernel = tensor_pad_kernel(&a, &b).unwrap();
        assert_eq!(dot(&kernel, &bits), dot(&a, &v) + dot(&b, &t));
        let mu: Vec<_> = (0..bits.len())
            .map(|i| F::new(i as u64 + 1, i as u64 * 19))
            .collect();
        let (x, y) = bitness_square_claim(&bits, &mu).unwrap();
        assert_eq!(x * x, y);
        let mut bad = bits;
        bad[0] = F::new(2, 0);
        let (x, y) = bitness_square_claim(&bad, &mu).unwrap();
        assert_ne!(x * x, y);
    }
}
