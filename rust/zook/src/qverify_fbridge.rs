//! qverify_fbridge: from the qopen stand-in's level-0 kernel (eq tables + the 128 images `Lambda(beta_b)`) to the factored verifier's
//! public data (`LinkSpec`: cell points and the coefficient form `lam_k` of INTERFACES 3.1). In the integrated flow the front end
//! verifier derives the points and `lam_k` directly from the transcript (3.1); the two conversions here exist only because the stand-in
//! was generated in the other form: the point is read back from the eq tables, `lam_k` solves `Lambda(beta_b) = sum_k lam_k Frob^-k(beta_b)`.
use crate::qopen_fold::{L0Claim, L0Kernel};
use crate::qopen_params::OpenShape;
use crate::qverify_code::{F, beta};
use crate::qverify_factored::{LinkClaim, LinkSpec};
use crate::qverify_fold::frob_inv;

/// coordinates `x_t` of an LSB-first eq table `e[b] = prod_j (b_j ? x_j : 1 + x_j)`: `x_t = e[2^t] / (e[0] + e[2^t])`.
fn coords_from_eq(e: &[F]) -> Vec<F> {
    let bits = e.len().trailing_zeros() as usize;
    assert_eq!(e.len(), 1 << bits);
    (0..bits).map(|t| e[1 << t] * (e[0] + e[1 << t]).inv()).collect()
}

/// Solve `sum_k lam_k Frob^-k(beta_b) = images[b]` for all 128 `b` (Gaussian elimination over GF(2^128)).
pub fn coeffs_from_images(images: &[F]) -> Vec<F> {
    assert_eq!(images.len(), 128);
    let mut a: Vec<Vec<F>> = (0..128).map(|b| { let mut row: Vec<F> = (0..128).map(|k| frob_inv(beta(b), k)).collect(); row.push(images[b]); row }).collect();
    for col in 0..128 {
        let piv = (col..128).find(|&r| !a[r][col].is_zero()).expect("Moore matrix is invertible");
        a.swap(col, piv);
        let inv = a[col][col].inv();
        for j in col..129 { a[col][j] = a[col][j] * inv; }
        for r in 0..128 {
            if r != col && !a[r][col].is_zero() {
                let f = a[r][col];
                for j in col..129 { let t = f * a[col][j]; a[r][j] += t; }
            }
        }
    }
    (0..128).map(|r| a[r][128]).collect()
}

fn claim(cl: &L0Claim, sh: &OpenShape) -> (LinkClaim, usize) {
    let mut x = coords_from_eq(&cl.eq_lane);
    x.extend(coords_from_eq(&cl.eq_chi));
    x.extend(coords_from_eq(&cl.eq_i));
    // eq_k holds only the first `nsub` entries of the table over the sub-instance bits
    let nsub = sh.geom.nsub;
    let k_bits = if nsub == 1 { 0 } else { (usize::BITS - (nsub - 1).leading_zeros()) as usize };
    match (nsub, k_bits) {
        (1, 0) => {}
        (3, 2) => {
            // p = (1+x0)(1+x1), q = x0 (1+x1), r = (1+x0) x1:  1 + x1 = p + q, x0 = q / (p + q)
            let (p, q) = (cl.eq_k[0], cl.eq_k[1]);
            let s = p + q;
            x.push(q * s.inv());
            x.push(F::ONE + s);
        }
        _ => panic!("unsupported sub-instance count {nsub}"),
    }
    (LinkClaim { x, lam: coeffs_from_images(&cl.lam) }, k_bits)
}

pub fn link_spec_from_qopen(sh: &OpenShape, k: &L0Kernel) -> LinkSpec {
    let mut kb = 0;
    let claims = k.claims.iter().map(|c| { let (lc, b) = claim(c, sh); kb = b; lc }).collect();
    LinkSpec { claims, k_bits: kb, carried: k.carried.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn images_roundtrip_through_the_coefficient_form() {
        let mut s = 7u64;
        let mut nx = || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F { lo: s, hi: s.rotate_left(17) ^ 0x9e37 } };
        let lam: Vec<F> = (0..128).map(|_| nx()).collect();
        // images of Lambda from the coefficient form, then solve back
        let images: Vec<F> = (0..128).map(|b| crate::qverify_factored::lambda_of(&lam, beta(b))).collect();
        assert_eq!(coeffs_from_images(&images), lam);
    }
}
