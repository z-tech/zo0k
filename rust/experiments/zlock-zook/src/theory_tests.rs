//! Independent finite-field checks of THEORY.md's algebra, not security proofs.
use crate::flock::F128 as F;
use crate::sumcheck::{eval, mask_eval};
use std::collections::HashSet;

// GF(4) = GF(2)[x]/(x²+x+1), used to enumerate every mask and challenge.
fn mul(mut a: u8, mut b: u8) -> u8 {
    let mut out = 0;
    for _ in 0..2 {
        if b & 1 != 0 {
            out ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a & 4 != 0 {
            a ^= 7;
        }
    }
    out
}
fn q(coeff: &[u8], x: u8) -> u8 {
    let x2 = mul(x, x);
    coeff[0] ^ mul(coeff[1], x2 ^ x) ^ mul(coeff[2], mul(x2, x) ^ x)
}
fn mask(coeff: &[u8; 6], x: u8, y: u8) -> u8 {
    mul(q(&coeff[..3], x), y) ^ q(&coeff[3..], y)
}

#[test]
fn exhaustive_two_round_mask_and_simulator_bijection() {
    for r in 0..4 {
        let mut views = HashSet::new();
        for bits in 0..4096u32 {
            let c: [u8; 6] = std::array::from_fn(|i| ((bits >> (2 * i)) & 3) as u8);
            let total = mask(&c, 0, 0) ^ mask(&c, 0, 1) ^ mask(&c, 1, 0) ^ mask(&c, 1, 1);
            assert_eq!(total, 0);
            let carry = q(&c[..3], r);
            for x in 0..4 {
                assert_eq!(mask(&c, x, 0) ^ mask(&c, x, 1), q(&c[..3], x));
                assert_eq!(mask(&c, r, x), mul(carry, x) ^ q(&c[3..], x));
            }
            // The linear coefficients are determined by each round's claim.
            // These are the complete cubic coefficients, not just the seed.
            let view = [
                c[0],
                c[1] ^ c[2],
                c[1],
                c[2],
                c[3],
                carry ^ c[4] ^ c[5],
                c[4],
                c[5],
            ];
            assert!(views.insert(view));
        }
        assert_eq!(views.len(), 4096);
    }
}

#[test]
fn every_masked_cubic_view_has_unique_real_field_mask() {
    let raw = [
        F::new(19, 8),
        F::new(23, 11),
        F::new(29, 17),
        F::new(31, 19),
    ];
    let carry = F::new(37, 23);
    let running = raw[1] + raw[2] + raw[3] + carry;
    // Any desired constant/quadratic/cubic coefficients determine a unique
    // mask, including special field elements and full-width coordinates.
    for v in [F::ZERO, F::ONE, F::new(u64::MAX, u64::MAX)] {
        let desired = [v, v + F::ONE, v + F::new(91, 82)];
        let coeff = [
            desired[0] + raw[0],
            desired[1] + raw[2],
            desired[2] + raw[3],
        ];
        let masked = [
            desired[0],
            running + desired[1] + desired[2],
            desired[1],
            desired[2],
        ];
        for x in [F::ZERO, F::ONE, F::new(0, 1), F::new(333, 444)] {
            assert_eq!(
                eval(masked, x),
                eval(raw, x) + carry * x + mask_eval(&coeff, x)
            );
        }
    }
}

#[test]
fn exhaustive_hidden_terminal_link_error_and_pad_privacy() {
    // Enumerate every choice of four link challenges and the terminal one.
    // For each nonzero evaluation residual, or terminal residual, accept
    // at most 1/q of challenges in this fixed-vector model.
    for residual in [
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1],
        [1, 2, 3, 1, 3],
    ] {
        for pad_difference in 0..4 {
            let mut accepted = 0;
            for bits in 0..1024u32 {
                let challenges: [u8; 5] = std::array::from_fn(|i| ((bits >> (2 * i)) & 3) as u8);
                let equation = challenges
                    .iter()
                    .zip(residual)
                    .fold(pad_difference, |sum, (&x, y)| sum ^ mul(x, y));
                accepted += usize::from(equation == 0);
            }
            assert_eq!(accepted, 256);
        }
    }
    for hidden_sum in 0..4 {
        let targets: HashSet<_> = (0..4).map(|delta| delta ^ hidden_sum).collect();
        assert_eq!(targets.len(), 4);
    }
}
