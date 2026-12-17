//! qverify: Fiat-Shamir helpers: transcript construction, query-index derivation (with replacement, INV-6) and the proof-of-work check.
//!
//! Conventions (all on Flock's own `FsChallenger`, BLAKE3 transcript, so `grind_pow` / `verify_pow` are Flock's routines):
//!   - a query round with `t` queries over `n` positions draws `sample_f128_vec(t)` and uses `lo mod n` (as Flock's
//!     `sample_distinct_queries`; the modulo bias is at most n / 2^64), WITH replacement (SPEC INV-6: repeats are counted by the
//!     soundness ledger, and only the distinct rows are opened); `ζ` for the t draws are `sample_f128_vec(t)` drawn next;
//!   - the proof-of-work is checked after the oracle roots of the round are absorbed and before the queries are drawn
//!     (INV-3: the grind sits immediately before the verifier message it protects); `bits = 0` accepts only nonce 0 (Flock's rule).
use crate::qverify_code::F;
use flock_core::challenger::Challenger;
#[cfg(test)] use flock_core::challenger::FsChallenger;
#[cfg(test)] use flock_core::hash::HashKind;

#[cfg(test)] pub const DOMAIN: &[u8] = b"zook-qverify-v0";

#[cfg(test)] pub fn new_challenger() -> FsChallenger {
    FsChallenger::with_hash(DOMAIN, HashKind::Blake3)
}

/// `t` draws over `n` positions: (draws in order, distinct sorted positions).
pub fn draw_queries<C: Challenger>(ch: &mut C, n: usize, t: usize) -> (Vec<usize>, Vec<usize>) {
    assert!(n > 0 && t > 0);
    let draws: Vec<usize> = ch.sample_f128_vec(t).iter().map(|v| (v.lo % n as u64) as usize).collect();
    let mut d = draws.clone();
    d.sort_unstable();
    d.dedup();
    (draws, d)
}

pub fn draw_zetas<C: Challenger>(ch: &mut C, t: usize) -> Vec<F> {
    ch.sample_f128_vec(t)
}

/// Verifier mirror of the prover's `grind_pow`; absorbs the nonce either way (Flock's rule).
pub fn check_pow<C: Challenger>(ch: &mut C, nonce: u64, bits: u32) -> bool {
    ch.verify_pow(nonce, bits)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn queries_deterministic_in_range_and_with_replacement() {
        let mk = || { let mut c = new_challenger(); c.observe_bytes(b"root"); c };
        let (d1, s1) = draw_queries(&mut mk(), 100, 400);
        let (d2, s2) = draw_queries(&mut mk(), 100, 400);
        assert_eq!((&d1, &s1), (&d2, &s2));
        assert_eq!(d1.len(), 400);
        assert!(s1.len() <= 100 && s1.len() < 400, "repeats must occur (400 draws over 100 positions)");
        assert!(s1.windows(2).all(|w| w[0] < w[1]) && s1.iter().all(|&p| p < 100));
        // a different root gives different queries
        let mut c = new_challenger();
        c.observe_bytes(b"other");
        assert_ne!(draw_queries(&mut c, 100, 400).0, d1);
    }

    #[test]
    fn pow_roundtrip_and_wrong_nonce() {
        let mk = || { let mut c = new_challenger(); c.observe_bytes(b"state"); c };
        let mut p = mk();
        let nonce = p.grind_pow(10);
        let mut v = mk();
        assert!(check_pow(&mut v, nonce, 10));
        // transcripts stay in lockstep afterwards
        assert_eq!(p.sample_f128(), v.sample_f128());
        // a wrong nonce is rejected (find one that fails the 10-bit target)
        let bad = (0u64..).find(|&n| { let mut c = mk(); !check_pow(&mut c, n, 10) }).unwrap();
        let mut v2 = mk();
        assert!(!check_pow(&mut v2, bad, 10));
        // zero bits: only nonce 0
        assert!(check_pow(&mut mk(), 0, 0));
        assert!(!check_pow(&mut mk(), 1, 0));
    }
}
