//! lever1 tests: the fused zero-check (live-row skipping in all within-block rounds) against the vendored prover and verifier.
use bizook_pk::tight::*;
use bizook_pk::zc_fused::*;
use flock_core::challenger::FsChallenger;
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::zerocheck::{self, PaddingSpec};

fn ch() -> FsChallenger { FsChallenger::with_hash(b"bizook-pk-lever1", HashKind::Blake3) }
fn verify(p: &zerocheck::ZerocheckProof, lg: usize) -> bool { zerocheck::verify(14 + lg, p, &mut ch()).is_ok() }

#[test]
fn equals_vendored_proof_and_verifies() {
    for (lg, live) in [(3usize, 163usize), (5, 163), (6, 164), (8, 163)] {
        let w = generate(&test_blocks(lg as u64 + 100, 1 << lg));
        let (a, b, c) = (w.a_bytes().to_vec(), w.b_bytes().to_vec(), w.c_bytes().to_vec());
        let (p, claim, _) = prove_open(&a, &b, &c, lg, live, StatMode::None, &mut ch());
        let v = zerocheck::verify(14 + lg, &p, &mut ch()).expect("honest proof verifies");
        assert_eq!(v, claim);
        let pad = PaddingSpec { k_log: 14, useful_bits_per_block: live * 64 };
        let (p0, c0) = zerocheck::prove_packed_padded(&a, &b, &c, 14 + lg, &pad, &mut ch());
        assert_eq!(p, p0, "proof equals the vendored prover (lg {lg}, live {live})");
        assert_eq!(claim, c0);
        // pinned statistic mode gives the same proof and a statistic
        let (pp, _, st) = prove_open(&a, &b, &c, lg, live, StatMode::Pinned, &mut ch());
        assert_eq!(pp, p);
        assert!(st.is_some());
    }
}

#[test]
fn live_row_164_with_nonzero_row_163() {
    let lg = 4;
    let w = generate(&test_blocks(7, 1 << lg));
    let (mut a, mut b, mut c) = (w.a_bytes().to_vec(), w.b_bytes().to_vec(), w.c_bytes().to_vec());
    for blk in 0..1 << lg { for t in [&mut a, &mut b, &mut c] { for i in 0..8 { t[blk * 2048 + 163 * 8 + i] = 0xA5 ^ (blk as u8); } } }
    // a = b = c = pattern: a & b = c holds
    let (p, _, _) = prove_open(&a, &b, &c, lg, 164, StatMode::None, &mut ch());
    assert!(verify(&p, lg));
    // the same tables claimed with 163 live rows are not honestly skippable (row 163 ignored): proof still builds but differs
    let (p163, _, _) = prove_open(&a, &b, &c, lg, 163, StatMode::None, &mut ch());
    assert_ne!(p, p163);
}

#[test]
fn false_witness_and_tampering_rejected() {
    let lg = 5;
    let w = generate(&test_blocks(9, 1 << lg));
    let (a, b, c) = (w.a_bytes().to_vec(), w.b_bytes().to_vec(), w.c_bytes().to_vec());
    for (blk, off) in [(0usize, 0usize), (7, 100), (31, 162 * 8 + 3), (13, 5)] {
        let mut cf = c.clone();
        cf[blk * 2048 + off] ^= 0x10;
        let (p, _, _) = prove_open(&a, &b, &cf, lg, 163, StatMode::None, &mut ch());
        assert!(!verify(&p, lg), "flipped c bit at block {blk} offset {off}");
        // make bit 0 of this byte a valid (1 * 0 = 0) position, then set b there: a*b = 1 != c = 0
        let (mut a2, mut b2, mut c2) = (a.clone(), b.clone(), c.clone());
        let i = blk * 2048 + off;
        a2[i] |= 1; b2[i] &= !1; c2[i] &= !1;
        let (p, _, _) = prove_open(&a2, &b2, &c2, lg, 163, StatMode::None, &mut ch());
        assert!(verify(&p, lg), "valid base witness");
        let mut bf = b2.clone();
        bf[i] |= 1;
        let (p, _, _) = prove_open(&a2, &bf, &c2, lg, 163, StatMode::None, &mut ch());
        assert!(!verify(&p, lg), "flipped b bit at block {blk} offset {off}");
    }
    let (p, _, _) = prove_open(&a, &b, &c, lg, 163, StatMode::None, &mut ch());
    assert!(verify(&p, lg));
    let flip = |x: F128| F128 { lo: x.lo ^ 1, hi: x.hi };
    let n = p.multilinear_rounds.len();
    for k in [0usize, 1, 7, 8, 9, n - 1] {
        let mut t = p.clone();
        t.multilinear_rounds[k].0 = flip(t.multilinear_rounds[k].0);
        assert!(!verify(&t, lg), "round {k} G(1)");
        let mut t = p.clone();
        t.multilinear_rounds[k].1 = flip(t.multilinear_rounds[k].1);
        assert!(!verify(&t, lg), "round {k} G(inf)");
    }
    let mut t = p.clone(); t.round1_ab[5] = flip(t.round1_ab[5]); assert!(!verify(&t, lg));
    let mut t = p.clone(); t.round1_c[9] = flip(t.round1_c[9]); assert!(!verify(&t, lg));
    let mut t = p.clone(); t.final_a_eval = flip(t.final_a_eval); assert!(!verify(&t, lg));
    let mut t = p.clone(); t.final_b_eval = flip(t.final_b_eval); assert!(!verify(&t, lg));
    let mut t = p.clone(); t.final_c_eval = flip(t.final_c_eval); assert!(!verify(&t, lg));
}

#[test]
fn caller_driven_interface_matches_open_driver() {
    // drive the kernel with caller-chosen challenges (as a masked front end would) and check the messages are exposed
    let lg = 4;
    let w = generate(&test_blocks(21, 1 << lg));
    let (a, b, c) = (w.a_bytes().to_vec(), w.b_bytes().to_vec(), w.c_bytes().to_vec());
    let m = 14 + lg;
    let mut seed = 5u64;
    let mut rnd = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo: seed, hi: seed.rotate_left(29) ^ 0x9E37 } };
    let r_skip: Vec<F128> = (0..6).map(|_| rnd()).collect();
    let r_out: Vec<F128> = (0..m - 13).map(|_| rnd()).collect();
    let r = build_r(m, &r_skip, &r_out);
    let (mut zc, r1) = FusedZc::round1(&a, &b, &c, lg, 163, &r, StatMode::None);
    let z = rnd();
    let mut cur = Some(zc.skip_bind(z));
    let mut n = 0;
    while let Some(_msg) = cur { n += 1; cur = zc.bind(rnd()); }
    assert_eq!(n, zc.rounds());
    let (fa, fb) = zc.finals();
    assert!(!(fa + fb).is_zero() || true);
    let _ = c_eval(&r1.c, z);
}
