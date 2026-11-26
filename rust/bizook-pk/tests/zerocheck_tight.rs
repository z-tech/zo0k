//! Checkpoint 2 tests: the vendored Flock zero-check on the tight witness (live-row skipping, 163 live rows of 256 per block).
//! Honest proofs verify; a false witness and tampered proofs are rejected by the zero-check verifier.
use bizook_pk::tight::*;
use flock_core::challenger::FsChallenger;
use flock_core::hash::HashKind;
use flock_core::zerocheck::{self, PaddingSpec};

fn prove(w: &TightWitness, c: &[u8], lg: usize) -> (zerocheck::ZerocheckProof, zerocheck::ZerocheckClaim) {
    let pad = PaddingSpec { k_log: 14, useful_bits_per_block: USEFUL_BITS };
    let mut ch = FsChallenger::with_hash(b"bizook-pk-test", HashKind::Blake3);
    zerocheck::prove_packed_padded(w.a_bytes(), w.b_bytes(), c, 14 + lg, &pad, &mut ch)
}
fn verify(p: &zerocheck::ZerocheckProof, lg: usize) -> bool {
    let mut ch = FsChallenger::with_hash(b"bizook-pk-test", HashKind::Blake3);
    zerocheck::verify(14 + lg, p, &mut ch).is_ok()
}

#[test]
fn honest_tight_witness_verifies_at_several_sizes() {
    for lg in [3usize, 4, 6, 8] {
        let w = generate(&test_blocks(lg as u64, 1 << lg));
        let (p, claim) = prove(&w, w.c_bytes(), lg);
        let mut ch = FsChallenger::with_hash(b"bizook-pk-test", HashKind::Blake3);
        let v = zerocheck::verify(14 + lg, &p, &mut ch).expect("honest proof must verify");
        assert_eq!(v, claim);
    }
}

#[test]
fn false_witness_is_rejected() {
    let lg = 5;
    let w = generate(&test_blocks(5, 1 << lg));
    // flip one carry bit of c in a live row of some block: a*b != c there
    let mut c = w.c_bytes().to_vec();
    c[7 * BLOCK_STRIDE_BYTES + 100] ^= 0x04;
    let (p, _) = prove(&w, &c, lg);
    assert!(!verify(&p, lg), "a false witness must be rejected");
    // flip a bit of b instead
    let mut b = w.b_bytes().to_vec();
    b[3 * BLOCK_STRIDE_BYTES + 5] ^= 0x01;
    let pad = PaddingSpec { k_log: 14, useful_bits_per_block: USEFUL_BITS };
    let mut ch = FsChallenger::with_hash(b"bizook-pk-test", HashKind::Blake3);
    let (p2, _) = zerocheck::prove_packed_padded(w.a_bytes(), &b, w.c_bytes(), 14 + lg, &pad, &mut ch);
    assert!(!verify(&p2, lg));
}

#[test]
fn tampered_proofs_are_rejected_at_several_positions() {
    let lg = 5;
    let w = generate(&test_blocks(6, 1 << lg));
    let (p, _) = prove(&w, w.c_bytes(), lg);
    assert!(verify(&p, lg));
    let one = flock_core::field::F128 { lo: 1, hi: 0 };
    let xor = |a: flock_core::field::F128| flock_core::field::F128 { lo: a.lo ^ one.lo, hi: a.hi };
    let mut t = p.clone(); t.round1_ab[3] = xor(t.round1_ab[3]); assert!(!verify(&t, lg), "round1_ab");
    let mut t = p.clone(); t.round1_c[10] = xor(t.round1_c[10]); assert!(!verify(&t, lg), "round1_c");
    let mut t = p.clone(); t.multilinear_rounds[0].0 = xor(t.multilinear_rounds[0].0); assert!(!verify(&t, lg), "round 1 message");
    let last = t.multilinear_rounds.len() - 1;
    let mut t = p.clone(); t.multilinear_rounds[last].1 = xor(t.multilinear_rounds[last].1); assert!(!verify(&t, lg), "last round message");
    let mut t = p.clone(); t.final_a_eval = xor(t.final_a_eval); assert!(!verify(&t, lg), "final a eval");
    let mut t = p.clone(); t.final_c_eval = xor(t.final_c_eval); assert!(!verify(&t, lg), "final c eval");
}
