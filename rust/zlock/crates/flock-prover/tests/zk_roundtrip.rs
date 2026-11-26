use flock_prover::{
    field::F128 as F,
    pcs,
    r1cs::{BlockR1cs, SparseBinaryMatrix, WitnessLayout},
    zk,
};

fn circuit_and_witness(m: usize, k_log: usize) -> (BlockR1cs, Vec<F>) {
    let k = 1 << k_log;
    let useful = k - 16;
    let identity = || SparseBinaryMatrix {
        num_rows: k,
        num_cols: k,
        rows: (0..k).map(|i| vec![i]).collect(),
    };
    let mut a = identity();
    let mut b = identity();
    for i in 0..useful {
        b.rows[i] = vec![0];
    }
    a.rows[3] = vec![1];
    b.rows[3] = vec![2];
    for i in useful..k {
        a.rows[i].clear();
        b.rows[i].clear();
    }
    let r = BlockR1cs {
        m,
        k_log,
        k_skip: 6,
        useful_bits: useful,
        a_0: a,
        b_0: b,
        c_0: identity(),
        layout: WitnessLayout::RowMajor,
        const_pin: Some(0),
        digest_cache: Default::default(),
        csc_cache: Default::default(),
    };
    let mut bits = vec![false; 1 << m];
    for (i, block) in bits.chunks_exact_mut(k).enumerate() {
        for (j, v) in block[..useful].iter_mut().enumerate() {
            *v = (i * 17 + j * 13 + j / 3) % 7 < 3;
        }
        block[0] = true;
        block[3] = block[1] & block[2];
    }
    let packed = pcs::pack_witness(&bits, m);
    assert!(r.satisfies_packed(&packed));
    (r, packed)
}

#[test]
fn composed_native_zk_roundtrip_freshness_and_rejection() {
    let (r, w) = circuit_and_witness(13, 8);
    let start = std::time::Instant::now();
    let p = zk::prove(&r, &w, b"application-context").unwrap();
    eprintln!(
        "Zlock m13 proof: {:?}, {} bytes",
        start.elapsed(),
        bincode::serialize(&p).unwrap().len()
    );
    assert!(zk::verify(&r, b"application-context", &p));
    let encoded = bincode::serialize(&p).unwrap();
    let decoded: zk::Proof = bincode::deserialize(&encoded).unwrap();
    assert!(zk::verify(&r, b"application-context", &decoded));
    assert!(!zk::verify(&r, b"different context", &p));
    // Includes fields omitted by the upstream cached statement digest.
    let mut different = r.clone();
    different.const_pin = None;
    assert!(!zk::verify(&different, b"application-context", &p));
    for mutation in 0..9 {
        let mut bad = p.clone();
        match mutation {
            0 => bad.zerocheck.round1_ab[0] += F::ONE,
            1 => bad.zerocheck.final_a_eval += F::ONE,
            2 => bad.zerocheck.multilinear_rounds[0].1 += F::ONE,
            3 => bad.lincheck.z_partial[0] += F::ONE,
            4 => bad.lincheck.rounds[0].0 += F::ONE,
            5 => bad.ring_vectors[0][0] += F::ONE,
            6 => bad.ring_vectors[1][77] += F::ONE,
            7 => bad.opening.responses[0] += F::ONE,
            _ => bad.opening.opening.mask_claim += F::ONE,
        }
        assert!(
            !zk::verify(&r, b"application-context", &bad),
            "accepted mutation {mutation}"
        );
    }
    let setup = zk::Setup::new(r.clone()).unwrap();
    let a = r.apply_a_packed(&w);
    let b = r.apply_b_packed(&w);
    let fresh = setup
        .prove_with_projections(&w, &a, &b, b"application-context")
        .unwrap();
    assert!(setup.verify(b"application-context", &p));
    assert!(setup.prove(&[], b"application-context").is_err());
    // Supplied fast-generator projections are not trusted: these satisfy
    // pointwise A*B=W, but are not the circuit's A/B projections.
    let fake_b = vec![F::new(u64::MAX, u64::MAX); w.len()];
    assert!(
        setup
            .prove_with_projections(&w, &w, &fake_b, b"application-context")
            .is_err()
    );
    assert!(zk::verify(&r, b"application-context", &fresh));
    assert_ne!(p.commitment.root, fresh.commitment.root);
    assert_ne!(p.zerocheck.round1_ab, fresh.zerocheck.round1_ab);
    assert_ne!(p.ring_vectors, fresh.ring_vectors);
    let mut mixed = p.clone();
    mixed.opening = fresh.opening;
    assert!(!zk::verify(&r, b"application-context", &mixed));
    for shape in 0..5 {
        let mut bad = p.clone();
        match shape {
            0 => {
                bad.zerocheck.round1_ab.pop();
            }
            1 => {
                bad.lincheck.rounds.clear();
            }
            2 => {
                bad.ring_vectors[0].pop();
            }
            3 => {
                bad.opening.responses.clear();
            }
            _ => {
                bad.commitment.payload_len = usize::MAX;
            }
        }
        assert!(!setup.verify(b"application-context", &bad));
    }
    let mut bad = w;
    bad[0].lo ^= 1 << 3;
    assert!(zk::prove(&r, &bad, b"application-context").is_err());
}

#[test]
fn invalid_shapes_are_errors() {
    let (mut r, w) = circuit_and_witness(13, 7);
    r.a_0.rows[0].push(usize::MAX);
    assert!(zk::prove(&r, &w, b"").is_err());
    let (mut r, w) = circuit_and_witness(13, 7);
    r.c_0.rows.pop();
    assert!(zk::prove(&r, &w, b"").is_err());
    let (mut r, w) = circuit_and_witness(13, 7);
    r.m = usize::MAX;
    assert!(zk::prove(&r, &w, b"").is_err());
}
