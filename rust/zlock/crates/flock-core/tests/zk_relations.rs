use flock_core::{
    field::F128 as F,
    pcs::zk_relations::{self, Product},
};

fn dot(a: &[F], b: &[F]) -> F {
    a.iter().zip(b).fold(F::ZERO, |s, (&x, &y)| s + x * y)
}

#[test]
fn mixed_relations_roundtrip_and_adversarial_mutations() {
    let x = F::new(0x731, 0xc151);
    let y = F::new(0x654, 0x8672);
    let w = [x, y, x * y, x * x, y * y, F::ZERO, F::ONE];
    // Include overlapping indices, zero/one factors, and a repeated relation.
    let products = [
        Product { a: 0, b: 1, c: 2 },
        Product { a: 0, b: 0, c: 3 },
        Product { a: 5, b: 1, c: 5 },
        Product { a: 6, b: 0, c: 0 },
        Product { a: 0, b: 1, c: 2 },
    ];
    let squares = [(0, 3), (1, 4), (5, 5), (6, 6)];
    let a: Vec<_> = (0..w.len()).map(|i| F::new(i as u64 + 7, 9)).collect();
    let b = dot(&a, &w);
    let state = zk_relations::commit(&w, &products, &squares).unwrap();
    let commitment = state.commitment();
    assert_eq!(commitment.payload_len, w.len() + 2 * products.len() + 2);
    let proof = state.open(&a, b, b"mixed-relations").unwrap();
    let verify = |p: &zk_relations::Proof| {
        zk_relations::verify(
            &commitment,
            w.len(),
            &products,
            &squares,
            &a,
            b,
            b"mixed-relations",
            p,
        )
    };
    assert!(verify(&proof));
    let encoded = bincode::serialize(&proof).unwrap();
    assert_eq!(
        bincode::deserialize::<zk_relations::Proof>(&encoded).unwrap(),
        proof
    );

    for i in 0..proof.responses.len() {
        let mut bad = proof.clone();
        bad.responses[i] += F::ONE;
        assert!(!verify(&bad), "changed response {i}");
    }
    let mut bad = proof.clone();
    bad.responses.pop();
    assert!(!verify(&bad));
    let mut bad = proof.clone();
    bad.responses.push(F::ZERO);
    assert!(!verify(&bad));
    let mut bad = proof.clone();
    bad.opening.mask_claim += F::ONE;
    assert!(!verify(&bad));
    let mut bad = proof.clone();
    bad.opening.ligerito.sumcheck_transcript.clear();
    assert!(!verify(&bad));

    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &products,
        &squares,
        &a,
        b + F::ONE,
        b"mixed-relations",
        &proof
    ));
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &products,
        &squares,
        &a,
        b,
        b"other-context",
        &proof
    ));
    let mut bad_a = a.clone();
    bad_a[0] += F::ONE;
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &products,
        &squares,
        &bad_a,
        b,
        b"mixed-relations",
        &proof
    ));
    let mut bad_products = products;
    bad_products[0].c = 3;
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &bad_products,
        &squares,
        &a,
        b,
        b"mixed-relations",
        &proof
    ));
    let mut bad_squares = squares;
    bad_squares[0].1 = 4;
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &products,
        &bad_squares,
        &a,
        b,
        b"mixed-relations",
        &proof
    ));
    let mut bad_commitment = commitment.clone();
    bad_commitment.root[0] ^= 1;
    assert!(!zk_relations::verify(
        &bad_commitment,
        w.len(),
        &products,
        &squares,
        &a,
        b,
        b"mixed-relations",
        &proof
    ));

    // These calls must reject without indexing, arithmetic overflow, or allocating
    // a witness/form from attacker-controlled commitment metadata.
    bad_commitment.payload_len = usize::MAX;
    assert!(!zk_relations::verify(
        &bad_commitment,
        w.len(),
        &products,
        &squares,
        &a,
        b,
        b"mixed-relations",
        &proof
    ));
    for n in [0, usize::MAX, (1 << 22) + 1] {
        assert!(!zk_relations::verify(
            &commitment,
            n,
            &[],
            &[],
            &[],
            F::ZERO,
            b"",
            &proof
        ));
    }
    let invalid_product = [Product {
        a: usize::MAX,
        b: 0,
        c: 0,
    }];
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &invalid_product,
        &[],
        &a,
        b,
        b"",
        &proof
    ));
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &products,
        &[(usize::MAX, 0)],
        &a,
        b,
        b"",
        &proof
    ));
    assert!(!zk_relations::verify(
        &commitment,
        w.len(),
        &products,
        &squares,
        &a[..a.len() - 1],
        b,
        b"",
        &proof
    ));
}

#[test]
fn supports_product_only_square_only_and_linear_only() {
    let x = F::new(0x55281, 0x55345);
    let w = [x, x * x, F::ONE];
    let a = [F::ONE, F::ZERO, F::ZERO];
    for (products, squares) in [
        (vec![Product { a: 0, b: 0, c: 1 }], vec![]),
        (vec![], vec![(0, 1)]),
        (vec![], vec![]),
    ] {
        let state = zk_relations::commit(&w, &products, &squares).unwrap();
        let commitment = state.commitment();
        let proof = state.open(&a, x, b"special-cases").unwrap();
        assert!(zk_relations::verify(
            &commitment,
            w.len(),
            &products,
            &squares,
            &a,
            x,
            b"special-cases",
            &proof
        ));
    }
}

#[test]
fn invalid_relations_indices_and_claims_return_errors() {
    let w = [F::ONE, F::ZERO];
    assert!(zk_relations::commit(&w, &[Product { a: 0, b: 0, c: 1 }], &[]).is_err());
    assert!(zk_relations::commit(&w, &[], &[(0, 1)]).is_err());
    assert!(zk_relations::commit(&w, &[Product { a: 2, b: 0, c: 1 }], &[]).is_err());
    assert!(zk_relations::commit(&w, &[], &[(0, usize::MAX)]).is_err());
    assert!(zk_relations::commit(&[], &[], &[]).is_err());
    let state = zk_relations::commit(&w, &[], &[]).unwrap();
    assert!(state.open(&[F::ONE], F::ONE, b"").is_err());
    let state = zk_relations::commit(&w, &[], &[]).unwrap();
    assert!(state.open(&[F::ONE, F::ZERO], F::ZERO, b"").is_err());
}
