#[path = "../examples/support/cached_covector.rs"]
mod cached_covector;

use ark_ff::{AdditiveGroup, Field};
use ark_std::rand::{rngs::StdRng, SeedableRng};
use cached_covector::CachedCovector;
use whir::algebra::{
    fields::{Field64_2, P256},
    linear_form::{Covector, LinearForm},
};

fn compare<F: Field>() {
    let mut rng = StdRng::seed_from_u64(810315);
    for dimensions in 0..=8 {
        let values: Vec<F> = (0..1 << dimensions).map(|_| F::rand(&mut rng)).collect();
        let ordinary = Covector::new(values.clone());
        let cached = CachedCovector::new(values);
        let zero = CachedCovector::new(vec![F::ZERO; 1 << dimensions]);
        for prefix_len in 0..=dimensions {
            for repeat in 0..3 {
                let mut point: Vec<F> = (0..prefix_len).map(|_| F::rand(&mut rng)).collect();
                if repeat == 1 && prefix_len > 0 {
                    point[0] = F::ZERO;
                }
                if repeat == 2 && prefix_len > 0 {
                    point[prefix_len - 1] = F::ONE;
                }
                point.resize(dimensions, F::ZERO);
                for suffix in 0..1 << (dimensions - prefix_len) {
                    for index in prefix_len..dimensions {
                        point[index] = if suffix >> (dimensions - 1 - index) & 1 == 0 {
                            F::ZERO
                        } else {
                            F::ONE
                        };
                    }
                    assert_eq!(cached.mle_evaluate(&point), ordinary.mle_evaluate(&point));
                    assert_eq!(zero.mle_evaluate(&point), F::ZERO);
                }
            }
        }
        for scalar in [F::ZERO, F::ONE, F::rand(&mut rng)] {
            let initial: Vec<F> = (0..1 << dimensions).map(|_| F::rand(&mut rng)).collect();
            let mut a = initial.clone();
            let mut b = initial.clone();
            cached.accumulate(&mut a, scalar);
            ordinary.accumulate(&mut b, scalar);
            assert_eq!(a, b);
            zero.accumulate(&mut a, scalar);
            assert_eq!(a, b);
        }
    }
    let empty = CachedCovector::<F>::new(Vec::new());
    assert_eq!(empty.size(), 0);
    assert_eq!(empty.mle_evaluate(&[]), F::ZERO);
    empty.accumulate(&mut [], F::ONE);
}

#[test]
fn native_p256_public_cache_matches_dense_all_boolean_suffixes() {
    compare::<P256>();
}

#[test]
fn extension_public_cache_matches_dense_all_boolean_suffixes() {
    compare::<Field64_2>();
}

#[test]
#[should_panic]
fn public_cache_rejects_non_power_of_two_vectors() {
    let _ = CachedCovector::new(vec![P256::ONE; 3]);
}

#[test]
#[should_panic]
fn public_cache_rejects_wrong_dimension_even_for_zero_vectors() {
    let zero = CachedCovector::new(vec![P256::ZERO; 8]);
    let _ = zero.mle_evaluate(&[P256::ZERO; 2]);
}
