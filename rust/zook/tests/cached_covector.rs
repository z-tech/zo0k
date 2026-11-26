use ark_ff::{AdditiveGroup, Field};
use ark_std::{
    rand::{rngs::StdRng, SeedableRng},
    UniformRand,
};
use whir::{
    algebra::{
        fields::P256Ext as F,
        linear_form::{Covector, LinearForm},
    },
    ecdsa_bridge::CachedCovector,
};

#[test]
fn cached_public_forms_match_reference_for_all_boolean_suffixes() {
    let mut rng = StdRng::seed_from_u64(91246);
    for dimensions in 1..=8 {
        let values: Vec<F> = (0..1 << dimensions).map(|_| F::rand(&mut rng)).collect();
        let reference = Covector::new(values.clone());
        let cached = CachedCovector::new(values);
        for split in 0..=dimensions {
            for round in 0..3 {
                let mut point: Vec<F> = (0..split).map(|_| F::rand(&mut rng)).collect();
                if round == 2 && split > 0 {
                    point[0] = F::ZERO;
                }
                point.resize(dimensions, F::ZERO);
                for suffix in 0..1 << (dimensions - split) {
                    for i in split..dimensions {
                        point[i] = if (suffix >> (dimensions - 1 - i)) & 1 == 0 {
                            F::ZERO
                        } else {
                            F::ONE
                        };
                    }
                    assert_eq!(cached.mle_evaluate(&point), reference.mle_evaluate(&point));
                }
            }
        }
        let mut a = vec![F::ZERO; 1 << dimensions];
        let mut b = a.clone();
        let scale = F::rand(&mut rng);
        cached.accumulate(&mut a, scale);
        reference.accumulate(&mut b, scale);
        assert_eq!(a, b);
    }
}
