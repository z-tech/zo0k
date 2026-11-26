//! Example-only cache for public, power-of-two coefficient vectors.
//!
//! Zo0k requests many evaluations with a common challenge prefix and Boolean
//! suffixes. Fold that prefix once. This implements the same linear form and
//! changes no protocol messages. The cache must never contain private witnesses.

use std::sync::Mutex;

use ark_ff::Field;
use whir::algebra::{linear_form::LinearForm, multilinear_extend};

pub struct CachedCovector<F: Field> {
    vector: Vec<F>,
    zero: bool,
    cache: Mutex<Option<(Vec<F>, Vec<F>)>>,
}

impl<F: Field> CachedCovector<F> {
    pub fn new(vector: Vec<F>) -> Self {
        assert!(vector.is_empty() || vector.len().is_power_of_two());
        let zero = vector.iter().all(|value| value.is_zero());
        Self {
            vector,
            zero,
            cache: Mutex::new(None),
        }
    }
}

impl<F: Field> LinearForm<F> for CachedCovector<F> {
    fn size(&self) -> usize {
        self.vector.len()
    }

    fn accumulate(&self, out: &mut [F], scalar: F) {
        assert_eq!(out.len(), self.vector.len());
        if self.zero || scalar.is_zero() {
            return;
        }
        for (value, &coefficient) in out.iter_mut().zip(&self.vector) {
            *value += scalar * coefficient;
        }
    }

    fn mle_evaluate(&self, point: &[F]) -> F {
        if self.vector.is_empty() {
            return F::ZERO;
        }
        assert_eq!(self.vector.len().trailing_zeros() as usize, point.len());
        if self.zero {
            return F::ZERO;
        }
        let prefix_len = point
            .iter()
            .rposition(|value| *value != F::ZERO && *value != F::ONE)
            .map_or(0, |index| index + 1);
        if prefix_len == point.len() {
            return multilinear_extend(&self.vector, point);
        }
        let suffix_index = point[prefix_len..]
            .iter()
            .fold(0, |index, value| 2 * index + usize::from(*value == F::ONE));
        if prefix_len == 0 {
            return self.vector[suffix_index];
        }
        let prefix = &point[..prefix_len];
        let mut cache = self
            .cache
            .lock()
            .expect("public coefficient cache poisoned");
        if cache
            .as_ref()
            .is_none_or(|(previous, _)| previous != prefix)
        {
            let mut values = self.vector.clone();
            for &challenge in prefix {
                let half = values.len() / 2;
                for index in 0..half {
                    values[index] =
                        values[index] + (values[index + half] - values[index]) * challenge;
                }
                values.truncate(half);
            }
            *cache = Some((prefix.to_vec(), values));
        }
        cache.as_ref().expect("initialized public cache").1[suffix_index]
    }
}
