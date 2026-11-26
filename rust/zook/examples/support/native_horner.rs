//! Slow reference engine for native-P256 RS compatibility/size experiments.
//! No FFT subgroup is invented: geometric points are bound by the example's
//! session identifier. This is not registered by the library's default engine.
use ark_ff::{AdditiveGroup, Field};
use std::sync::Mutex;
use whir::{
    algebra::{fields::P256, ntt::{Polynomials, ReedSolomon}},
    buffer::{Buffer, BufferOps},
};

#[derive(Debug, Default)]
pub struct NativeHorner {
    calls: Mutex<Vec<(usize, usize, usize)>>,
}
impl NativeHorner {
    pub fn take_calls(&self) -> Vec<(usize, usize, usize)> {
        std::mem::take(&mut *self.calls.lock().unwrap())
    }
}
impl ReedSolomon<P256> for NativeHorner {
    fn next_order(&self, size: usize) -> Option<usize> {
        size.checked_next_power_of_two().filter(|&n| n <= 1 << 20)
    }
    fn generator(&self, _: usize) -> P256 {
        panic!("Geometric RS has no FFT subgroup generator")
    }
    fn evaluation_points(&self, k: usize, n: usize, indices: &[usize]) -> Vec<P256> {
        assert!(k <= n && n <= 1 << 20);
        indices.iter().map(|&i| {
            assert!(i < n);
            P256::from(2u64).pow([i as u64])
        }).collect()
    }
    fn interleaved_encode(&self, polys: Polynomials<'_, P256>, n: usize) -> Buffer<P256> {
        let k = polys.polynomial_length();
        assert!(k <= n && n <= 1 << 20);
        let count = polys.len();
        self.calls.lock().unwrap().push((k, n, count));
        let mut result = vec![P256::ZERO; n * count];
        for poly in 0..count {
            let mut coefficients = Vec::with_capacity(k);
            for segment in polys.segments() {
                let per_buffer = segment.rows_per_buffer();
                let width = segment.row_width();
                let data = segment.buffer(poly / per_buffer).to_slice();
                let offset = poly % per_buffer * width;
                coefficients.extend_from_slice(&data[offset..offset + width]);
            }
            assert_eq!(coefficients.len(), k);
            let mut point = P256::ONE;
            for row in 0..n {
                result[row * count + poly] = coefficients.iter().rev()
                    .fold(P256::ZERO, |acc, value| acc * point + value);
                point.double_in_place();
            }
        }
        result.into()
    }
}
