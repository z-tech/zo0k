//! Example-only native RS engine using the checked C++ blocked chirp-Z kernel.
//! Coefficients and results cross the FFI as canonical 32-byte little-endian
//! P256 elements. Domain identity must be bound by the calling protocol.
use std::{
    collections::BTreeMap,
    ffi::c_void,
    sync::{
        atomic::{AtomicU64, Ordering},
        Mutex,
    },
    time::Instant,
};

use ark_ff::{BigInt, BigInteger, Field, PrimeField};
use whir::{
    algebra::{
        fields::P256,
        ntt::{Polynomials, ReedSolomon},
    },
    buffer::{Buffer, BufferOps},
};

unsafe extern "C" {
    fn zg_chirp_new(k: usize, n: usize) -> *mut c_void;
    fn zg_chirp_free(handle: *mut c_void);
    fn zg_chirp_encode(
        handle: *const c_void,
        input: *const u8,
        input_bytes: usize,
        polynomials: usize,
        output: *mut u8,
        output_bytes: usize,
    ) -> bool;
}

#[derive(Debug)]
struct Handle(*mut c_void);
// Public kernel tables are immutable; the mutex below serializes access anyway.
unsafe impl Send for Handle {}
impl Drop for Handle {
    fn drop(&mut self) {
        unsafe {
            zg_chirp_free(self.0);
        }
    }
}

#[derive(Debug, Default)]
pub struct NativeBlocked {
    cache: Mutex<BTreeMap<(usize, usize), Handle>>,
    setup_ns: AtomicU64,
}
impl NativeBlocked {
    pub fn setup_ms(&self) -> f64 {
        self.setup_ns.load(Ordering::Relaxed) as f64 / 1e6
    }
    pub fn cached_shapes(&self) -> Vec<(usize, usize)> {
        self.cache.lock().unwrap().keys().copied().collect()
    }
}
pub fn check_ffi_rejections() {
    let handle = Handle(unsafe { zg_chirp_new(1, 2) });
    assert!(!handle.0.is_null());
    let input = [0u8; 32];
    let mut output = [0u8; 64];
    assert!(unsafe { zg_chirp_encode(handle.0, input.as_ptr(), 32, 1, output.as_mut_ptr(), 64) });
    assert!(!unsafe { zg_chirp_encode(handle.0, input.as_ptr(), 31, 1, output.as_mut_ptr(), 64) });
    assert!(!unsafe { zg_chirp_encode(handle.0, input.as_ptr(), 32, 1, output.as_mut_ptr(), 63) });
    let modulus = P256::MODULUS.to_bytes_le();
    assert!(!unsafe {
        zg_chirp_encode(
            handle.0,
            modulus.as_ptr(),
            modulus.len(),
            1,
            output.as_mut_ptr(),
            64,
        )
    });
    assert!(!unsafe { zg_chirp_encode(handle.0, input.as_ptr(), 32, 0, output.as_mut_ptr(), 64) });
}
impl ReedSolomon<P256> for NativeBlocked {
    fn next_order(&self, size: usize) -> Option<usize> {
        size.checked_next_power_of_two().filter(|&n| n <= 1 << 20)
    }
    fn generator(&self, _: usize) -> P256 {
        panic!("Geometric RS has no FFT subgroup generator")
    }
    fn evaluation_points(&self, k: usize, n: usize, indices: &[usize]) -> Vec<P256> {
        assert!(k <= n && n <= 1 << 20);
        indices
            .iter()
            .map(|&i| {
                assert!(i < n);
                P256::from(2u64).pow([i as u64])
            })
            .collect()
    }
    fn interleaved_encode(&self, polys: Polynomials<'_, P256>, n: usize) -> Buffer<P256> {
        let k = polys.polynomial_length();
        let count = polys.len();
        assert!(k > 0 && k <= n && n <= 1 << 20 && count > 0);
        let input_len = k
            .checked_mul(count)
            .and_then(|x| x.checked_mul(32))
            .unwrap();
        let output_len = n
            .checked_mul(count)
            .and_then(|x| x.checked_mul(32))
            .unwrap();
        let mut input = Vec::with_capacity(input_len);
        for poly in 0..count {
            for segment in polys.segments() {
                let rows = segment.rows_per_buffer();
                let width = segment.row_width();
                let values = segment.buffer(poly / rows).to_slice();
                let offset = poly % rows * width;
                for value in &values[offset..offset + width] {
                    for limb in value.into_bigint().as_ref() {
                        input.extend_from_slice(&limb.to_le_bytes());
                    }
                }
            }
        }
        assert_eq!(input.len(), input_len);
        let mut output = vec![0u8; output_len];
        let mut cache = self.cache.lock().unwrap();
        let handle = cache.entry((k, n)).or_insert_with(|| {
            let start = Instant::now();
            let pointer = unsafe { zg_chirp_new(k, n) };
            self.setup_ns.fetch_add(
                start.elapsed().as_nanos().try_into().unwrap(),
                Ordering::Relaxed,
            );
            assert!(!pointer.is_null(), "C++ chirp initialization failed");
            Handle(pointer)
        });
        let accepted = unsafe {
            zg_chirp_encode(
                handle.0,
                input.as_ptr(),
                input.len(),
                count,
                output.as_mut_ptr(),
                output.len(),
            )
        };
        assert!(accepted, "C++ encoder rejected valid input or failed");
        drop(cache);
        output
            .chunks_exact(32)
            .map(|chunk| {
                let limbs = std::array::from_fn(|i| {
                    u64::from_le_bytes(chunk[i * 8..i * 8 + 8].try_into().unwrap())
                });
                P256::from_bigint(BigInt::<4>(limbs)).expect("noncanonical encoder output")
            })
            .collect::<Vec<_>>()
            .into()
    }
}
