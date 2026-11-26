//! Pinned Flock arithmetic and folding kernels. See `THIRD_PARTY.md`.
//!
//! Architecture dispatch is compile-time: PMULL on aarch64 with `aes`,
//! PCLMULQDQ on x86_64 with `pclmulqdq`, and portable arithmetic otherwise.
#![allow(dead_code)] // Preserve the pinned kernel inventory, including unused variants.

pub(crate) mod f128_slice;
pub mod gf2_128;
pub use gf2_128::{F128, F256Unreduced, mul_by_x};

impl F128 {
    /// Canonical polynomial-basis encoding; no Rust-layout reinterpretation.
    pub fn to_bytes(self) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[..8].copy_from_slice(&self.lo.to_le_bytes());
        out[8..].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    pub fn from_bytes(bytes: [u8; 16]) -> Self {
        Self::new(
            u64::from_le_bytes(bytes[..8].try_into().unwrap()),
            u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        )
    }
}

impl From<bizook3::F128> for F128 {
    fn from(value: bizook3::F128) -> Self {
        Self::from_bytes(value.to_bytes())
    }
}
impl From<F128> for bizook3::F128 {
    fn from(value: F128) -> Self {
        Self::from_bytes(value.to_bytes())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn canonical_conversion_preserves_arithmetic() {
        let values = [
            0,
            1,
            2,
            0x87,
            1u128 << 127,
            u128::MAX,
            0xfedcba98765432100123456789abcdef,
        ];
        for a in values {
            let a_b = bizook3::F128(a);
            let a_f = F128::from(a_b);
            assert_eq!(bizook3::F128::from(a_f), a_b);
            for b in values {
                let b_b = bizook3::F128(b);
                let b_f = F128::from(b_b);
                assert_eq!(bizook3::F128::from(a_f + b_f), a_b + b_b);
                assert_eq!(bizook3::F128::from(a_f * b_f), a_b * b_b);
            }
        }
    }
    #[test]
    fn random_conversion_preserves_multiplication_and_encoding() {
        let mut state = 0xfeed_cafe_beef_f00du64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..512 {
            let a = F128::new(next(), next());
            let b = F128::new(next(), next());
            let ba = bizook3::F128::from(a);
            let bb = bizook3::F128::from(b);
            assert_eq!(ba.to_bytes(), a.to_bytes());
            assert_eq!(F128::from(ba), a);
            assert_eq!(F128::from_bytes(a.to_bytes()), a);
            assert_eq!(bizook3::F128::from(a * b), ba * bb);
            assert_eq!((a.mul_unreduced(b)).reduce(), a * b);
        }
    }
}
