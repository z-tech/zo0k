//! GF(2^128) = GF(2)[x]/(x^128+x^7+x^2+x+1). Bit i is the coefficient of x^i;
//! the canonical encoding is 16 little-endian bytes. Every 128-bit string is
//! a field element. Arithmetic is not constant-time hardened beyond using
//! carry-less multiply instructions; this is an experimental kernel.
use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign};

#[cfg(target_endian = "big")]
compile_error!("bizook3 assumes a little-endian target");

#[derive(Clone, Copy, Default, Eq, PartialEq, Hash)]
#[repr(transparent)]
pub struct F128(pub u128);

impl fmt::Debug for F128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "F128({:032x})", self.0)
    }
}

impl F128 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    #[inline]
    pub const fn to_bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }
    #[inline]
    pub const fn from_bytes(bytes: [u8; 16]) -> Self {
        Self(u128::from_le_bytes(bytes))
    }
    #[inline]
    pub fn square(self) -> Self {
        self * self
    }
    pub fn pow(self, mut exponent: u128) -> Self {
        let (mut out, mut base) = (Self::ONE, self);
        while exponent != 0 {
            if exponent & 1 != 0 {
                out *= base;
            }
            base = base.square();
            exponent >>= 1;
        }
        out
    }
    pub fn inverse(self) -> Option<Self> {
        (self != Self::ZERO).then(|| self.pow(u128::MAX - 1))
    }
    /// Membership in the unique subfield of order 2^16: x^(2^16) = x.
    pub fn in_gf16(self) -> bool {
        (0..16).fold(self, |x, _| x.square()) == self
    }
    /// Bit-serial reference multiplication, used as the non-NEON fallback and in tests.
    pub fn mul_portable(self, rhs: Self) -> Self {
        let (mut a, mut b, mut out) = (self.0, rhs.0, 0u128);
        for _ in 0..128 {
            out ^= a & 0u128.wrapping_sub(b & 1);
            let carry = a >> 127;
            a = (a << 1) ^ (0x87 & 0u128.wrapping_sub(carry));
            b >>= 1;
        }
        Self(out)
    }
}
impl Add for F128 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}
impl AddAssign for F128 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}
impl MulAssign for F128 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}
impl Mul for F128 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        {
            // SAFETY: the `aes` (PMULL) target feature is enabled at compile time.
            unsafe {
                Self(neon::from_v(neon::mul(
                    neon::to_v(self.0),
                    neon::to_v(rhs.0),
                )))
            }
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        {
            self.mul_portable(rhs)
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
pub(crate) mod neon {
    use core::arch::aarch64::*;
    #[inline(always)]
    pub unsafe fn to_v(x: u128) -> uint64x2_t {
        core::mem::transmute(x)
    }
    #[inline(always)]
    pub unsafe fn from_v(x: uint64x2_t) -> u128 {
        core::mem::transmute(x)
    }
    #[inline(always)]
    unsafe fn pm(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b)))
    }
    #[inline(always)]
    unsafe fn pm2(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<1>(a), vgetq_lane_u64::<1>(b)))
    }
    /// Unreduced product limbs: value = lo + mid*x^64 + hi*x^128.
    #[inline(always)]
    pub unsafe fn wide(a: uint64x2_t, b: uint64x2_t) -> [uint64x2_t; 3] {
        let bs = vextq_u64::<1>(b, b);
        [pm(a, b), veorq_u64(pm(a, bs), pm2(a, bs)), pm2(a, b)]
    }
    /// Reduce lo + mid*x^64 + hi*x^128 using x^128 = x^7+x^2+x+1.
    #[inline(always)]
    pub unsafe fn reduce(w: [uint64x2_t; 3]) -> uint64x2_t {
        let k = vdupq_n_u64(0x87);
        let z = vdupq_n_u64(0);
        let mid = veorq_u64(veorq_u64(w[1], vextq_u64::<1>(z, w[2])), pm2(w[2], k));
        veorq_u64(veorq_u64(w[0], vextq_u64::<1>(z, mid)), pm2(mid, k))
    }
    #[inline(always)]
    pub unsafe fn mul(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        reduce(wide(a, b))
    }
    /// A fixed multiplier t prepared as (t, swap(t), t*x^64, swap(t*x^64)).
    pub type Fixed = [uint64x2_t; 4];
    #[inline(always)]
    pub unsafe fn fixed(t: u128, tx: u128) -> Fixed {
        let (t, tx) = (to_v(t), to_v(tx));
        [t, vextq_u64::<1>(t, t), tx, vextq_u64::<1>(tx, tx)]
    }
    /// t*b with five carry-less products: t*b = t*b0 + (t*x^64)*b1, and the
    /// 192-bit sum needs a single folding product.
    #[inline(always)]
    pub unsafe fn mul_fixed(f: &Fixed, b: uint64x2_t) -> uint64x2_t {
        let lo = veorq_u64(pm(b, f[0]), pm2(b, f[3]));
        let hi = veorq_u64(pm(b, f[1]), pm2(b, f[2]));
        let z = vdupq_n_u64(0);
        veorq_u64(
            veorq_u64(lo, vextq_u64::<1>(z, hi)),
            pm2(hi, vdupq_n_u64(0x87)),
        )
    }
}

/// Inner product with one reduction at the end.
pub fn dot(a: &[F128], b: &[F128]) -> F128 {
    assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    unsafe {
        use core::arch::aarch64::*;
        let mut acc = [vdupq_n_u64(0); 3];
        for (x, y) in a.iter().zip(b) {
            let w = neon::wide(neon::to_v(x.0), neon::to_v(y.0));
            acc = [
                veorq_u64(acc[0], w[0]),
                veorq_u64(acc[1], w[1]),
                veorq_u64(acc[2], w[2]),
            ];
        }
        F128(neon::from_v(neon::reduce(acc)))
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    {
        a.iter().zip(b).fold(F128::ZERO, |s, (&x, &y)| s + x * y)
    }
}

/// Sum over i of (a[i]+b[i])*(c[i]+d[i]), one reduction at the end.
pub fn dot_sums(a: &[F128], b: &[F128], c: &[F128], d: &[F128]) -> F128 {
    assert!(a.len() == b.len() && a.len() == c.len() && a.len() == d.len());
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    unsafe {
        use core::arch::aarch64::*;
        let mut acc = [vdupq_n_u64(0); 3];
        for i in 0..a.len() {
            let w = neon::wide(neon::to_v(a[i].0 ^ b[i].0), neon::to_v(c[i].0 ^ d[i].0));
            acc = [
                veorq_u64(acc[0], w[0]),
                veorq_u64(acc[1], w[1]),
                veorq_u64(acc[2], w[2]),
            ];
        }
        F128(neon::from_v(neon::reduce(acc)))
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    {
        (0..a.len()).fold(F128::ZERO, |s, i| s + (a[i] + b[i]) * (c[i] + d[i]))
    }
}

/// Canonical bytes of a slice (the in-memory layout on little-endian targets).
#[inline]
pub fn as_bytes(v: &[F128]) -> &[u8] {
    // SAFETY: F128 is repr(transparent) over u128; little-endian is enforced above.
    unsafe { core::slice::from_raw_parts(v.as_ptr().cast::<u8>(), v.len() * 16) }
}

/// Decode `count` canonical elements. Returns None on a length mismatch.
pub fn from_bytes_vec(bytes: &[u8]) -> Option<Vec<F128>> {
    if bytes.len() % 16 != 0 {
        return None;
    }
    Some(
        bytes
            .chunks_exact(16)
            .map(|c| F128::from_bytes(c.try_into().unwrap()))
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sample(i: u64) -> F128 {
        let a = (i as u128).wrapping_mul(0x9e3779b97f4a7c15f39cc0605cedc835);
        F128(a ^ (a << 61) ^ (a >> 37) ^ ((i as u128) << 100))
    }
    #[test]
    fn multiplication_matches_reference_and_field_laws() {
        for i in 1..400u64 {
            let (a, b, c) = (sample(i), sample(7 * i + 3), sample(i * i + 11));
            assert_eq!(a * b, a.mul_portable(b));
            assert_eq!(a * b, b * a);
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * a.inverse().unwrap(), F128::ONE);
        }
        assert_eq!(F128(1 << 127) * F128(2), F128(0x87));
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        for i in 1..200u64 {
            let (t, b) = (sample(3 * i), sample(5 * i + 1));
            let tx = t * F128(1 << 64);
            let got =
                unsafe { neon::from_v(neon::mul_fixed(&neon::fixed(t.0, tx.0), neon::to_v(b.0))) };
            assert_eq!(F128(got), t * b);
        }
        assert!(F128::ZERO.inverse().is_none());
    }
    #[test]
    fn dot_products_and_subfield() {
        let a: Vec<_> = (0..97).map(sample).collect();
        let b: Vec<_> = (100..197).map(sample).collect();
        let c: Vec<_> = (200..297).map(sample).collect();
        let d: Vec<_> = (300..397).map(sample).collect();
        let naive = a.iter().zip(&b).fold(F128::ZERO, |s, (&x, &y)| s + x * y);
        assert_eq!(dot(&a, &b), naive);
        let naive2 = (0..97).fold(F128::ZERO, |s, i| s + (a[i] + b[i]) * (c[i] + d[i]));
        assert_eq!(dot_sums(&a, &b, &c, &d), naive2);
        // The norm to GF(2^16) lands in the subfield; a generic element does not.
        let e: u128 = (0..8).map(|k| 1u128 << (16 * k)).sum();
        for i in 1..40 {
            let x = sample(i).pow(e);
            assert!(x.in_gf16());
            assert!((x * x + x).in_gf16());
        }
        assert!(!sample(5).in_gf16());
        assert_eq!(from_bytes_vec(as_bytes(&a)).unwrap(), a);
        assert!(from_bytes_vec(&[0; 17]).is_none());
    }
}
